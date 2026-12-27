import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s32422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522841) (lf 8191291225207982391364) (lf 155653)) (node (lf 90068884532267570048622602) (lf 1026915282369413164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 97926681115943860034904130) (lf 1144008871808401452) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 9529802766) (lf 1892581) (lf 1892581))) (node (node (lf 5301854223) (lf 3293509) (lf 5301854223) (lf 5301854223)) (node (lf 3288719401) (lf 1116998270033264704) (lf 3288719401) (lf 3288719401)) (node (lf 15906480325) (lf 936847138179645452) (lf 15906480325) (lf 15906480325)) (node (lf 17248919729) (lf 6493992585651732906004) (lf 17248919729) (lf 17248919729))) (node (node (lf 50031738740763) (lf 3424627) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543129) (lf 6346391615862070296604) (lf 4362543129) (lf 4362543129)) (node (lf 14430150809) (lf 16577839214) (lf 14430150809) (lf 14430150809)) (node (lf 2056315) (lf 140748495257636) (lf 2056315) (lf 2056315))) (node (node (lf 2885984291) (lf 963856091493089308) (lf 2885984291) (lf 2885984291)) (node (lf 139101174472885) (lf 9150593952646429409308) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025162911) (lf 8117261023746805940236) (lf 123710025162911) (lf 123710025162911)) (node (lf 9408965512754617893054) (lf 7674638258362913259556) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 1008913530592428078) (lf 33538393350157) (lf 33538393350157)) (node (lf 963883583311200390) (lf 9298185928430976794668) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943843) (lf 9445471634152094990350) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161191059) (lf 3260753) (lf 14161191059) (lf 14161191059)) (node (lf 434227) (lf 136352529055816) (lf 434227) (lf 434227)) (node (lf 14027448519) (lf 990890333842407438) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 8707745989688981749780) (lf 2007251) (lf 2007251))) (node (node (lf 33537051025429) (lf 3416479) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665770) (lf 8412471988117571960860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8255152219) (lf 130853897093162) (lf 8255152219) (lf 8255152219)) (node (lf 68727732019293) (lf 122057602613296) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88255274414894044227608580) (lf 783713201077731358) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592303) (lf 9371720695450234617886) (lf 4362592303) (lf 4362592303)) (node (lf 1585337444088905808) (lf 6936714439023520940044) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304359002337) (lf 846773490995822634) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1630343) (lf 3375413) (lf 1630343) (lf 1630343)) (node (lf 846773498580074636) (lf 1008913530995081268) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 99740291233317385855844362) (lf 1135002771931070510) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 139104127639725) (lf 8117414147233648443406) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339658901) (lf 3293533) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322458773) (lf 1008923977362178134) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107603027) (lf 1112496870435356698) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 6936714446720102334490) (lf 8389566565) (lf 8389566565))) (node (node (lf 121508719730843) (lf 878287699444989976) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 6862972507520915324956) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810525) (lf 1112503470323793988) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 129755526299716) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6912548903) (lf 1035935127282958366) (lf 6912548903) (lf 6912548903)) (node (lf 12819226783) (lf 8486340035802906968104) (lf 12819226783) (lf 12819226783)) (node (lf 55531981545509) (lf 8707655913298387664908) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162371) (lf 1062963868517138474) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155211) (lf 3506491) (lf 1155211) (lf 1155211)) (node (lf 91277957943850287122137102) (lf 1116994971498381370) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 8412724220483030745172) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 6936669407425293664276) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 3539303) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 1117018061242564708) (lf 1564851) (lf 1564851)) (node (lf 16443416773) (lf 13154803780) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040562678857908) (lf 9445579727140221845530) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613777367054) (lf 878288799225069596) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 95507501207548606221221916) (lf 9150422815860589019164) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103053717661) (lf 8781289767206029213708) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 130856648556636) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1333096279248805924) (lf 1026927928699289640) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 9445602264933595545776) (lf 8412553061706957799468) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676901) (lf 81373390077966) (lf 15906676901) (lf 15906676901)) (node (lf 3162383) (lf 8191291214212866113584) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 8191291226307494019142) (lf 286739)) (node (lf 33538393350187) (lf 1116999921515298860) (lf 33538393350187) (lf 33538393350187)) (node (lf 116561924366530) (lf 9150539918246993887276) (lf 116561924366530) (lf 116561924366530)) (node (lf 2040037) (lf 108861181181966) (lf 2040037) (lf 2040037))) (node (node (lf 927837190347636870) (lf 3227975) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4362477613) (lf 1144019867797536832) (lf 4362477613) (lf 4362477613)) (node (lf 15906480269) (lf 1071955127001006092) (lf 15906480269) (lf 15906480269)) (node (lf 1712305) (lf 1153002877057581076) (lf 1712305) (lf 1712305))) (node (node (lf 85232590957989897477251082) (lf 3252619) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639513) (lf 7895918118056491204636) (lf 8120639513) (lf 8120639513)) (node (lf 16711950549) (lf 806241101328810020) (lf 16711950549) (lf 16711950549)) (node (lf 8523833403) (lf 13288128554) (lf 8523833403) (lf 8523833403))) (node (node (lf 11208532131) (lf 1026906486276390940) (lf 11208532131) (lf 11208532131)) (node (lf 103915996946589) (lf 9298185919634883772444) (lf 103915996946589) (lf 103915996946589)) (node (lf 8265145767599913156766) (lf 96766418878476) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841345) (lf 9445579732637779984420) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483134469) (lf 3506473) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723173) (lf 1116988374428614702) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453701) (lf 9372080991117006307372) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478821) (lf 990869989521440782) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 29139004465171) (lf 3424597) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466531) (lf 963886877818667092) (lf 1466531) (lf 1466531)) (node (lf 14966972615) (lf 1153019920428040206) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 90170288537626) (lf 2023635) (lf 2023635))) (node (node (lf 51131384569883) (lf 3539325) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001394393243) (lf 9371702679952213475356) (lf 138001394393243) (lf 138001394393243)) (node (lf 6107586587) (lf 936847140595564592) (lf 6107586587) (lf 6107586587)) (node (lf 70926889492541) (lf 107764756545596) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125906229436579) (lf 864777999202385950) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341791) (lf 7822194198753371848744) (lf 4228341791) (lf 4228341791)) (node (lf 17248821471) (lf 9445471633052583362572) (lf 17248821471) (lf 17248821471)) (node (lf 17249067233) (lf 999895880608120874) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355901063) (lf 3506485) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 1116999922052169780) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925325) (lf 9298113871936450363438) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 8781532962685419290638) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 810733705035423890) (lf 3342687) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9002839869819446395028) (lf 1135024766928781398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51132995510293) (lf 11006828580) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 936833390257455130) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719730829) (lf 864774700667502616) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860077) (lf 8412499009715336232988) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767837) (lf 1112510068198965328) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719037) (lf 120959567364166) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11342766215) (lf 1144001176099864606) (lf 11342766215) (lf 11342766215)) (node (lf 35738222010417) (lf 783720897994670124) (lf 35738222010417) (lf 35738222010417)) (node (lf 13134604257418382426180) (lf 9445579719443640451084) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3318163) (lf 1062971565098647594) (lf 3318163) (lf 3318163)))) (node (node (node (lf 3020005381) (lf 3277117) (lf 3020005381) (lf 3020005381)) (node (lf 131404458745999) (lf 105562444988480) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448781) (lf 9395658764) (lf 5436448781) (lf 5436448781)) (node (lf 16040960209) (lf 90169885884436) (lf 16040960209) (lf 16040960209))) (node (node (lf 1261038683667218452) (lf 3260781) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564823) (lf 1144039659006836836) (lf 1564823) (lf 1564823)) (node (lf 1761367) (lf 13959299123) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 8781587012478017601562) (lf 974935) (lf 974935))) (node (node (lf 122606218076303) (lf 783712106397941788) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187765) (lf 1008892084880998428) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811278492) (lf 6051198665889813790732) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138711704186634747998) (lf 140752387571806) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11879653541) (lf 1144021519011135528) (lf 11879653541) (lf 11879653541)) (node (lf 1153027620096901296) (lf 864785691287486508) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 134706081079493) (lf 8117234003248553295886) (lf 134706081079493) (lf 134706081079493)) (node (lf 3440913) (lf 8781641067768174051376) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 8781650087062056714310) (lf 1138823)) (node (lf 24741897609229) (lf 878304193596047406) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 9150548925446248644652) (lf 1630279) (lf 1630279)) (node (lf 136354878750888) (lf 129751902421006) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 5435940877) (lf 3195211) (lf 5435940877) (lf 5435940877)) (node (lf 106114751783081) (lf 117657073008712) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449747535) (lf 12013649934) (lf 7449747535) (lf 7449747535)) (node (lf 958563) (lf 8117360107336654782484) (lf 958563) (lf 958563))) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 9297870667660967264284) (lf 16711622837) (lf 16711622837)) (node (lf 136354475983060) (lf 1112503468176310308) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980598971) (lf 15838576682) (lf 16980598971) (lf 16980598971))) (node (node (lf 29140078370853) (lf 1116978478823964700) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 9372080982320913285148) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371950412022486253726) (lf 114358605185036) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590881) (lf 8707745998485074772004) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 878304193998700596) (lf 97318390243469) (lf 97318390243469)) (node (lf 180325276262468) (lf 7084387489496965791790) (lf 180325276262468) (lf 180325276262468)) (node (lf 13429788191944845590604) (lf 7231916388498450808846) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 1026937272601968724) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966972559) (lf 1112496870032703508) (lf 14966972559) (lf 14966972559)) (node (lf 1859763) (lf 107762474844186) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569869) (lf 3441023) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 7084324429206577840156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853203) (lf 1112511165563125808) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658419804) (lf 122058407919676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 125906229502117) (lf 954849991749959710) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 9297933724652820332584) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 936825693676060684) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224751809) (lf 1062952873400696874) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1376390) (lf 3424567) (lf 1376390) (lf 1376390)) (node (lf 61026184060971) (lf 878307492936286266) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925327) (lf 9150611976940543574062) (lf 1925327) (lf 1925327)) (node (lf 13503584176538450182222) (lf 8707854072781503954958) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080579607) (lf 3539297) (lf 2080579607) (lf 2080579607)) (node (lf 466967) (lf 1035951072684589152) (lf 466967) (lf 466967)) (node (lf 12544308438262509879316) (lf 11811577904) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114389) (lf 7674638252865355120666) (lf 16712114389) (lf 16712114389))) (node (node (lf 990895282651873420) (lf 1008913529116033048) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311925) (lf 9371729701549977747484) (lf 68723839311925) (lf 68723839311925)) (node (lf 105180088500219139439820828) (lf 1153042462899437660) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139104664527069) (lf 140750776959046) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503581351) (lf 878300894658461736) (lf 15503581351) (lf 15503581351)) (node (lf 11806492703664705601592) (lf 9150368781461153497132) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676963) (lf 7674737324360576057356) (lf 15906676963) (lf 15906676963)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567)))) (node (node (node (lf 94568470126730) (lf 3408193) (lf 94568470126730) (lf 94568470126730)) (node (lf 1071961176731410574) (lf 963875882702389312) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7315628109) (lf 806234502648332300) (lf 7315628109) (lf 7315628109)) (node (lf 1958065) (lf 107762072190996) (lf 1958065) (lf 1958065))) (node (node (lf 1253527) (lf 3211631) (lf 1253527) (lf 1253527)) (node (lf 2023575) (lf 1144040758518464614) (lf 2023575) (lf 2023575)) (node (lf 12618104422856248573974) (lf 14764703795) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023639) (lf 103365099356196) (lf 2023639) (lf 2023639))) (node (node (lf 855771350710796430) (lf 837755301926486044) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665325) (lf 9150539909450900865052) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701915) (lf 7674512144379207122956) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457101795695841518534718) (lf 792723697592254500) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416589993) (lf 864785695783780396) (lf 12416589993) (lf 12416589993)) (node (lf 680003) (lf 9150449846254446313516) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 6493947546356924235790) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7305793462074738245692) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 107214061240366) (lf 59926403964941) (lf 59926403964941)) (node (lf 56630687948871) (lf 9150593961442522431532) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255266859) (lf 7305649321597894688782) (lf 8255266859) (lf 8255266859))) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 125357412614216) (lf 11879686313) (lf 11879686313)) (node (lf 5302181903) (lf 98415820488718) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 7231970434992514236436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618171440365453450) (lf 3187075) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 6862945485923151052828) (lf 12416524441) (lf 12416524441)) (node (lf 136354475966616) (lf 107764152565802) (lf 136354475966616) (lf 136354475966616)) (node (lf 16846119099) (lf 107763951239216) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528894275589) (lf 1144021518205829148) (lf 55528894275589) (lf 55528894275589)) (node (lf 9298010295745849426076) (lf 7895981169550786134046) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329681) (lf 130851279847436) (lf 70925010329681) (lf 70925010329681)) (node (lf 14167680482238421467232) (lf 8781587017975575740452) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 954862086377865268) (lf 103915460010125) (lf 103915460010125)) (node (lf 647179) (lf 864786790799114286) (lf 647179) (lf 647179)) (node (lf 110016824868412175078228012) (lf 8191147080333092323342) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 83418980840616371454885892) (lf 3178845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 1117009268907638868) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632502292552) (lf 12013748250) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8389599349) (lf 122056126218266) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914386186389) (lf 107215269134347) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026805) (lf 8412490002516081475612) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846151899) (lf 882808885621522483) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768237) (lf 108864805060676) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1026919682631049378) (lf 1008913529518686238) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114341567) (lf 8264925063722461151272) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 7231916387398939181068) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249018081) (lf 1071964470836232234) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 106507) (lf 3359035) (lf 106507) (lf 106507)) (node (lf 25841409253391) (lf 1008908580441292858) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925339) (lf 864790089333997620) (lf 1925339) (lf 1925339)) (node (lf 16040943791) (lf 8781713106670514438158) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671562903) (lf 3539301) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 1144037459983581280) (lf 1564857) (lf 1564857)) (node (lf 14295916693) (lf 12616958003) (lf 14295916693) (lf 14295916693)) (node (lf 16980549813) (lf 8781442897289941483546) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915351) (lf 1135014318682636312) (lf 52228882915351) (lf 52228882915351)) (node (lf 33538661785629) (lf 837755297430192156) (lf 33538661785629) (lf 33538661785629)) (node (lf 105181121531399715324264476) (lf 6493893502061884063756) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 9445872513900345131228) (lf 130855843250256) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10920724719606218145828) (lf 954870334661230632) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691421873) (lf 7084360466799689891884) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497681061) (lf 9445723834631716569100) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244301) (lf 7674737344151785357360) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171471) (lf 3178821) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 1026926277485690944) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832771277) (lf 806241099718197260) (lf 14832771277) (lf 14832771277)) (node (lf 2105581) (lf 122055723565076) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 3342703) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 1144050657881211000) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 16577708126) (lf 14430036119) (lf 14430036119)) (node (lf 1693419988264583224) (lf 120957285662756) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 999903581552427150) (lf 85771235688476) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100906021037) (lf 9150548916650155622428) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451359) (lf 6493947545257412608012) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099734106334) (lf 1062939679261016100) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 32438613270563) (lf 954870334929666092) (lf 32438613270563) (lf 32438613270563)) (node (lf 1728707) (lf 1008900880974020652) (lf 1728707) (lf 1728707)) (node (lf 13208400238163494748198) (lf 8707556835206096961550) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408153) (lf 7674737355146901635140) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 8707800059272789360708) (lf 286725)) (node (lf 90068884532266470469812234) (lf 1026927928967725100) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926090784102505085681668) (lf 7896161321232462676012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023721) (lf 96766553096206) (lf 15504023721) (lf 15504023721))) (node (node (lf 81605370723245044522893318) (lf 3342661) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362477615) (lf 1116999922857476160) (lf 4362477615) (lf 4362477615)) (node (lf 13758931085) (lf 1112503466565697548) (lf 13758931085) (lf 13758931085)) (node (lf 15906513073) (lf 6936714443421567451156) (lf 15906513073) (lf 15906513073))) (node (node (lf 50031738707987) (lf 3473779) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120705081) (lf 6420178592157042720796) (lf 8120705081) (lf 8120705081)) (node (lf 16711950551) (lf 17181335680) (lf 16711950551) (lf 16711950551)) (node (lf 8523849851) (lf 11811553322) (lf 8523849851) (lf 8523849851))) (node (node (lf 6644080675) (lf 963877533110681628) (lf 6644080675) (lf 6644080675)) (node (lf 106115557073053) (lf 9298167905236374257692) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862815) (lf 9445426597056309575692) (lf 140202833862815) (lf 140202833862815)) (node (lf 2105473) (lf 8707655926492527198244) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597603) (lf 3408169) (lf 1597603) (lf 1597603)) (node (lf 59927477755949) (lf 1026916381881040942) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035941177349128326) (lf 9371972904725949218860) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846282987) (lf 792711602964348942) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 3293521) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 138551552344136) (lf 483379) (lf 483379)) (node (lf 14966989007) (lf 999897533097164814) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 8117504222524730900500) (lf 2007219) (lf 2007219))) (node (node (lf 51129237069845) (lf 3441021) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 8486258964412544385052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869851) (lf 882803945067020336) (lf 6241869851) (lf 6241869851)) (node (lf 68727732019261) (lf 129754184122416) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 95119098552483) (lf 878297595452440606) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592287) (lf 7084333437505344225310) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 7231862344203410636812) (lf 15101321437) (lf 15101321437)) (node (lf 141304359002305) (lf 882802288551657514) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877965025444) (lf 1026919680415924276) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695949) (lf 8265096203806836424750) (lf 1695949) (lf 1695949)) (node (lf 16980484325) (lf 9445579720543152078862) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 1026938372113596502) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8043744303020015894674) (lf 1153006175593095194) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 7231862351899992031258) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914386137229) (lf 878294296514854936) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064504349) (lf 7822203199355556839452) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555817045) (lf 990899682174271556) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067049149) (lf 130855037943876) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6912598055) (lf 1116979578335592478) (lf 6912598055) (lf 6912598055)) (node (lf 17114325167) (lf 8265096200508301541416) (lf 17114325167) (lf 17114325167)) (node (lf 64328745918533) (lf 8781442889593360089100) (lf 64328745918533) (lf 64328745918533)) (node (lf 3227907) (lf 1071971067906097194) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171595) (lf 3522875) (lf 1171595) (lf 1171595)) (node (lf 97318524477583) (lf 1116999922454822970) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448837) (lf 9298185950421209350228) (lf 5436448837) (lf 5436448837)) (node (lf 9372022478413690945710) (lf 7231817312605183361044) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708439) (lf 3178861) (lf 14429708439) (lf 14429708439)) (node (lf 1466535) (lf 1117018065000661092) (lf 1466535) (lf 1466535)) (node (lf 14295802005) (lf 16577495108) (lf 14295802005) (lf 14295802005)) (node (lf 991351) (lf 8117450182627737239578) (lf 991351) (lf 991351))) (node (node (lf 87421577519247) (lf 878294296783290396) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899919622172) (lf 9297996768450533867548) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298167940976811344076) (lf 9445372553860781031436) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872510601273245884) (lf 140752253354076) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11342766245) (lf 1035935127954047016) (lf 11342766245) (lf 11342766245)) (node (lf 1153027620231151800) (lf 9150422824656682041388) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 6493920524759159963662) (lf 16443547845) (lf 16443547845)) (node (lf 3211535) (lf 8707800048277673082928) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3293467) (lf 8707800060372300988486) (lf 548883)) (node (lf 26941055131661) (lf 1135014320024813612) (lf 26941055131661) (lf 26941055131661)) (node (lf 125358017388738) (lf 9298113870836938735660) (lf 125358017388738) (lf 125358017388738)) (node (lf 1876137) (lf 114358739402766) (lf 1876137) (lf 1876137))) (node (node (lf 927837191354310794) (lf 3375433) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4362477609) (lf 1144021520621748288) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 1153019920293822476) (lf 1695823) (lf 1695823)) (node (lf 17248690353) (lf 7231916391796985692180) (lf 17248690353) (lf 17248690353))) (node (node (lf 85232590957988797898440714) (lf 3375481) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526453) (lf 8264852999531353325596) (lf 12953526453) (lf 12953526453)) (node (lf 15101239449) (lf 882803944261713956) (lf 15101239449) (lf 15101239449)) (node (lf 17114833147) (lf 13959299114) (lf 17114833147) (lf 17114833147))) (node (node (lf 1017911383462019235) (lf 1026927927893983260) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100905971885) (lf 9371972895929856196636) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194654) (lf 103363488743436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808609) (lf 7305793448880598712356) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630618117) (lf 3522857) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 1116999921649516590) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477224663142154308) (lf 7084360467899201519662) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 68726792429645) (lf 1062927584633110542) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 963886881576763476) (lf 1466515) (lf 1466515)) (node (lf 16040714439) (lf 12013699092) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 10335109146) (lf 2056419) (lf 2056419))) (node (node (lf 33537050976269) (lf 3359103) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001528610971) (lf 6420241642551826022428) (lf 138001528610971) (lf 138001528610971)) (node (lf 8255135771) (lf 1112503468981616688) (lf 8255135771) (lf 8255135771)) (node (lf 70926889361469) (lf 108864268189756) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 99517413531813) (lf 878307491057238046) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 7895981175048344272936) (lf 8523341883) (lf 8523341883)) (node (lf 15101305041) (lf 792710503452721164) (lf 15101305041) (lf 15101305041)) (node (lf 17249067201) (lf 1062946276330831914) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11342651527) (lf 3522869) (lf 11342651527) (lf 11342651527)) (node (lf 8707709976289488437388) (lf 1135014320561684532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679499) (lf 9371900848231422787630) (lf 1679499) (lf 1679499)) (node (lf 9298226494919463764140) (lf 8707754993589701623822) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954848893111279762) (lf 3408225) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 9002857884217955877012) (lf 1144031962425442390) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 16577232932) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852433461) (lf 1071941381091835930) (lf 7852433461) (lf 7852433461))) (node (node (lf 846763051944411276) (lf 878307490654584856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570860061) (lf 8486285986010308657180) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 1062963873282097232) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 122059079008326) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503532199) (lf 1144021518340046878) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 7822203208151649861676) (lf 70922862567473) (lf 70922862567473)) (node (lf 13134568224772871192612) (lf 7674728317161321299980) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3326211) (lf 1153051255569743914) (lf 3326211) (lf 3326211)))) (node (node (node (lf 3020136461) (lf 3326269) (lf 3020136461) (lf 3020136461)) (node (lf 855780697969049742) (lf 107215269199936) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6241755205) (lf 12013633548) (lf 6241755205) (lf 6241755205)) (node (lf 16040960177) (lf 9932455956) (lf 16040960177) (lf 16040960177))) (node (node (lf 1261038683667218452) (lf 3309933) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2023615) (lf 1144039662764933220) (lf 2023615) (lf 2023615)) (node (lf 12618104422856248672326) (lf 13960110160) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2040055) (lf 9445795899922336022554) (lf 2040055) (lf 2040055))) (node (node (lf 122608365592731) (lf 878297595318222876) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187757) (lf 1134992876326420508) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298154428528259072156) (lf 6493920523659648335884) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634747966) (lf 130857722298476) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11879653541) (lf 878297596391964716) (lf 11879653541) (lf 11879653541)) (node (lf 1597507) (lf 7822284272944942678060) (lf 1597507) (lf 1597507)) (node (lf 134706081079461) (lf 84671925010446) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178773) (lf 8707863098672456384560) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 8781650092559614853200) (lf 1204359)) (node (lf 59926403964965) (lf 864786795295408174) (lf 59926403964965) (lf 59926403964965)) (node (lf 56630151028807) (lf 9298122878036193493036) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449976939) (lf 130851414065166) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219407) (lf 3244363) (lf 5436219407) (lf 5436219407)) (node (lf 11879702697) (lf 117660831105096) (lf 11879702697) (lf 11879702697)) (node (lf 5436465167) (lf 9530433550) (lf 5436465167) (lf 5436465167)) (node (lf 958547) (lf 8191147083631627206676) (lf 958547) (lf 958547))) (node (node (lf 6862900449933387776138) (lf 3473785) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526441) (lf 9371657643955939688476) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253227672) (lf 1062947929356861476) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816731) (lf 15972810794) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528357437477) (lf 1116999920441557020) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 6346436652957855711262) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843297) (lf 120955675049996) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 8781532974780047196196) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1105927) (lf 3260715) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 864790093830291508) (lf 103915728511117) (lf 103915728511117)) (node (lf 745549) (lf 7822257252446690033710) (lf 745549) (lf 745549)) (node (lf 13429788191944845590572) (lf 7305703364793423233038) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83417800140907063963435012) (lf 3424599) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337380) (lf 1026937276360065108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040714383) (lf 936847138716516372) (lf 16040714383) (lf 16040714383)) (node (lf 1728691) (lf 108861986488346) (lf 1728691) (lf 1728691))) (node (node (lf 10478164998020038606868) (lf 3506559) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1126003273486450842) (lf 774704902646890524) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846135515) (lf 1062947930162167856) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658419772) (lf 129754989428796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 810742502202319010) (lf 954870333990141982) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12953575611) (lf 9371720700947792756776) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 1062926485121482764) (lf 6913040483) (lf 6913040483)) (node (lf 17249050849) (lf 1153024867290284074) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11275534470) (lf 3473719) (lf 11275534470) (lf 11275534470)) (node (lf 26941189316623) (lf 107214866546746) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695883) (lf 9298185929530488422446) (lf 1695883) (lf 1695883)) (node (lf 13503516619794991923246) (lf 8781641049076476379150) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5838675991) (lf 3375461) (lf 5838675991) (lf 5838675991)) (node (lf 319511) (lf 1117015862219309152) (lf 319511) (lf 319511)) (node (lf 12544308438262509764628) (lf 12013928496) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114357) (lf 8117360110635189665818) (lf 16712114357) (lf 16712114357))) (node (node (lf 8117414155484147122316) (lf 1026904287253135384) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738221912093) (lf 6862999529118679597084) (lf 35738221912093) (lf 35738221912093)) (node (lf 105181121531399715726983196) (lf 5460875833932270125068) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139104664527037) (lf 120960238452816) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486285992611741450374) (lf 878304193193394216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806492703664705601584) (lf 9297942734051098345516) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15369789637) (lf 8117504218126684389388) (lf 15369789637) (lf 15369789637)) (node (lf 3383707) (lf 7674728336952530599984) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112160656171146) (lf 3440961) (lf 112160656171146) (lf 112160656171146)) (node (lf 8781505959783715618958) (lf 963877535526600768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241755149) (lf 1112479277309526028) (lf 6241755149) (lf 6241755149)) (node (lf 17248936145) (lf 108861583835156) (lf 17248936145) (lf 17248936145))) (node (node (lf 12416393365) (lf 3244399) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361316282518) (lf 1144040762276560998) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967038163) (lf 14765416540) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 107763145932836) (lf 2039929) (lf 2039929))) (node (node (lf 999886538786652302) (lf 878304192388087836) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103916399665309) (lf 9298113862040845713436) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825498701911) (lf 8117234002149041668108) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887647) (lf 846766893926006820) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1450153) (lf 878307491996762156) (lf 1450153) (lf 1450153)) (node (lf 811075) (lf 9298023798844391161900) (lf 811075) (lf 811075)) (node (lf 61029808365639) (lf 6936669404126758780942) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293461) (lf 8117450201319434911804) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 954870335063883822) (lf 33538393350181) (lf 33538393350181)) (node (lf 98530627489893313900199942) (lf 9298167914032467279916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 8117306060842591354894) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 126456924258376) (lf 12953460909) (lf 12953460909)) (node (lf 7449862223) (lf 806241099852414990) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 8117414150532183326740) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539877081226) (lf 3219847) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 7822176177757792567324) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 114361222430762) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 108863462883376) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88253503491431971867082756) (lf 878294296917508126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808193998979228) (lf 8264916051025648255006) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010313297) (lf 140746884644876) (lf 70925010313297) (lf 70925010313297)) (node (lf 14167680482238421270592) (lf 9445669804630327558180) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1171591) (lf 3457327) (lf 1171591) (lf 1171591)) (node (lf 130304812884133) (lf 954870335466537012) (lf 130304812884133) (lf 130304812884133)) (node (lf 745539) (lf 9150449847353957941294) (lf 745539) (lf 745539)) (node (lf 13429788191944442740780) (lf 8707655914397899292686) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 83418980840616371656237060) (lf 3195229) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915996881045) (lf 1135023667417153620) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 10335739930) (lf 15101206733) (lf 15101206733)) (node (lf 8121131109) (lf 129752707727386) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230805) (lf 125357412614155) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026797) (lf 9150359765465805717532) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967070875) (lf 882808889044140092) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768221) (lf 114362363281476) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1026919682631073957) (lf 1026907585788018718) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12819325103) (lf 9150368779262130241576) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 7674638245168773726220) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 936857579513495594) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 122891) (lf 3391803) (lf 122891) (lf 122891)) (node (lf 34637770743823) (lf 1008913531397734458) (lf 34637770743823) (lf 34637770743823)) (node (lf 1794187) (lf 7822284277342989189172) (lf 1794187) (lf 1794187)) (node (lf 17114718439) (lf 9445795893325266255886) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893319) (lf 3359079) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 1144037463741677664) (lf 1515687) (lf 1515687)) (node (lf 14832804037) (lf 12617932860) (lf 14832804037) (lf 14832804037)) (node (lf 16443547861) (lf 7231970438291049119770) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 1143997877564981272) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810925) (lf 7822257242551085383708) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218709) (lf 7231763265011608305676) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131196) (lf 140751448047696) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1333091880732508196) (lf 963877533915988008) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 141300197744829) (lf 7084387488397454164012) (lf 141300197744829) (lf 141300197744829)) (node (lf 125909316706469) (lf 8781650055176219508748) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260685) (lf 8117459201921619902512) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2080497671) (lf 3195205) (lf 2080497671) (lf 2080497671)) (node (lf 35737416622125) (lf 1026927930309902400) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906513101) (lf 1112485874379390988) (lf 15906513101) (lf 15906513101)) (node (lf 1941713) (lf 129752305074196) (lf 1941713) (lf 1941713))) (node (node (lf 32437673631771) (lf 3482023) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 1144052856904466556) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 15839158380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756623416) (lf 122056797306916) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 8191210140077751713934) (lf 107212853280796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021021) (lf 9371909845535072895004) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825364418591) (lf 6936669403027247153164) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106302) (lf 1153011673150603300) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 58827831877675) (lf 963877534184423468) (lf 58827831877675) (lf 58827831877675)) (node (lf 1859779) (lf 1026915279751938092) (lf 1859779) (lf 1859779)) (node (lf 16040911047) (lf 8781343811501069385742) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 8117459212916736180292) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286727) (lf 3195163) (lf 8707854102468317904964) (lf 286727)) (node (lf 1417261) (lf 1035935128222482476) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 8265096202707324796972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040039) (lf 103363622961166) (lf 2040039) (lf 2040039))) (node (node (lf 783713206178758790) (lf 3162439) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416605737) (lf 1135012668542779456) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906611405) (lf 1062947927746248716) (lf 15906611405) (lf 15906611405)) (node (lf 2105553) (lf 7231862348601457147924) (lf 2105553) (lf 2105553))) (node (node (lf 85231410240267290920763402) (lf 3506547) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825541145) (lf 711654507863588892) (lf 3825541145) (lf 3825541145)) (node (lf 15101255833) (lf 17181892736) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 12616957994) (lf 8389615675) (lf 8389615675))) (node (node (lf 2886000675) (lf 1008892087766876188) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472877) (lf 9371954881531346681884) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699579551) (lf 90169349013516) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 7231970443788607258660) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 873787397950750854) (lf 3424553) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 59926672416781) (lf 1026927929101942830) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575395639430) (lf 9298276000423524368428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1126030764565946594) (lf 882783596853936142) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 139647305891912) (lf 1482931) (lf 1482931)) (node (lf 16040730831) (lf 1062947927880466446) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 8191291198819703324692) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025421) (lf 3473789) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124557991190806554) (lf 9150341751067296202780) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8255168603) (lf 1112496871911751728) (lf 8255168603) (lf 8255168603)) (node (lf 70926889558125) (lf 130853695766576) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 99517145063587) (lf 878300893987373086) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523358271) (lf 6420241649148895789096) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212113) (lf 7674584201973245181964) (lf 123710025212113) (lf 123710025212113)) (node (lf 17249067257) (lf 936845484885409834) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 11208351879) (lf 11208351879)) (node (lf 1062946280693858444) (lf 1026927929504596020) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679555) (lf 8412670156396781273134) (lf 1679555) (lf 1679555)) (node (lf 15906676909) (lf 7674728318260832927758) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136316053) (lf 3211615) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 1026938375871692886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 11006271524) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 9445471640749164757018) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506572181645) (lf 878296495538143256) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860085) (lf 7895990175650529263644) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 1112519962998456388) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 140750642741316) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11342766243) (lf 1116999920575774750) (lf 11342766243) (lf 11342766243)) (node (lf 17114325151) (lf 9298113868637915480104) (lf 17114325151) (lf 17114325151)) (node (lf 59930162274341) (lf 7231970430594467725324) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260675) (lf 1153035862406725674) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1269899) (lf 3178813) (lf 1269899) (lf 1269899)) (node (lf 131403519221903) (lf 1135014320964337722) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241787981) (lf 9150621006130030886998) (lf 6241787981) (lf 6241787981)) (node (lf 1958125) (lf 7674539170375017906196) (lf 1958125) (lf 1958125))) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 1135032459752079460) (lf 1466519) (lf 1466519)) (node (lf 134705007206549) (lf 13289021510) (lf 134705007206549) (lf 134705007206549)) (node (lf 1040503) (lf 8117504225823265783834) (lf 1040503) (lf 1040503))) (node (node (lf 122606218076311) (lf 774704907143184412) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714816837451367415836) (lf 9371783744745506291740) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8265136760400524181660) (lf 5682263784414951669772) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089087) (lf 129757271130206) (lf 2089087) (lf 2089087))) (node (node (lf 11879653543) (lf 1116999921246863400) (lf 11879653543) (lf 11879653543)) (node (lf 1153027620231151792) (lf 9297996777246626889772) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547813) (lf 6936642382528994508814) (lf 16443547813) (lf 16443547813)) (node (lf 3293455) (lf 8781587024572645507120) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548899) (lf 3326235) (lf 8781587036667273412678) (lf 548899)) (node (lf 59926672416811) (lf 1144021519279570988) (lf 59926672416811) (lf 59926672416811)) (node (lf 125358554259650) (lf 9371900847131911159852) (lf 125358554259650) (lf 125358554259650)) (node (lf 16711983273) (lf 120955809267726) (lf 16711983273) (lf 16711983273))) (node (node (lf 7600842271574514024582) (lf 3457353) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11215908654132681343016) (lf 116557561364552) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436465223) (lf 1152998479011700748) (lf 5436465223) (lf 5436465223)) (node (lf 1153052362329948336) (lf 7305703368091958116372) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 87421711769747) (lf 3408249) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622761) (lf 8412426952121298173980) (lf 12416622761) (lf 12416622761)) (node (lf 16711852185) (lf 1112496871106445348) (lf 16711852185) (lf 16711852185)) (node (lf 16980599019) (lf 14764703786) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351717) (lf 1035913685531148316) (lf 1351717) (lf 1351717)) (node (lf 139100905971869) (lf 9298275991627431346204) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 107761535320076) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 7674728330355460833316) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723149) (lf 1135014320159031342) (lf 59927477723149) (lf 59927477723149)) (node (lf 180324806475844) (lf 7822230230848925761582) (lf 180324806475844) (lf 180324806475844)) (node (lf 68726792429613) (lf 1071934784022069262) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 1008922874092453972) (lf 1482805) (lf 1482805)) (node (lf 13893165199) (lf 16577101844) (lf 13893165199) (lf 13893165199)) (node (lf 2056403) (lf 96767358402586) (lf 2056403) (lf 2056403))) (node (node (lf 51129237020685) (lf 3383707) (lf 51129237020685) (lf 51129237020685)) (node (lf 855787295844221082) (lf 6641602571436743295004) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357961242) (lf 990890336124108848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 114361826410556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125905692598437) (lf 86870747316254) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 8264916056523206393896) (lf 4228243487) (lf 4228243487)) (node (lf 17248821469) (lf 846753699786473484) (lf 17248821469) (lf 17248821469)) (node (lf 141304358772929) (lf 1071953475719790634) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11275534470) (lf 3359031) (lf 11275534470) (lf 11275534470)) (node (lf 1433647) (lf 1144021519816441908) (lf 1433647) (lf 1433647)) (node (lf 1695939) (lf 9150593962542034059310) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 8781541969884674048014) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813074) (lf 3490145) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 516153) (lf 1026943869671735392) (lf 516153) (lf 516153)) (node (lf 12544308438262509879364) (lf 1466410) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980582645) (lf 1153006175592464410) (lf 16980582645) (lf 16980582645))) (node (node (lf 990878240020267148) (lf 107212584845336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738221977645) (lf 9150368772665060474908) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556701) (lf 1112518864292118608) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653501) (lf 129755660517446) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745419427) (lf 878296496611885096) (lf 11745419427) (lf 11745419427)) (node (lf 11806208975238779568176) (lf 8264925065921484406828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13134604253569890156580) (lf 8117450174931155845132) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3416479) (lf 7231970450385677025328) (lf 3416479) (lf 3416479)))) (node (node (node (lf 81000834017453136196747268) (lf 3350935) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071961176731410598) (lf 954868683447631936) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7315497029) (lf 9396215820) (lf 7315497029) (lf 7315497029)) (node (lf 2105583) (lf 96766955749396) (lf 2105583) (lf 2105583))) (node (node (lf 153935386189846) (lf 3342701) (lf 153935386189846) (lf 153935386189846)) (node (lf 1368215) (lf 1117019164512288870) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248672278) (lf 13959618640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089207) (lf 11006197796) (lf 2089207) (lf 2089207))) (node (node (lf 122606218043535) (lf 810733704162213916) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 8265096193911231774748) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976408625308) (lf 6936642381429482881036) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634616894) (lf 140753327095916) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12416524453) (lf 878300894926897196) (lf 12416524453) (lf 12416524453)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 130307497435301) (lf 6051225688587089690638) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195157) (lf 8781650074967428808752) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 8781713142954398154832) (lf 1335431)) (node (lf 33538124898317) (lf 878307492130979886) (lf 33538124898317) (lf 33538124898317)) (node (lf 56630687899719) (lf 9371909854331165917228) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742763) (lf 140747018862606) (lf 7315742763) (lf 7315742763))) (node (node (lf 5436219405) (lf 3260747) (lf 5436219405) (lf 5436219405)) (node (lf 12953460911) (lf 123154631229512) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 16577052686) (lf 6375989319) (lf 6375989319)) (node (lf 958515) (lf 8707655917696434176020) (lf 958515) (lf 958515))) (node (node (lf 8043492070650799079562) (lf 3506553) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 6346436651858344083484) (lf 12953526425) (lf 12953526425)) (node (lf 136353804877976) (lf 98418102239274) (lf 136353804877976) (lf 136353804877976)) (node (lf 17114816699) (lf 17180917802) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894308389) (lf 1135014318951071772) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 6420223629252828135454) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690051153) (lf 122055186694156) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889394241) (lf 7674737337554715590692) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1543626759) (lf 3309867) (lf 1543626759) (lf 1543626759)) (node (lf 130304812916909) (lf 878307492533633076) (lf 130304812916909) (lf 130304812916909)) (node (lf 876621) (lf 8412553062806469427246) (lf 876621) (lf 876621)) (node (lf 13429720636300764741676) (lf 7674638246268285353998) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 83418980732527781374738436) (lf 3490135) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 1035944475614822484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 1112503467102568468) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 114359544709146) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10478164998020038606860) (lf 3539327) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1126004372998078618) (lf 7822194192156302082076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853147) (lf 1112518862144634928) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658288700) (lf 130854501072956) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1026915284316102818) (lf 963857191004717086) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575599) (lf 6641611585233067819048) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 1152998479011069964) (lf 15504023779) (lf 15504023779)) (node (lf 17249050817) (lf 936856480001851434) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1376408) (lf 3506487) (lf 1376408) (lf 1376408)) (node (lf 61026184060967) (lf 954870335869190202) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794243) (lf 9371972905825460846638) (lf 1794243) (lf 1794243)) (node (lf 13503584176538449985582) (lf 9445723835731228196878) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5838659603) (lf 3391845) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123072213014) (lf 1117015865977405536) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832804051) (lf 11812134960) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 8191147086930162090010) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282651824268) (lf 1026927927625547800) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 68723839311917) (lf 7084360458003596869660) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121531399715726917660) (lf 5682236762817187397644) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139104664395965) (lf 122059750096976) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1384489) (lf 878307491728326696) (lf 1384489) (lf 1384489)) (node (lf 11806492703664705568816) (lf 9371729710346070769708) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15369789605) (lf 8707800028486463782924) (lf 15369789605) (lf 15369789605)) (node (lf 3178765) (lf 8117450194722365145136) (lf 3178765) (lf 3178765)))) (node (node (node (lf 112161729912970) (lf 3522881) (lf 112161729912970) (lf 112161729912970)) (node (lf 1071961176664227982) (lf 1008911878976176192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7315496973) (lf 98415686270988) (lf 7315496973) (lf 7315496973)) (node (lf 17248936113) (lf 114359142055956) (lf 17248936113) (lf 17248936113))) (node (node (lf 1253525) (lf 3285391) (lf 1253525) (lf 1253525)) (node (lf 1515577) (lf 1135043458626453624) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 16577691740) (lf 14967038151) (lf 14967038151)) (node (lf 1693423836756623476) (lf 108862657576996) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 999903581552459926) (lf 864776899690758172) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021045) (lf 9371900838335818137628) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690001951) (lf 9445399575458545303564) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358756543) (lf 882795691481841700) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1515689) (lf 107213927022636) (lf 1515689) (lf 1515689)) (node (lf 1614019) (lf 9371810775139363586092) (lf 1614019) (lf 1614019)) (node (lf 13208400242012121219142) (lf 7674539167076483022862) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3326229) (lf 9445615774628938547260) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 963877534318641198) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 9371954890327439704108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726115) (lf 8707601871202370748430) (lf 15906726115) (lf 15906726115))) (node (node (lf 1812111379) (lf 3211601) (lf 1812111379) (lf 1812111379)) (node (lf 12953460905) (lf 136348770959432) (lf 12953460905) (lf 12953460905)) (node (lf 6375989263) (lf 882803942785318926) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 7305793440084505690132) (lf 2056437) (lf 2056437))) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (node (lf 33539064422427) (lf 7895963154052764991516) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376104027) (lf 135803645329450) (lf 6376104027) (lf 6376104027)) (node (lf 2072701) (lf 114361021104176) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 878296495940796446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 9150359766565317345310) (lf 1564735) (lf 1564735)) (node (lf 1585337444088922204) (lf 738667307521572876) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304359002361) (lf 8707854084876131860516) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1237127) (lf 3178801) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 963877534721294388) (lf 130303739076749) (lf 130303739076749)) (node (lf 876611) (lf 9298023799943902789678) (lf 876611) (lf 876611)) (node (lf 16980484331) (lf 8781442890692871716878) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321931657363) (lf 3244381) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460773) (lf 1144030862913814612) (lf 134702859460773) (lf 134702859460773)) (node (lf 123159329751244) (lf 16577151002) (lf 123159329751244) (lf 123159329751244)) (node (lf 8121131093) (lf 130852219371546) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914386186381) (lf 125353654517827) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 9297933718055750565916) (lf 35738222026781) (lf 35738222026781)) (node (lf 14698569883) (lf 1112497972765573188) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768189) (lf 120959433146436) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1368103) (lf 1026927928028200990) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 9297942731852075089960) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520133) (lf 8117360102938608271372) (lf 59930162520133) (lf 59930162520133)) (node (lf 17248821441) (lf 999907975236206634) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 221195) (lf 3440955) (lf 221195) (lf 221195)) (node (lf 61026049810447) (lf 1026922978950807610) (lf 61026049810447) (lf 61026049810447)) (node (lf 1925259) (lf 9298023803242437673012) (lf 1925259) (lf 1925259)) (node (lf 16040911023) (lf 84672327663636) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429659287) (lf 3408231) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 1035953267949748324) (lf 1515671) (lf 1515671)) (node (lf 16443482325) (lf 12617441340) (lf 16443482325) (lf 16443482325)) (node (lf 16443547829) (lf 8117414153830718210074) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551816850382935736334) (lf 1144021517937393688) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723570810909) (lf 8264979100320919928860) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890928797) (lf 8190993956846249820172) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345000124) (lf 122060555403356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1333096278779019300) (lf 1008913530189774888) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 141300197728433) (lf 837764093523214380) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443613413) (lf 9445795892225754628108) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 8707755012281399296048) (lf 3293453) (lf 3293453)))) (node (node (node (lf 3154239495) (lf 3227973) (lf 3154239495) (lf 3154239495)) (node (lf 3288719405) (lf 1035933476740448320) (lf 3288719405) (lf 3288719405)) (node (lf 14027432077) (lf 882803942651101196) (lf 14027432077) (lf 14027432077)) (node (lf 1941681) (lf 130851816718356) (lf 1941681) (lf 1941681))) (node (node (lf 50031738724379) (lf 3359091) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 9150395792063801491480) (lf 8120639541) (lf 8120639541)) (node (lf 15101255893) (lf 16577822828) (lf 15101255893) (lf 15101255893)) (node (lf 2040053) (lf 129753378816036) (lf 2040053) (lf 2040053))) (node (node (lf 1335331) (lf 954848892238331932) (lf 1335331) (lf 1335331)) (node (lf 106115557138605) (lf 8412724189696705167388) (lf 106115557138605) (lf 106115557138605)) (node (lf 105785658228184424664121374) (lf 7231817308207136849932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099733975230) (lf 7231916400593078714404) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 90067113590792198824411146) (lf 1008900883859898412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1613893) (lf 1116987273641525292) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 9445426598155821203470) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 8707755023276515573828) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 548871) (lf 3244315) (lf 9445732872617296904260) (lf 548871)) (node (lf 26941055131685) (lf 1116987274916986924) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115943859833552900) (lf 8412670155297269645356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892521) (lf 107761669537806) (lf 1892521) (lf 1892521))) (node (node (lf 927828394254614662) (lf 3211591) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288703017) (lf 1135014321366990912) (lf 3288703017) (lf 3288703017)) (node (lf 14832738445) (lf 1112518859728715788) (lf 14832738445) (lf 14832738445)) (node (lf 2105521) (lf 7674584206371291693076) (lf 2105521) (lf 2105521))) (node (node (lf 85232590831888008332066826) (lf 3539315) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639529) (lf 7822131141761518780444) (lf 8120639529) (lf 8120639529)) (node (lf 16711868569) (lf 98417296883748) (lf 16711868569) (lf 16711868569)) (node (lf 8523833435) (lf 13153894442) (lf 8523833435) (lf 8523833435))) (node (node (lf 6644129827) (lf 1008913529384468508) (lf 6644129827) (lf 6644129827)) (node (lf 139101174472861) (lf 9150611967044938924060) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194702) (lf 9395585036) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841377) (lf 8707709969688055742500) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1409392645) (lf 3457321) (lf 1409392645) (lf 1409392645)) (node (lf 33538124849165) (lf 1035935128356700206) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466157489704943750) (lf 9372062976718496792620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 891790796242894862) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 139651063988296) (lf 1532083) (lf 1532083)) (node (lf 14027448463) (lf 1071955127135223822) (lf 14027448463) (lf 14027448463)) (node (lf 2023651) (lf 8781587009179482718228) (lf 2023651) (lf 2023651))) (node (node (lf 51129237069837) (lf 3506557) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559963) (lf 9297915703657241051164) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087579) (lf 891811144321777712) (lf 6376087579) (lf 6376087579)) (node (lf 70926889492573) (lf 140749300564016) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 99517413499043) (lf 878304192522305566) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341807) (lf 6862963506918730334248) (lf 4228341807) (lf 4228341807)) (node (lf 15101321425) (lf 8707601870102859120652) (lf 15101321425) (lf 15101321425)) (node (lf 141304358969537) (lf 990888681219162154) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13355835527) (lf 3473717) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877965025420) (lf 1116991672963498036) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794253) (lf 9150539919346505515054) (lf 1794253) (lf 1794253)) (node (lf 16980484269) (lf 8117450176030667472910) (lf 16980484269) (lf 16980484269))) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 1117010368419266646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 12013830180) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 891797393312661530) (lf 7852564565) (lf 7852564565))) (node (node (lf 121508719730837) (lf 878300893584719896) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064438813) (lf 8264925057125391384604) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057749) (lf 990906279244038224) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 114362497499206) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745435815) (lf 1135014319085289502) (lf 11745435815) (lf 11745435815)) (node (lf 1581121) (lf 9298167911833444024360) (lf 1581121) (lf 1581121)) (node (lf 64328208785445) (lf 8117414146134136815628) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293443) (lf 1062970465587003434) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155085) (lf 3244349) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1144021520219095098) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315529805) (lf 9298185957018279116896) (lf 7315529805) (lf 7315529805)) (node (lf 17248936173) (lf 8117261028144852451348) (lf 17248936173) (lf 17248936173))) (node (node (lf 153933305790484) (lf 3244397) (lf 153933305790484) (lf 153933305790484)) (node (lf 1564839) (lf 1135032463510175844) (lf 1564839) (lf 1564839)) (node (lf 9003002017000365523092) (lf 16577511494) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974951) (lf 8191291202118238208026) (lf 974951) (lf 974951))) (node (node (lf 105014032031887) (lf 878296495806578716) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714830349899516968988) (lf 954848888547246108) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976811344028) (lf 81373255860236) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023726687) (lf 130856782774366) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1384615) (lf 1135014319756378152) (lf 1384615) (lf 1384615)) (node (lf 1153027620231119024) (lf 9371783753541599313964) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369543845) (lf 7674512145478718750734) (lf 15369543845) (lf 15369543845)) (node (lf 3326223) (lf 8707854091473201627184) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 9445669823322025230406) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 878300895061114926) (lf 33538124898341) (lf 33538124898341)) (node (lf 1026937276964839618) (lf 8265105209906579554348) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2039977) (lf 122055320911886) (lf 2039977) (lf 2039977))) (node (node (lf 3288457229) (lf 3162443) (lf 3288457229) (lf 3288457229)) (node (lf 11879702701) (lf 116561319460936) (lf 11879702701) (lf 11879702701)) (node (lf 6376005711) (lf 9529876494) (lf 6376005711) (lf 6376005711)) (node (lf 1007733) (lf 7674638249566820237332) (lf 1007733) (lf 1007733))) (node (node (lf 102815008792731) (lf 3424633) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 9150296715071022415900) (lf 12416622745) (lf 12416622745)) (node (lf 16711950489) (lf 936847139790258212) (lf 16711950489) (lf 16711950489)) (node (lf 16980599003) (lf 14898937898) (lf 16980599003) (lf 16980599003))) (node (node (lf 55528894275619) (lf 1035935127148740636) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905906333) (lf 9372062967922403770396) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918370892693662) (lf 108861046964236) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023611969) (lf 8117450188125295378468) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 1144021519413788718) (lf 103915728511141) (lf 103915728511141)) (node (lf 180325276262470) (lf 8412526041208705155118) (lf 180325276262470) (lf 180325276262470)) (node (lf 59930162339885) (lf 1152999578522697742) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661720085) (lf 1008922877850550356) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040845519) (lf 882803943187972116) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 103364428267546) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569877) (lf 3408255) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004373065261234) (lf 6862963500321660567580) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967087323) (lf 999897535378866224) (lf 14967087323) (lf 14967087323)) (node (lf 68726792364093) (lf 120958896275516) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125906229469349) (lf 107212987498526) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341871) (lf 9150359772062875484200) (lf 8523341871) (lf 8523341871)) (node (lf 17248821457) (lf 882782497342308364) (lf 17248821457) (lf 17248821457)) (node (lf 17249050873) (lf 882808885621522474) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1245318) (lf 3408183) (lf 1245318) (lf 1245318)) (node (lf 26941189349391) (lf 864793392365174842) (lf 26941189349391) (lf 26941189349391)) (node (lf 1794255) (lf 9298167915131978907694) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 8707800029585975410702) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087519248530) (lf 3514795) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 466983) (lf 1026943873429831776) (lf 466983) (lf 466983)) (node (lf 12544200348022960848916) (lf 2023466) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712114405) (lf 7231916395095520575514) (lf 16712114405) (lf 16712114405))) (node (node (lf 990895282651873428) (lf 954870333587488792) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738221977629) (lf 9297942725255005323292) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121531399715726983244) (lf 1062970470351863900) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224522429) (lf 130855172161606) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15503515811) (lf 878297596123529256) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288241712) (lf 8412499018511429255212) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13134604257418382180388) (lf 8781532961585907662860) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3514795) (lf 8707709976285125509168) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552966797) (lf 3375425) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071953480082833550) (lf 954870336271843392) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5167947789) (lf 16577036300) (lf 5167947789) (lf 5167947789)) (node (lf 1958097) (lf 103364025614356) (lf 1958097) (lf 1958097))) (node (node (lf 153935386189844) (lf 3162479) (lf 153935386189844) (lf 153935386189844)) (node (lf 2023591) (lf 1135033563021803622) (lf 2023591) (lf 2023591)) (node (lf 12618104419007622332438) (lf 16577593424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 96768029491236) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592719) (lf 878300893853155356) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 8412670146501176623132) (lf 139101174472891) (lf 139101174472891)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (node (lf 115457138711701987074490430) (lf 140753461313646) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1384613) (lf 878304193461829676) (lf 1384613) (lf 1384613)) (node (lf 581699) (lf 8412580083304722071596) (lf 581699) (lf 581699)) (node (lf 9003074083391570215076) (lf 693632410759413774) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227925) (lf 8781713125362212110384) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 59927477723179) (lf 95666840338478) (lf 59927477723179) (lf 59927477723179)) (node (lf 56629748359175) (lf 8412724198492798189612) (lf 56629748359175) (lf 56629748359175)) (node (lf 7449960491) (lf 7231862345302922264590) (lf 7449960491) (lf 7449960491))) (node (node (lf 149536802717708) (lf 3293515) (lf 149536802717708) (lf 149536802717708)) (node (lf 106114751766697) (lf 123158389325896) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449731143) (lf 806234502782550030) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 8781442893991406600212) (lf 811091) (lf 811091))) (node (node (lf 8043618172539944263818) (lf 3539321) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 6420223628153316507676) (lf 16711688377) (lf 16711688377)) (node (lf 136354475983000) (lf 135801497583658) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846250171) (lf 103365904662576) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528894341157) (lf 1144000076588236828) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 7822194193255813709854) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329693) (lf 129751768203276) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926620958785) (lf 8191291207615796346916) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577741) (lf 107214463893556) (lf 130304007577741) (lf 130304007577741)) (node (lf 745551) (lf 9150422825756193669166) (lf 745551) (lf 745551)) (node (lf 13429788191944845393964) (lf 8117360104038119899150) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 83418980840616371656237074) (lf 3490139) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93091568007182266614972436) (lf 1117009265149542484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510223433) (lf 10335182874) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 120956614574106) (lf 2007157) (lf 2007157))) (node (node (lf 86322065875085) (lf 3211649) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 8264916049926136627228) (lf 1548349) (lf 1548349)) (node (lf 14967070931) (lf 1071955129416925232) (lf 14967070931) (lf 14967070931)) (node (lf 114852565098911132447113276) (lf 140750105870396) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026919682362613922) (lf 1008893187278503966) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12953575583) (lf 7895990182247599030312) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 6936768482219049484300) (lf 15504007331) (lf 15504007331)) (node (lf 141304224555201) (lf 990899676335603754) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1138699) (lf 3522871) (lf 1138699) (lf 1138699)) (node (lf 61026184060943) (lf 963877535123947578) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925315) (lf 7084387492795500675124) (lf 1925315) (lf 1925315)) (node (lf 16040943847) (lf 8707863079980758712334) (lf 16040943847) (lf 16040943847))) (node (node (lf 5838725143) (lf 3457381) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 1135030264486920288) (lf 1515699) (lf 1515699)) (node (lf 14295916741) (lf 16577331248) (lf 14295916741) (lf 14295916741)) (node (lf 16980549845) (lf 8707655920994969059354) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 1116999920173121560) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 7084387479601361141788) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121517887267174711324) (lf 78074720927756) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139104127525053) (lf 129756331606096) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10920724719606218145828) (lf 107213658587176) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11806492703664571351088) (lf 6862999537914772619308) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 130307497681093) (lf 8781587004781436207116) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195149) (lf 8781532981377116962864) (lf 3195149) (lf 3195149)))) (node (node (node (lf 918828892453707914) (lf 3547567) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1450033) (lf 1008913531800387648) (lf 1450033) (lf 1450033)) (node (lf 14027432133) (lf 135799081615372) (lf 14027432133) (lf 14027432133)) (node (lf 16040730801) (lf 120956211920916) (lf 16040730801) (lf 16040730801))) (node (node (lf 1515673) (lf 3309935) (lf 1515673) (lf 1515673)) (node (lf 4362543157) (lf 1144050654123114616) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 14898937907) (lf 14967038103) (lf 14967038103)) (node (lf 13872528070710259515448) (lf 114360215797796) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 999903581552459918) (lf 878307490923020316) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103916399599773) (lf 8265105201110486532124) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701855) (lf 84671790792716) (lf 69825498701855) (lf 69825498701855)) (node (lf 140203773386943) (lf 936838887815594020) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 32438747504683) (lf 954857688331354156) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630403) (lf 954857684640268332) (lf 1630403) (lf 1630403)) (node (lf 13208400242012121219110) (lf 8117261024846317568014) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375385) (lf 9445804925813288452156) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335443) (lf 3326245) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 1008901983371526190) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575865442498) (lf 9150611975841031946284) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 8781388847497343172622) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3244369) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544936) (lf 136347495497795) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7449731087) (lf 891811142040076302) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 8117450179329202356244) (lf 2007267) (lf 2007267))) (node (node (lf 15944730714125) (lf 3391869) (lf 15944730714125) (lf 15944730714125)) (node (lf 67623924883483) (lf 8264898035527627112476) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241869907) (lf 135805524607018) (lf 6241869907) (lf 6241869907)) (node (lf 70926889607277) (lf 120958090969136) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88255274414894044026257412) (lf 783713205909569566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 9297933719155262193694) (lf 4362592315) (lf 4362592315)) (node (lf 1585337444088922192) (lf 6493992581253686394892) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 17249067261) (lf 9445795905419894161444) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1368199) (lf 3326257) (lf 1368199) (lf 1368199)) (node (lf 130304812884109) (lf 1008905281906409524) (lf 130304812884109) (lf 130304812884109)) (node (lf 876635) (lf 9371810776238875213870) (lf 876635) (lf 876635)) (node (lf 15906726061) (lf 7231970431693979353102) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 3277149) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 1144030866671910996) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 806241100657721370) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 140747824168986) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506572230797) (lf 702645114081869848) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 9371720694350722990108) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846119067) (lf 936856486645727300) (lf 16846119067) (lf 16846119067)) (node (lf 139105067180253) (lf 122058944790596) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3154452519) (lf 1035914785042776094) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 7084360464600666636328) (lf 17114325179) (lf 17114325179)) (node (lf 59930162520101) (lf 8191147079233580695564) (lf 59930162520101) (lf 59930162520101)) (node (lf 9482770506747171569856) (lf 999913472794427434) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 352267) (lf 3473723) (lf 352267) (lf 352267)) (node (lf 91276186993368266130636814) (lf 1026927929907249210) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8634058124478226382986) (lf 9372081002112122585152) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 17114718383) (lf 6493947549655459119124) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671546515) (lf 3457383) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 1035953271707844708) (lf 2023609) (lf 2023609)) (node (lf 14832803989) (lf 16577429564) (lf 14832803989) (lf 14832803989)) (node (lf 16443416757) (lf 8191201130125690634266) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960982613777399830) (lf 711654512359882780) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723570745373) (lf 8412553052910864777244) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218653) (lf 8707502790911056789516) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 129757136912476) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1333096279248805926) (lf 1026913083346157608) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 869299194305118384) (lf 7822257251347178405932) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 5682263785514463297550) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 8117504237917893689392) (lf 3326221) (lf 3326221)))) (node (node (node (lf 3154370575) (lf 3260741) (lf 3154370575) (lf 3154370575)) (node (lf 35737416622121) (lf 1035935129564659776) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738501) (lf 1112496869495832588) (lf 14832738501) (lf 14832738501)) (node (lf 17248919761) (lf 140747421515796) (lf 17248919761) (lf 17248919761))) (node (node (lf 32437673615379) (lf 3391859) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362543145) (lf 6198817663272125448220) (lf 4362543145) (lf 4362543145)) (node (lf 16711868629) (lf 15973376110) (lf 16711868629) (lf 16711868629)) (node (lf 2105593) (lf 130852890460196) (lf 2105593) (lf 2105593))) (node (node (lf 2617548835) (lf 954870333855924252) (lf 2617548835) (lf 2617548835)) (node (lf 106115557138589) (lf 8486511165991677591580) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862871) (lf 7674539165976971395084) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881518900173848766) (lf 7305703376888051138596) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 90068884478223274941366282) (lf 1008913530458210348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 55531042054213) (lf 1135001672419442732) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 90169483231246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490073) (lf 8117504248913009967172) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p32422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bdc50f81e921b627f250fca61149e1e5c52c49fd93fa287c5038a29147e2a0250fc797150a284c0fb827d1e0527f653a89fd143e28fe144833b03ee3e82519c2710c1e28ca4dbc01b03720074225840f00c628fc4db8acd13fa287c5568a9507fe065c03f8e169dbf1b548684a3384e228cc5698af71dbe2612832c06121a9261622d844b0032159406790b7130a25d43cb89909dbf0194030801902963a0e07a80cc95ef0c4c1dc829d07c12b4e1388e8315132a248324a3380ca0184519856102a128ce36b806520fa09c400d8a3315a61c2c3ae875b2186183c5308a4713220d0c321864715c2442c5034ad384e22b4c307906495a709c4307831308b6114c0328ad314c2291c4c88af706860a741f083b7138616342bb80fb1dbd28ce36b827114663a0e14e83e494672a24385875d21863a0c51f879714653a0e544870b0eb6019483e801b219e29644c28a750672190c32381b9159a3a0c4fe50cf80ca41f400d8797150a25d410290cf0c8629e4885c1b91d07065c7415109818a1592883c27721b1441637186bd09da1be4881d0ef116143761d083cc951343745444d81825e360285cc0f5216f42dc85c50e9877e43a2425c0f502991f463e8884aa2030a8415a50fd8dda1c2c3bc50fb81ae1b8c03280630d7a12fc26888a50fa622c427790fb21fa3ac42148eb4a1ff01ac87c48a79242229a87ec0d702b613b287dce0b0852381a87ccd8f1b1a10a46c850f7837e436285bc0a700ca018485b40eba1be03aa854c55f215143d6152838106161b6416350a980ca018485450eb80ca018400c80cb019a0e340a850bf80c201940a6878d217e265a4e4c06500c600642d1855f0ab605cc06590f30f1a256c4cb8abd21d62722879c01901960194031817312ea29b44a489a921d702b48784a39947243ac4b650f180ca018c6f08e7902b639723bbc2e90e161bb422980110eee196c2d8866908461d6435086d709f61452877c92d121542ae85580e8a1b30c1c37190d8904f23ec41350ed83824292875c0ad217143a603290e7854e1c5419a484380d6361a3e6c8430f9a208c0eb4ad98c8e1d7a544ca890f2e2b62872c873121f244448750cd869a4332871c3c509e61622870c9850f16265a86fc7ff12290b2e15282caa1bb1e2c3c68a74a1b7197c13750b580ca0a9c85a4ec18e161d6a741c06500c23a0c760811f1b4143660ef86f921af209c47d8912a1a70a9418582c6950b434c54250d58c8e091a869c78b0f2e2a244f8870b0c8e1d6a868c6430eb5433e1ac834112e1433618386e305421afc0c890cb8df20acc864d0b112192a163c887971509431e42187cd10e20f32862c3c502e1430e00c84df019d05de1db817082e705cc1748176a183024473a50bfa17242de85b812d217b048c6bb50b980ca018485c509d8d561d6274dc3c52139398673081271d3521d63e88874a17703d406550b9a142397285bc06500c2364c73b811f1d6d1fee48887faa16b0ecc196509d80ca018c071909c91bf23ec46f48fd8fa623f434c43e985aa0fa41e650b390e242c64908842a15f1c543be484d8fa6213416a482592222092856c92d11b51fe642187cd0ff203a2820c0e90fef0b5482087f6a1571fec4888872a1530e1c0a850a78d5e0bca852c30503be03b441388fb0ff9428e36e82c8a143359c84fc1271ced1ffe3e787fea13b16140bd509b854e1bb438a86b4a1330b8435a5097854a0b12164c2a505912aa656183ff1551425607a8052a11701848459093a1223eac1158daaa12308441098dc0a11f0e9c0fb908d8e0a0c861518320a11701847c1cf831b3e08647b8508980220132843c1df210b236c4968820a107143c0295081925a22c283fc70b0ef509c6008805084df09bc17382708fe323d43f847638a6a0452161c2a505851d7e3b1869d0ebd41f6153871106652efe18182fd177d41ee153832ca0f31b5c3b0507787420f5416a83e9a08221ba1f2c3e905b20f925f6cbed0f1a30723d6c7ad07721df283ac0c320e70184039507189ea1082837c061047a122403a506d91ce21f6484887ca0d70b9c1f044f18dd213c2834c487028a01ca211c3f70845419e030848300e9419657b8ad30f1e2a02831c23100e920ee47d883aa0c3018c04441cb80c6021c0448051009e038c1e08319039540ce030903283ff017c0ff505f923220b282ec55520b71f6c82cc8f5117d415e1f685c5080920d61f6846d0b8a00c420247c98f9220d282ac61b08bd414e01883ed080a067c828c881103b231c40e482f923620ba81bd037105d413e29d845ea09b185c12881fea0970054824c1f300a1411e49088fe910b24644425045802a0142821c6150c694106496884ca07f07a4028503d905a24643ea503b83de0142814c3c50e1640a23f0c9190fc140e648c8802900b201481bc91b0fc540d647588c70fb940ce23e8074a0631f6440cc909103140be2538088a05b112422884bca057151c3618734919b233c46644ed897e13b2814c6ed0b061e843be40bd817a00920e5c6ef03960bca813c3bf0e2a0cc2812c4830815408e1d183d48cc31bb4330902183a217fa80fc4fb01ba146280ec2f70542065c1a682b298cb1b9c3748c64986f0e7c1d08c36a0370bdc19c83cea03316cc2fb501785120a0c5e841a38346009237ac6e30de92bf617b830115f9) (ReplayFast.packedGroup 6 0x23ac31b49f7838240624e4c475004e01b481a86349387231c475458f890601da2c5c58f089e162a3bec6ed077e42ba196c6ed0ef90b161538371058e0b1419681a7013e00924dfc2a501820c3c16349b780ca26c615389b09133226422049b590f622724d8c3bd065926b61dc83e09353018c519499f8a1e013a4cbc4c50ac524ae877892a91cb246c4724991a16644024c6c1911ee126160328063076e038c0b8417788b6019422980630b1a161c27b817693030ee43d583e692fb0c54189804c86470a8c07d832292eb0a8c191497190de25b6496892a92d3149c0ad810692bf0ba41f3495b813a041a43dc91b10f5252608390390fa924fe3ef886d1105236e069907690b31b9c80c484581ea013a3e9c91110891dde057910089d724b442c42b59bc63a3c0488d6a8023004452c898504e20ad42d585a70eee29a4854829d09d51dde032806302e626b43078a9d0f1a2a9450f90fd142e19dc03f82831c050ad60088a5904e2261415a845d08a642a414e87d309d71ddc4bc42b584e2004452c860f130a0ad42b784eb14d22a74546878d06062a942bf8a9101ae4412275ca69153a26b43c6902915490ad6031801100ca05cc4d689850b62157c00884eb056a236c07a8979023e43c246dc4eb130a157c52c82710c1e018c00c80cb21e643c408f897d132224fc4e480af0dda1c2c50f877d12da25a416c86d9059201fc14181e91c050ad603280631d6a02446f5401194b22614225806300c2007420482b50b5600446c688b19c0e024479d4011930a0ad42af85a304e216ac52c8541002225f41ff860b13111f4e189829d07ce0f941dc83b50eae1a343038662802301940318173002226c41ff860b13750046030801107fe13ac0f7806b13ee191c2dcc299048913ae032806300c236546bb815b1aad0046008860b1561004630784eb0896007420480190022029c06590fb0a0a182c554401188a6018400e801121e202b4058860b12a6290c18c85050db20b240d5842121fe2802275c06500c605cc225801d08122adc4e184eb07fe182c57044eb8b723cfa15aca590896007420482710c1e261403280610c1613ac55b8ae107fe1f4c54082b513223cf46c681271d610ad655b86c700ca01840a88337071a0e3c1bd8a47140e2984150839f05120ad2425c1271cc51f4e30790a9053a26443bbc01907ca42dc1c080ce89d709c452c860b130a0064275830906060bf43bb90a9053a0f941c080cf216e25b23bbc44b003a10242298011129229b4282842114e229e41ff860714fa105479c44eb94b22614138801909d614143e9877721520c4c14e80cb21ea0f9c1f290b714720ed41d9838512fa02bc4b4897112ca07dc7354777930a13ac28286f114b209c4307806500c243ac85b814d12ea1ddc85f47d3930a13ac28286f114b209c430787d312921e344ad87778e1615fc3be877721f91f4e00c90a9019642dc49f47cf80ca0dd483e44eb94b209c4307851500ca018442584ea8b7301940318e0702b63ac2275c27114b2183c28a831908b6114c00c84eb053a0f9c1f283b9076e0ed41d98381070a164406790b71302265c4af896912e225942bd89b689d7296413886e30b7229c453686bd0c0e29f437c8415122a1f3c45a84bf00ca018c27784eb135215bc0b945b994b209c43078515130a1e34542890b0fa6236c45885b92172265a2dcc01d0032116c26186e300c61c2c50f90290c0e267c4af89b50b7226fc3ac841503861b542fc85b3137522c645886e314ea25f44c084ef0c0e10544c64a858dc62a1438586f90d6e1aec35e87590c862ac2542c6e3157a1af437c4a758dc622c453a8abd159613bc20a860715e129d600e801908b6130c38586070b721d6436c80cf216d16e638586ed003a117400d80190c8616e4332907f05c242dc35a86d9019d29664c2850b0022013a519c3b5146517462e886b489df035c25f84ee949f43248804a3f8dda15fc3be82e909f50ad617b8ab7218e0bdc0328061203a0ad450380b113220e3c0a847f98ff24402519c1c7052209aa514c1f71dd9284e26a86b493fb1b543218758936f07dc787498584e2183c4fe8019136e1a6c35186d70eaa1b6428c851101ba26141c380cf142642dc5274a1386320ee40f382f2930b09c430789b70dae146436c89fd0eaa0194030884b130927c637182fd219526de00e845d003609c430586070b72183c50982df06260c3454489b713e1284e138860f14260bac3768a89053a0f9a509c2710c1e27f451f8a1315120e1c5278387053a112c305801d0816004422986070846117400d85b90c1e116c00c83e705c20ba41db858d145228cc85b84d9019d28ce22d844b1465293e870899094531ad427d87430a2e144407a84e6942728fc00e845d003609c430586070b7227c433889b707720f9a4f8c70b0ef628a484c49b780c609c450f870b003a117400d860b0c0e16e430789fd00c219c43328759136e158426a909b072207bc12249b788b6112c00d85110aca3a6c1c789b70372293c4f88a1304fa422a527c797202e422c5034a3f803a117400d82710c16181c2dc860f13fa116c22582a507020e34544870b0d6a28a43328759146713542b24a298e16116c22990fd21c61dea50fc3c30cbe071c13a49fd84e2183c1388a33054a0c3436c82c50356019483e806315a6)) (q (ReplayFast.packedGroup 6 0x231644788c4a28b12048a25151803e06d28a6c4850bd617648a6514f8a7a1ad27fac7510e7e23dc7fa86b4a29b23dc2b485650e7e284a8a5c3bb119d450e2359142a29312cc53a5147895a4182002c005083945162f6840aa28713242015141846e419a3c0c5ed081d17761df87150f0117462ee85d0a27f122403a513d9012110289dc5271132203408351398c3e1874270c4d709c21ad289bc4e3081144d61188070a26707bc02651318b8a060431c843903fd43fe01790fea25f0104027512d8f96220a895c9c30f8d44a604e8123020d449e06f80e1004940de041903703fd449636d84e6a247004c0275121830207fa88fc8790a46214a827c4af209d44762dd840aa23700b40d080b90b76131420751198082009288bc5010841107e27a841ea22b20bc02d8615049e223c00681fea22718540c091118f962262887c44320e543ee87d81fea21b22e42a8510b807a013287fc63520da413287dc837113143ce2419072a13f09740ff50918a3a2262838c189004924d64318934a0c704b4013806ca09b1324203501f8082014280dc52315ef02740854ab7813e0452132c26520c12ab6293891e954b18544fbc24f040127c630982570ca917ee2fd842293930014041496983ca07c41794949895a011c04341cb8076072a496c05913912486378901e923f009c4a4491b8d7e27c2277c6e909dd246602e896892231b9c4fb4909840e4242483c11f213d241625490709207018483141fd80be07f2101c05f040517e637385f88beb1b9c2fa45f78dce17da201c3ed0805080602f82009203017c826440787da101a200c3ed080110161f68404864b0a8c19244ed8dd213b237dc6e30df51bde37186f68df31b8c37c476d8dca1db23b7c6e50edd1da637287688ee31b943b8476b8dca1daa082c05d0209042e02e810a82130174084441d87de1072083c05d020d0ace15082b2856f0a8415b408380b6020a20dc3ef083523ee1cf901a80db016403648cf854e2a9243bc877156d22a62588af690ef1234556486390ee218a415c8771055200643b8800912b244444a484f9222213a436c91111511f2e43687ca90d721b4435483790da20da40fc86d103d2036436880c8feb21b43fa47e790da1f9a447c91b111d14b6467852c916b233c45a48ad919e22b2407c8cf101d235e47d88d6911b23ec44648ff924223fa477c921123d235649088d490b7248442d4839925a20e2408c92d10211f0e48487c29113242444448539232214a3e0c9190f8122de48c88ee8d33241c34c4897920a1a6244ac9010d31224e48186988a5b22dc2964441912a1102448c8930881223e448844090ab225c2204853911e110216ac85505a9214642982d4909f214416a47c5909e0b52007c7c5001d1f2e3e5800e8f8f1f1c00747c38f86003a3e0c7c1001d42fe032806302e5163e030858ea0ff1bb483f47ad8dda1eb23b1c0650ec52efe1838bbe822f019408b411380ca044a08cc0650231046e032811a884f0fdc213441f87ee107a042c06301090236031808c8ef31bb43bc4afd86062bf219ac2a706690cce15383328f031bb43c0477b8dda1dea08ac0650229130e1fc84c280ef018403b407180c201c2204c3f508111dfe376877e814b0aac05242c7854a0b1a810c6ef204117fe37785fea03b1b2480e442587ee1092210c3f70841103e1fa840e881b0fd4206418b8552062a043c063010d40be031902e80eb018403a44fb8de213ea044c4b3011129f62538a7c80231e0c0084c658dc63192812c3f52049252602c811f013a252403648f78a6642fa131c26305e5231e46388f6a1e3174c2f186b4a1df016430a8219139143ae3b38654807b00f401f82f2a1c7184c32a50e1a0da18d2868c3f508fe136c20450cf8e5e1552823c2d50d32411c427408980c601141338088a1971b543b050c386160c54064416382c60bca85fc5310d692ade55b8495092e404a85cc1f505e542de6c881251d6942be3e4880a90af0b5443b885695ef018c29d816915ed42a66c58f2f024e3aba3ebc91b0fad3fd61fc845e88170fd42054ff39fe61c9c7fa4df7841a36b26f4cde9025204bc6ef4de99bd204846fb5027854e409a47aca7715161e2c54148bf917e23d443f4af795ee0452569c72f0c6d20b6569882ca13300ec0265077a0ee04c40948d76a0ef364c0928eb680e701840395069939a27cc13f89eaa06b11f425e4331854e0cc280cc31d1e21405e26f8562865f0a9c197501187ea11dc20450098e521cbc7b14f7187960d8a41fc86d107d2a262d18a8891ff23fc34c4e9b87ea120c2044de3802a06d257bc013010d2056467881495e3018483447ed92361fb23f7c9090fdd200e4018ad3923221e2459c91111652b2e01d9060957b00ec028408b80c6022a55bcaad201a126c8044aad8922123c8084aa98042117a552c711065d2a761fd86b4952b0c541ef495b8b2e155221cd05f11c510de21c843712b501ce23e8072952313142ab4a8d91d20d8c434c8f510d11f7e43687de9513137c2b24a85905a246441e48bb923622ea53ac06114e92a061fa84830bce102a53ec06314eb00ec0434a71888e110c536c6f10dda161a534c2ad036d202647a88088e7b1cf43a486b494c301042114a5989c6032a523c9c3118128e6222844b142f0aac1548024940f40d431b48eb918e) (ReplayFast.packedGroup 6 0x4a9618782c2883f12a420f426381e2098a951c45700494a86113806ca3c7478c25c529f8f8620c4101529d81ea015294dc6d3137d4a663298a61906e23e221ec4a114c110ee01d902e86c71cac1b1400b8876002c21e9293063a4a5e40592958f92080a949c31d0252042a948c30d058517ae15d81b28957011c25545d98bd6176435a528f8922118c8a189b523f54a3618281d690af0a8c1d48856a5170704944c5b30bf12aa6032853f06522aa2943c05d0c2a085c18e844110aa20243e4810b001248da82bc03120ae22043e489c30b8a11b40c082130c2a414c91b8639055a0c6c38e8398a50b122411f8076a4d311f448152178b4e49a281ac4a1242e40d2867c51d08e2433a941cacb250346dc928525789d2495a93fc48508b218f42b5527d894248d293dc5a50979477e44089c30c611a4e29784d3890a477a267c4d30d26133a93cc0d709d903be2a386c309a5039e07782d101cd49c69388f32a3e304fc8f85277922e1be293ac52f0952161a939c0f50a31435e0ec90d70df1134625f84d0a4e30f2c79150478b66411a937c047095a1082936c31507c5497624c925ca4d71be446a890c95532aa408c5269894612f220dc499083511fe23f840ea3971af437b50518b06315e1e2877e97af121c598c14900ed0d66371830901a2213a1a9c35306b20d1c62b4b2d97ae3dcc596833916613dce5eb833d06862f626b8c22d1ae12f6e23684631ba92f5e5978bd7069e2f6a727c22b04323dca6b8c215044e3de231dc05f239518ce0628d70886b18cc21a863a9ab7372c0498d5a8343101482881a09b831bc437585129ae31b7c1644d539aa6024c6b84d5f9c9e37046af80931ba9393e7278fe3012238ea727c095011e393a933c57309d9499601c8499010539160478e44a4c700bc91c52618d7e468a92fc4eb1239497624a8e56a4b7184c2488852a4b3089431b525782ae1622482c047120949560938523020d46ee29185548adb017c8dd441d807210722b3c567088e15b2929c0e101b2013a928c04f00a2071c07b524f840a40ca8f9c11923e60452926c4a7097915f63b3857ca49705241198076a493202c3e48200940f11d4503806c883700e420d5247a03602e41a28556a48b1cbc2ab51298a4644a2461c8bf0aad21ae43588c2a48720344615241863a226441b8200a47f1f54036523d880648ee45f8550a473118c20152378c2a080a467c0130a6a04fc08c876300ee15a41de8379119d48d62d584bca21f443c56551938912464a919c4b31595099601d8264a46307040ee522f8c1206d2468c6bb0de92006076859f10022342916c53b022d1c3e06880ec8e1b1c34387845ea4570ebc3b5522984a20802913c51d08ca2152912c04109551e8638587a10eb1488e35f86f8a4431c244ba521f8d86153439a521d86fe0f8a8a3c047228d486e381876aa4333cf43938f40a42f01042108505009d48563cf83c30cbe41fa86fc6bd01d2437c37b52138f1248461d283d0a41f196c3bf520d87460f42905c477081548261c689bea3df1af43c691eea40f1b644df52058f260c0c37b90e507a1480e385832c92b714744ad52018a5e12bc22f51ff91ee1cfc2b151fd8b2a12e28fdc59b0971477e2d691dea3f30c6c10051f790a6238c31b51f5904e211a8ccd199156d47ce1de88cea3e314d42b251ef8dee43941e751ed828a01da8f5c53b23d304dc55b51e78a6a04628f2c71d0ad1153e22090590a9d478e429889aa22702742919112a3c318d48ee881f903e23b28efc74b0ac547760c0819ca3b7148c447513b813a44ea416c031105a415a8ecc01300a5475e29d8178a3ab16ec534505788da415a8dec6dd2379474e89e810a86631c4419851d1843e184c8e49184a353017430a8899101a20dc8d451cf890644da8e6d0510339454e24b915282db05b404351a9a352041a8e5c615041a18d48e4c9c310a9471e2588086a38b14e422f51c38062171420351c18c2a214a8dfc13720e52a262978145151146f60d89096a377185444751b9826e43ca8dbca7507822b2a8dac4b102de29d20ffc615041a07fa8d9c24f236318540ff51af829e41ca8d6c1ef036d072e2568041039546ae020919ca35300240ff51a7890e469609f9072a3470bf437b51a185da09b2896c1812259467e4168404a33b0fdc482519b8e2a0efc3bd5199877a04628a1c02f2285465e258816914e946564778732a32708dc03a519184ba40da29ec53f0a7a463e2eb85e90d69463682c8440a317231c3f251898bce06da8c3c483120546162e2916aa307168c2b151818a4225d285cc1e7217103de07b80f105e545fe24d8852839710840e5842284c7021c1319060a2fb0eec197517b81ee0b1a131c3c104c545e601d903e827704ec8bbc09f023145d6204840b0ba613828b9c1a9004945c62d6856282cf185c0ff416382ce058a456c5290a56134445688969157235c455516f877e1c54197516d81e600f2410c84d1042077a85dc4df2175130e27984c2a2d7184c31a51698c36413e032904ea2cf122483945fb838e09b2255c4ab0bf5177e2ef9024a2cb1f243e3516382b6247a8b0c48122bf177c205515d834a00928adc0c90dbe032a132c4b304c9456630f861d0d690b2e36e82caa2af027408f8918a2ab084484f475d8d021d7284fc6170302427a8a9c617111d))) (q (q (ReplayFast.packedGroup 6 0x443c184ff158615cc1ea89710ed90ac600c8a7915d21b94008878313be09fc0df82ff05621a5435c86c315c22ac427f850d1586236c4a942b193be0c7c4c4801914f209fc17f82b115c22ba41d2871d00221e0c032806305da0cdc1e7886f12da4b7c2b787b902e62b342bb89ba863f006453c827f05fe0ac45708ae9074a1c0c008878306ae0f3c43888ef0e6a152c3dc8acc85db116c225806500c205440a585ad202d0ac6574801914f20e9438e80110f06019403086f30dee1efc48b85ad10ea0f3c19b835702a2262200cc2b10032288a158cae90e0600443c1806500c626a41da89df0f760a54570826f04d61ae4183864d05da1bdc485896d0ed61da41d8856f25ad006657483af0e0600443c1806500c61ef43dd8acd15c21ae400c89df060e1bdc485896d0eda15bc2bb857313762b0c1db80e302f5006600887bb15c21e0c00c922b04e324c40ebc90f0de90066327860715b9004600c827100222b940eb8ae90f0a015a0ebc27103ae0c4c1dc83e704e20a740eb41fb83ee3c420ebc01900222b941388a790f26015e3078ae0806b07ec52e401980c6385400c8f2700c2023c6cd4019806a36d45008019045e3cda01acdb514020064117827700ca38bc0d589df006a297496c92bf20f60ccc4db8ae514f20b641ce869d13760d5c17f82c71312029c060895301a242aa01acf15063a019475f40199b6a280400c8337006a29e49768a432586015c52e833f067a2b944c492072111015e03292c0806b36d450080191e2a019401a8a5d063a3afa00ccdb51402006414d8a78806b0dac85a401980320e7c1d292fc80333c546da8a0100c2018c00c8a43006a26241c48e431b923e2412480290302067c40b905f213e19ac7fb4035806a00645218f151b6a280402b887310e21fec4778f3707160dc45728a5d063e487c55886df130a2b84188850d09fe0b244a98ac3014e0c04130405784ee0f4a01ac019148609dc6da8a0100ca3b841c5837115ca2974382897510b621c41e94019878e09dc78a8db5140224f4032806100ae018c15082f7079e21cc43787d309d600646618ee11d8a360c6fe82350052060401a8eeb0c2a11d40eb898905622b9431c92d911c629743e0897501521a3c88042b1855a1c74362839522020c6c054929e83af0ddc1c78a5d25c62b9200cc27705ee0f3c43888ef10e6243c3e982a11e2a36d4500893d00c2015c03181d71b92358c6468da9046a00d46ee801913120ddc1c78a5d15ca0c7c3628735220211c404e802d2255006608e80192202468c05880ab15c22ac4286895280330ab403080190d7e1b2c1588ae1156235d441cc50d0191075e13b82f7079e21cc3fd87d303ae047c88086bf0d962b84558850d09fe254c561826181a603a20ebcdb514020a6413b82f7079e21c4477886f107225b443988250fa636d450081d7051e288a0ebc9df131209dc78a8db5140201840df81d704c209744968e8915ca0e3c32382489d131b1490d873315d21c148748a5c925b18548779301140d09864c482771e2a36d450080631c86098411a838f0c2e396c572892d2601075e01481d69c5f006c52181b725da0a5c53c4db588ba112c0328061003608147cd8db51d9a38bc7bd81b91f3e3c9c11082251f663f2c15d8e890c953e7e1028f9b1c5e4b9c7bd4e2f9f36018c71780611b6a08741158f271f961a0c0488fc49f373e7c03092f5260e3c9c34180632612084471080911f354c260308d9aa60f082c1038da8a5eb081422e844b1f3e192c00d81b9036a1f3c52e81f7144626a41498a7905123c9a7cfc20500c24bd47cf93091bba082c9835309840a0834983d2e71e4d3a261c68e89023e262297ac211042637727cfc0611f3e3dec10c8da8a5db0ce497a52e994024bb497453058d721bda981c1bf03b14c063629100a5ff0194030815113120cf485452fd94ba43a457452fb8d7e0aca97cc30b25ef1b6484b52e980c2006c0dc92e91b094bd61a88a5d25b22b92974c01b140206e497452db803628040dc92db21154bce060814aa5e33804702831d1bd54bb6976822b25df084478852ed80c2361c975c2131b2d4ba677e82191dd944ae30a8181225618d2973c01b25cb07a40da41fb80ca07ea971c70512e94b861e1877ea5bf1e2496ec7030ed94b6e13e8289050e288c53c89a913bd4b66032837920f94b5e0bd89baa22700b488952d5a0be40e410081fd087e002408552d390ea0f52902c8ef121940c6818819e930b1ae4902445380ca018c0b9845b08a626143db87a30b0d09d61768274a5a31c243b652cf80ca01841c6855f02a14b3618686dd035e0b2201bc7090aee1db201ac035006e213a855d0ab07a94b2e333826ea5930c4416352c786221b4c84b52c590d21f6a961c06103560a6412052c1a0f60ccc16c869d212d434e36f80c721a54afe1b490b4a263084c30b825d226107ee1dd907a83f307e40fd9110a57b086495dc47500d926b630a8a06912321f444847a7862e1e9c4d6525187824942929c05124a642e295cc507129520160ad8919100a4992949c523063a4a4c8579228a56f0c6417952b587060f923cdc3cb0e561e6a959c14925514ac60c089008eab1d5435a52af8a5e128c2d2858ca55b08e403a52ab88ae198a954c23900ed24161fb890486c70f2c1b152298c2e48a2953c47d242d) (ReplayFast.packedGroup 6 0x1bbc3788047084d4456242927f0c9543fe91d9142a1d701b449f84029007450c4019128a1d3450c49f8d62a1c312442468f4ea1bf16542cd8f68a1a73d842ca8f66a19f3be47868f6102cf06040b350c9999e333407b50bf9e2a166478750b58a4e214a855c51d0c2e45fa773c5230a3a3b9a854c03b2091425e258908b82d2021a4cbc593132d422603692c506c141de0098086a0cb027c09c82bb019d14fe29f914ea0c7111c826c4590c95406e01181b2a02f027c08d4ff7888611443254fcf8dba425a7e5c6f101c60bca7e2c49b21d53ece0f980548f6300c43d84fa1841a44527cfc47121fd0b4687e82d09f3711b48984f8984124a4a7b9c47524b1233e24388ce86a70d4c7b94f7b8a4e458a775c46724b53b8618490de9d9b123c9134ec580be454a27bc49123f5003617e84f6801700340054e898d761be2727c22d1c9d390e185921c956311b45584aa5841a2a92717c02f2099246e150891a94bb122452e4dfd876e49b26eec2fd25f537261d292de883b126420e4db787564b425edc46f17b536d6243924a9b5311f403b4d8388da470a6bac2fd244514de1d59220898714dc2614a89890e2a226b1c47320c5330e091901a991b11b4870840482df12c40b783c301192efe24391ec95d3121c9594ae587024be2319c30f0c652b8636c920895bb185c1014acd83de0152561c4790b564932558c21f23092a76297918294f314d40a0856a94bb08fc03a4a43828641ca511c47924f9280601d884493bf29f421d89bb878209b24dbc5e1036926a601d9073221e110c9404989894210824b8c90f10b9254e2148834927b20644184935817e0092496c45f11b70fe454e48058bce482a3e7c3ef0a3a125442947b98b060cb23c0c4810f011ede24391f08f63473420247a589b63a6a3d1c51d22fd1dae12b88048ed300ec53e925108751a5604e88048d1f0de48a5466b87561c2419089350ed513de97d90c924c1114e02e831d0c2e474a1d7c59524b622e48674355813e044a176c4f70b110b463bf877d07720e5a158c7050e690066360801884eb41dc854417b8aea49e20bbc6df018a45ea00dc3070ded0066316870506921cca008c06500221e0c00c8ae500360cdc83e8a5d02ee280419d8341068e29e452189890f6205ec869920715c224c45588953121e0c248e5417780360cdc00c8ae500221e0c0bb8a790f622b840bd8931121e075c4ef92c324c2290a0ebc3070df505ee032801915ca006c19b907d03ae29720bbc06500322b9400d833720fa29740bb8ae9075600443c18061067a0ce44c48a43240e4b0c4a989df06024194323828f04ee092451183d5031a06fc4398825251905de00c8ae50f3e004200dc01915ca00443c1817714f2006c57490e90f3a297457082d10606015e439890f0df5006e008801915ca015c3a6801b14ba4b643e792e8803705dc53c83a50022006457280570e9a1e0c032806305a21c2443784eb12da4884968876b0ade19341588a2300360bb44dd83c104ea05ea176c01915ca15dc07d8acd13124b3c974401b8562288c147801a85631c24008878302ee29e41d2805705a221bc275832110e6243c00d801915ca07dc50087af05320e2c5708a43177e1afc37b401b80322b9400880570e9e05dc53c878300c2018c00d8a5d073e0b4443784eb12da0ac4574870924420c843b5864d04de288c0fb825d04a228046ac8e37071e049c4c442b182ee29e400d8a5d05a221cc487835480af0064572801100ae1e7c574405780ca0064572907d14ba1c2402b817714f20e7c008878300c6419450082ed056209ec4378a2312da09bc326876a85db0064572805720ca2804032907d14ba004403080631b6e3e8410c81f71f9e4b2c511405782ee29e413b82ed00ad0d5600c8ae500221e0c1aa42ed90de25b4439890f00ca0064572907d14ba0e7c008878325fe16b456682ed15d20d563ce8ae106061bea18fc4df058d0bb6008878325a215bc2bb90bf137505de00c8ae500221edc3d18acd15d20bb42298177137615dc79842ed8022006457283dd070a1d341c092da85a30e7c158c01915ca00443c183d106061ebc570401b80322b94008806500364b643e7907d0e220cd450081b90e9a0eec845827b1445015e032801915ca41f452e80110f060e7c1e782ff0606015c4ef41d780322b9400887830f6e1e8c2298acd15d226ec01bc3ab006d03b60eb89228033006400880ed0f5629e2076c01921d229741cf833f01da261457040ed80321e94008403581a603b200cc01914f20ac451182d1066e0cfc01a42d180321c7400882d10dfe1efa168c2b114462ba400c8a79074a1c0c008878300c616a418f90bf13760b44437896d0ed64b7c326857b04de2b0c13b84fd0a062ac48f78ae085a300442d490bf13760c7c3c1920c85632ba400c8a7905620bb4168831f242600443c18873121e1ee49828ae0863f0c0c1808ae10a1e254a176c355063e2802168c01100321c743df8acd14f22ba4381878305da0b4418089530a1a141c5588ac32056499c840891c85db006453c828305d90c7e19b83512586290a176c01100321c743df8acd15d229e41d287030f060bb455883af079e408c18f43af95d2006453c83a50e0600443c1886f10e225b447792df205615dc18fc337067e26ec4db8a5c85db2b345748a79074a)) (q (ReplayFast.packedGroup 6 0x42ac3ee5147854a0332641c2691ead108627d851084d309a496b84ad0076108427c8423190617f44a4914719a60f048d1426984d210a496b8f1aa5b71b542f752d981ea137c28c482d86160bca134c03b008600ac96b8f2304d23c94309903b1dde17141158c8c84d312cc01d846f0112418466b8cd31e0609a410c80f72266015477781d510594b5e04a80429ef308741058f78a5a3047c73d52cf840a01c2965c49b21694b1618e9228810b00ec0425243a582490c89452c3948e10d245fd143117e4b0629184c9024615424dac4b9136a48e295fc6f10dda162a959c71d098a159a94fc2510c2e060487d5281911e23c28e0c05f238147f624791fca4ff05dc16386d90acd48ee1da83e0a40f1bac28b51a1876a09b28c1c46d080a45de8368638a1ff184c3d150c987963d6a855ccb31e154056309849710a53bae3de83e4912f16b42b444d984461cbc8fb40a189b20282296c52d112d344668880b486671c5c19944c384463c12050c0a10985367e30a820d0c6d353602f90aa9a5701747754d11898a3442546c3cb1519347630986369a2314bc38e91829a0304dc8bb491191be244a255c8ff11ba2442021c4ab008634046a68d2b0fda344441a8d1d1101340602184ab19ae33f480a8d010c2649646cf501588c648cc1268ccf1f7a367e3f68cca839723f448540439b3e3c746cf84ab00861fb42368f0b1dee072c41a500b8a4e4a1a4d4ccb3110120b60c09292857320b489541cb9102171465940f381e60ae20cec389036d010e6cf8dd51a96072c8058d4b0fda432480a8497157a45fc4d481d50086110c0ce50c99a9612cc8bf4d9f895632d46cf90ff219246843f68eee9dd7148c77551a1906a00c42e288810f9246847928613191a0814114807100ea3c5c2218487027a050c53a8f1f1d5a39b40ab8802a34348cc126912b1e05434e17491a0a19f22044e18434a193118c91d928101ea1fb486490e1253e2af40e3824d08c6488c13682e1236e26a42218075040a481c93f90cf113a23c425c90d30c26195492c85771df5433e417887b219e20d48a18e68a53f00ec8878acb010a110c0ab8075240e49fa89dc05d22754a4e2e287b0a4ff488c93f861524b239a475488031df143262599233236e4322946c52708a548ee01d83fd00c612c43f6917f0d461ac450b923b198d4326126808901ee43247de8cc6a50300ec027527f9e1a3aac4018e6aa4fb0d4400652678b8a3b22924d2490209496e16d826c8147028c0124043896246d402190b8a4b300c42e2821f1919492e15282a9036d48ee2f785c51531489e11c91529f5b18543098fac858706ac1868389058543fe6cf84ab244e3d9467d84630076211455e917f135239ec0f78443023a01d49038ebb0a4e488c7af84c90b2a43fa913ccfb096245fa911c48720e601d4904c1490485454e0a18070a0ef111403a4d9f9b3e365a0f6c1ed03c60bca6cfc4ab20ee1fb46cf80310b8a454c6e18613191a24246d55153906a22043e49153246541de23184ab0fda41da8f8c1390231461606c82f285730ae40645153849a36ac895c6150426448283bcd85106a17144408cb31b0d3b263098c8c9b4b148c09492869a93469c72f4d47877609b2694c6172309339e2c287be996b0fdc8a981ca990712b489544ab89561bac17582f10de200ec6738c831a9a34ac55e846d009e03d40f78cb51a22171468e88811c5e360c6a484c5090e144483985ad0b4604fc3468175229134762e2846d19663472673c6f10dde00ec212842919cd32ce4e18a389903088c5694bdb896205a483b811a9473083482144ab89562f6c55e81d503de28e46a58c8094732af425581ef03aa28e4440881d23e234a468780310b8a087c8ee8d1a990345fc90489a897b712ac6dd8dd517b628e444089c30fda36944dd8dd50c2a36c2255d223095528e68f892231902352c35886a3054a0ff4031803b157a013c50b8a3920e603d40f78cb31a1e17bc6c185c5148a13241578ec91a8d488e2148ce50076018c1fb8a16a443207c31c521d84a219528fbc61323ed2a361118729151a18da909d16f0b19483600480b8a3e312ac8f88abd135245fc0ea81ef2413122c22184b10966067603a8205240e06747ab4ec982923cb20cecef71e3a06740c08ec8833b06747ac4ec988da3efc7648fc300ba149c8e8426784d2099c07b508b896200ec84547738ee616a42c64fbd843e18547de51fb8dfe18428e8c3ed23a147c62558d909d8f03d4534c09f0272032a3f6c03b207507fe3f6882f03fe00240be8a69017112ae76384b109560ff48bf90f89f7b47c44dd4ec7895647ec8bf844300ea12cc24589a9157a07bc21492071e3610a47a684291d8e3d3a0cec0310b8a2ac440f819c9d8f10a42318ef50c260fb455891c311c63ef485a8ec6a40f04f412151fb89560ff487c51c384a208348e151f1887244828f7c9c30c711f1642d87c4a3db027c09b80caa3a7050c06751cd813e04e406450b580ba42d28e1c16708722ac280bc53b202d26ee2e2821f0c6912ae2568047084617f425589491376451a8d1c0f7217201528c2c2510ca545fe01d9282a2c704f4038413b8a6a04ea8a9c0630076285a483c90722a604b475b5153920e39728a7c2a5055206e28a5c1311ea505b60aa901702a1010e021816ca263148c0938554a257) (ReplayFast.packedGroup 6 0x329c1278d20855308ec1544a17942e32ac04a8c6a942f32ac13b84b505c60b840308cdb01263384648803b0086285c2268acb0cca09b266dd353195600ec0498c909957334c9b98c91012231ac8c9936519f6331c2338ce519c2419c9b482050466333466d8615195618e439790d119e532ae0c09067040a238c473905f103248dc18e8cb92372067c6554ce5a6e63244669809118d6464c67d8467223233949b28cc70926016c4a9842910fe41648c18cdb1b6a08cc8a98cf300e232ac2649367023a4dbc9bac43f0aad460e9b98c9119a602446359365198e464c67d911919ca254c44087c90852171401884670452333430a81812306414c1a29236a6e742a466953719032066a9b7c3ed1b6a04f4679911f197145968b29236a233018488c535380c24d4a9b2c23126c94db60c0819f805a067a9b5c233029d0aa615482a50bda06e29b4c5bb20494d9e15382a50e3a1cbc3938cdb1a060f741c9518985520a948c4536583d24caa88cc2a905560fdc88c4bdb8a762f6a9b1c03b26a531763958c5ca28f03d48a3531b842a4c6a7ffc47308de3ffa479c8f31b454d8623888e3117218d42a885bb098a10328d8c0b5001246c29afc20f224117ae11781eb057617aa9aec44f0ad517ae067801f0bd5374e2378dd2a6b74c5c2ce84b895bb060402f8adc88074c2c201527f861e49fa9acc16901194d5e3f880b2a67b121499e44f788ca13da56ec09d063a1f0c4188adca61b083c98650e9844e43a29aac53b02d204528f8c09f23e14c3618e8adca22711c49864df58e4e37d26d4c233027a36a2479c2291b892226238805f2225001630984970ca623c4479882f111200148d8535387ea285a950c0292541232640688c8a533185c94c8166a6a303dc027534da69a368c10c8f74a69b08ac9a6534f93da0654501534d842636ba56ec18115b94d2e116822b1f094a5e2938121063a060430b820f252e2bda0cfc2af033d4d2601480271d0940c609582af206201b28a9c23322a5477610991dca63b00c4109931ca68f10e48b553458062499a9a1c67d1b2d467e018919f02cd1a9e353818a9dbb02ec40dc7f11035374e231846b1ba5399e95280549cc3047c76e41319cc204940988e66a177051c85d42f399f633f417950eb88de121429787570b4643aa9a0cfbf04223e5a99fc0d902e94cf63ab92e88eab1d0c3aa53379d66047c73950a78d4a429a312c69f0c49393e124829e9ae3393c6b851d7a66e38327d8c43f04053e1e8eb81189ae335c47d882111f0d4c2698481b2931301044c4533b8cfa1a2403e8f57012201f470853399e6e1664798410b8216002410153378262381297dc72b12b54bbe22c856a9f8f1cac2ac4f9d9f8e08447ce5179a5de3bf28b6c757090a192a2bec49f0a4e056c2be51158eae4452132c05122da015203ec68904ca45e433892fb005601f49968f2d045a39d47ac92fd0d0e3d6a97dc67125f64cdc996802b0122378470992fd0d0e385297dc07d25f54cde03e822d25f54cd61dd8118a66307cc80f532d83e64a72994c3bd02f14bee0488e0484cb4cc49968265265201f4237802b266a20d42e288831d921f7c79a92fb1cf94cd6998932d04ca4ca403e802b1de23bfc73492fd26671a1c780533194024cb6338932d265200ac99985c526614cce99686891ded4cc63448c8d0c263d628a3c2ab228d4ca6727807d83e62af403e42d182820b4203ec07d265200ac3449333266216ec0488ec90ce23d62999d3290056380430a93330b763232999c07d266308bc997c1e925bf412c0da413982722ada054c6150c263c4a03ec689265e4ca4313846f00560fb402c932d1c163bdc78592df1cea20d415c818110f2220c03e90530fbe1f04054806ca65f029c99483370c4e11bc0158277265a382c77b8f0b25be0ae430a818104b2460c3d890530d8a0be488091f503bd4cb69948671005602446ff92671c254ca6992917926514cae15282a903654ca63449328a64b0864992532984323804993c0911e154c961158eeca6474774700532184323802416c2a510594c7e2dd8de2801b1e14006531d8b8a44ac49e91dca6373534098923ea6331e1c25c53178e52347298ac1c121af0c1c86b53138b8a460a988c599097124fe2378d63127e38ba987c5c50c69153e24d854ea61b1c9c68e530b90fe1fc405d53098dba45ea983c44122af41642ab513d80b2149c89e9156a60b0104212454f8e4e184c237805907da165c28e87a30a9e238c1ff8df4a5ff1ab43ac511fa23e450a6fac6130c61379e6fa811f1bcd04160ab8104a5fb184c97e50cf8b8a433c41a52fd8e5204ac50352fb825601b22a2c059110221e444189c310a61f7c31c854500d914fe29f811a895313d42548588a5f3171431c52f5863a049496a923ea5db158c509c4dd142543ae01585630ad2131408e90eaa5d314d40a08568a39b0aec8e652e7823e4b2c91f52df9eae171477b48ad863a4b52134c5231159010e13480431e394b5e07a9132a48b132428e9244a15704b4641c727140d099e24a90b482c70df41f24043807609a464180431eb240ec77b91c31e15010e134803b19de33ac259804304ce4182021c4b304d2010c01d8c8319de33ac112846f005642ac03688450112021c02a8e7503ea047c0b18eb4a15709a40218c83007644cc77b85c508de)))) (q (q (q (ReplayFast.packedGroup 6 0x38326f2cf171e5a024c7024131858204749d483b7274e2c2493f813120e6443c03984471bc904c608e92a50262044c6f4c0132075379608b8de51be639046f48e5f01263a8a720ce4101263cb272fcde90242024c7724df39e2e3a440908ed29bcb39946f280931e2e04bc0948e5e9bcb37a46f281231be53996796812f025239925e1cbc30a9a2f1a9d5c443088e16329d4c30f05820f7a9d3c2c1061e0ed41ef534b8d3e062a97ac21525e935ae1db8174817f0c3c05f8d6aa5df0d2459b52df971a2cf45a78193216d43de3c28b849cc3121c4814131823a49fc0984d65824a3ac20c4c18903692f3622284550ac904c66b28bcd026204b47304bcd9aca2f3285bc1bf21ad0b0618782c11b0137f659d86bd216d2cce3448f2c91e717fc30842c18d6e1b6436986dd166643dc14d80c100e205dc20682c1053a0a5413b8b090d0e19f46fe835504ea23ca87bc29d053643da599c6dd053a0a6c59990f7a5be4a92599c6dd02ee1b4c36c869f053a03042b387bd24da0b9c3388611203e17fa479cb33216e23cc87b8d70a4f3112497750f796260ffc80248f39e824d2c47950b796762cac87b8b14a00b2cd45ad834916e52dae85b8f2c96b315ec93c4b3396b235c4599426592d209925b4cb691fe63cca5b4c72b0e5240125b3cb6716d6151c5b44b5996d62d641a48b329b5b0edc6d653a58dba0c3c6c04f878dda0ee4416434783ee0d1a0e8c3b50dde07444164dad96ee05c26c0c0f5058d0d1e1a3806b1b5935ce06081549acb3e1c6c08d65025235ca6c0c1211b013e1e09581309ad70b1c35080a496f72d745b0878b16c92dde7c3811296272e245af834916712c2e1a48d7096130c3c1d983df0d0e49b22bacb090aea2ddc2bd8b848aeb15dc2ba8b7a96132c2c58485731625354e6a98d6a9c8b4e946adcd5b012a39129d2cdb91fa6024471853a388e211d46e64423966e2cf42a38b348393108c27d41c583920712915c70909d625b49b7825124554dc628e859526e14e8669588e3272d47f68a1887d113e47f285cd0b921254e7e393895aa6e304b4234802708524ade264923c81b712cc01d8089009e01449b980db256d100642a91e310a6270c43c86310a8e100293ec1ab181d07160e2802490cf060418e927d06c20a049b88866a4eb07bc94e50c58c2a4a526a6c3ed08d6353271ed0c5235638cc24b866f1c79431671c849b092a38f49128e32a0ab071c13944f58dbe06e203ec42900f912a603184b320a901262d1852f09ea46742549275009243128cac6bf24c2465448651918c2e46429cecf851d860c747ba53898a4643ea9bdd15711d14c4e758831d1e0d406679990191d754bde81982992539423601893128d571a7435585ee8b6f03642c18174839f073c2db818a925b11f479392a71ed201cc8198af1237e04741028f631d7e147433d8f6d08e224b470a80071e2924b66818d050ed1207e8ee881f14711cfe39f863d0ea224b27c1cf83090612bc84652938426427a26ec4dd1539471601c8888a1270154028803f01ed42361fa91c522e93e0e22493889b4311b49494c15837e0a040ef4c0f861a4bda5dcc1c726f50c7e188831e87af0edc0bc43d387524232166c3d7059a0f4a5dbcb9d184e15ec6084a4f8d7e293c9304b9ba1263e0a5cacbb9172a15d45db4b999732303c5cd857b18392e6660a8b990ae62e8260ac5750aee30526b8cf331ae236841098daca60b010489780510a02180c982539ba066010a9ccc04100a5490e23592429beb11c46fa426787de099a960c46b25814e5e233916aa72b119c68e48bf88d622fa8fec46523f93b161f78ec493e3127c4f852b1840e4ac28ccc09f23310ade36582b6a6df0eac9b7527b88f249ea9a4c02b26913ffe2348ffe9c5f11ac7174ceb942e33aa6a5ca171a950ebe23283ae83f3017c0fc50fb80be43ea9c9c25d0d2916462828590800f093c24e815b1f4246a43f1800701054e461f79014a22f102c2068443222d4e3e0f7901ea71b41bc690538b8486419a9c4c62322e94e1e2388613239245aa7b9c6131ee54dd620585bb081218e426293748bb7176c2705329a6521d8a7bcc2251ef14176096905d1ac5495e223844324ca495c20d419d833a06d29c2c65f07861dea84ec6d5213a17ba9c1c01300a14e0610e937f8b8a24fa9bec3c104e54dee1e08fcaa6f3138c80848978e96225a2dac5b509c148b60b6922ca6ef08fc5eb533b8082108c3018050a4ab055c04e9254915304f4454529fa12e05a45ed80451a8e022a640c61308e2320293dc4a324f544c62399130a4fb0c7496a886506c149de103929e9b8f42a499d4d7b81a2215c93b4849a20204cc40788489adb1e4c93e4b57856647d40ee42b785f602bc15b44ab8dce16cc2554b5596aa088410e8f8496ab3f341138f7c96a717b49054b2d9f9a37140478e3e86a72cb41a98b5716a60cec5aa4b57869a0d045ab40db81b2036c0434bcd9b8e35b40918d7a975b2f345d6827d17712f36140828717994dce83083c1010d4dbe3848320814706d418681ed007a028a3b9c4af0ee5042e4068837021534fe50b8d3ea6cf0ecc38d5365889a41829b1c047095a108a9a9c25d1a29460e30d848524013486854804299f733ec68482111a2933ee10e820b1a0d33960319362995732ac12882571931336e02580249957) (ReplayFast.packedGroup 6 0x2e4c5d48bb3175642045ac40a5803e16b46b5801b07020dfc2858c67061e02941f3818b80760ed404640a588f2007c00d837d17ae1114230838106fe142c051847f02f60da419b830f01ea143c2d68b0307ce0b2417383b9076a1a8434f80a50316336c3338189056b24844598fe1056a3b447bd8e34916739940478de68ccf39146af8d870cce08345cd46679b12199c5e78bc907fe2f2a333c24f1aad0f5e1db83d709ab42a41f3444b8a6a14c405241e3861e03d433341899ef22e6a051c44b08b615aa00fc01b06fe0e042b3863306fa007c025c1e30311007e00d837f0702159c31980c506fa135400f845b08aa14d4052804b1601007e00d837f0702159c06284d509b614047c3863302f60df41b482a50ad2110c225844508f2161c4598119022e007c1db817925ca028c0218ce29167006c1be80a516021114225804b809645720bdc2a5061e006c1c0837f06fa22cc7c390631fee05ec3de850b222a19ec4b283b701ee03d41aa869b053a199e58082c88843056c92141a7893a44f20bdc0f500360e041be8ff7061e0da41bf88b31f0e25e433383b7076a022c2109063022e0f6494291611c8a2c0c31982c90da644546f98b051b0e05ec49a8d7682f705ec0d38b67084607dc1ff8b5a960b0c3c16486d30c662484483817b034e2d9c211827d07fe4d046b98b6c960707bc580cde3207525e623d84bc8ccf0dfc9428f8707020df48318ff7105a29b44bc8179215200ec1f390610cce09b24bcc6f118de25e42ba8cf892f31bc40358b9919f125962c885b0916719f44594935824e048c6a9492b888a115c3254921812a024470148b3861e0b9c33c83e68e63011404344219fee4eac826858c86ab1ef41f342c197122dbc2a38b7c80370c3c160801b05ce0f7a192c0f90a6d0c8e1d48322842b15dc1d892dc834b0d2c158417b96062d041d4817a8023262c0088024826325e44bd8024817f2dc45c68b4d11e62c942a382811c6d01be22692aa803737a403780bf25e604c49d483b71f0e2c240bb830f034a46f410a83250036069e5af8b0d17162dbc5c38b7d0aee09c40d3401b864a085403780bf25e604c49d483b71f0e2c240bb80ef00362dec1aa8b5d21ee2e020accb6d0f222dc200dc177026201bc05f92f3064a006c077c6bb0d8e2dc200dc17716120b047c393a9073a0edc098806f017e4bcc0d28215274e0c3c8de817b064a10841f2801b035619e4125401b82ee03bc0ac801b0e622c3a00dc17711662d6c00d8b7291671cc45b08b8d006e151c49987bb919a1672398c6f5034e242c5b1896d25b905665c78b7516ca2e4437a85470e0a243447787310c4e091a077c1770ace2c443dd81bf01de15dc5c78b7516ca1b8c37a83070a8e0a8c485884d02b23ada077c177160e2c3c58285470dea0ffc489890d11ae229c07784cd014e1a5c952818d0b991eee594857715fd10865b68b8117062e1436386f51216244c4b688272436193c5bf8607163e0c1c60a401b96e2006c58d435597222c445c181a717190c9618786d31b0105ee5a18b0316822d445a78b49168e1b1c2bb878725ba069c4988b4d116605ec2838b44842b0b04775401b8e0a0a8c37181bf060e006c48584eb12da213496e921b02b23ab41288324834b01bc05f92f302624ea41db93a71f0e0b045848b13084206947758177200a1b1c1aa856712421eec2a38dbd1da60854597831d1f4d085610a8fa68f772d8c5c88b11167a069c0fb8b8d1f52141c2c541a596124e9c098806f017e4bcc1608f8708420d5413e81a4834f1e2c49541a5962605dc584813100de02fc97982c11f0e4e9c21090050d8e4ea41db839d1602069472f81a71dd62cda0d3cb3d167e1e142bb81a6884305dc78b87bb126a2cf459a8b3f165e2cac59d87050f0a3cdc915891d2056108249ac9650cf23bac49a49659e2e318c79949359e2e3cdc13e8b51169a1e2c5a347bb8f760f920d2d2c7061e1b4c163896512ce2cac1408b15034a012c49a4b1380de02fc9798131274e3e1c1608b0916263c5c751860916922ce413c860f16413a8e78b8177061e3a8c5a4827d16713a8e7e781af1cca318c2f08f329ccb2cf459a8b3f165e2cac59d8b150d861e14915890b00352c4e03780bf25e604c458493a51625397e5b08b8d06922cea210c7bd166d0d565a08b4f06922caa138c6bd0d862e320d3cb3d167e2cec13892dc817f01bc05f82c102ee01841aa84871cbe2b844df80c107ca1a8436992a50b5a2a748b88455084200940d38074884301042104e5f86aa121c8394de981ea43d21aac2c106aa0f925aec7910f0e2e3a1aac0f506a92c465c18b110aee2e42490cb5d25de2e0a479cb0f00fe2d321aac06f06aa4a9418782c70dba1b4c34f807103560144020866d11e50d56060814e80df4ea41db82c1161205dc1aa8447022e046c4df80c107ca1b74952806f02aa134c123892080df01bc490c1ef22a10d569d483b705822c2449083549ae7165478e492187ca1ef406092a5137e1b4c3508ae102ee37a46b9807503562482720cf551bef3c840498e0e924314449c180510236010429d89209bd314d42b14355a7520edc5848355022637a4952492b8dea24ac6db413185823bac0984c6788864d72631c2251bed318663085490a96318a630cc610a9a319a098c0f5026137ce78f8f530126)) (q (ReplayFast.packedGroup 6 0x6c1be81d7034a2ebc0ae850518210576160801b06fa0c3c3de836917c61c140ae8c270a9a006419b815f076e0f9c13b829517a206fc26881710a6d1346361885d104a21b426880a7124d057e2748c2707562edc5ce80fb0646035c430881502bd057619b8505120e26046088b9d052a035c07d83a9064605745e841a583ae1b0c00d837d06d20c3c0d28ba709aa2f9c7c387ad1301135600d83370f0a1c0c3e241a583ae1b0c2a687bd00360df41b48337061e1c140d2892317661e1426a921f123a13ac4b6869692470cdc282890713022eac5c9829501ae03ec1d48323174a0576430807f102a05720d2c7050d86006c19b81a50646217448788a7860e1be20d2c7050d8615343de801b06fa0cdc18788a712ca06944918934834b0edc1f3830710ba218c4128929034a1e1414a8c1517a925964918ba0926b0cdc5d083b707ce0a545ea83a712ea05c607c817092471c143c287c59246487a0ebc7bd0a160b0400d837d06d20cdc1878ba918122f7c18387050f8a30343c2893503ae0c8c29b8b97024e048c1db8d9b1cfe454c1f341d783ae21723e2c50b00360da41be8bdf05460b0460486e30f7a0cdc1878f870a0a241c0de8c03172e0ea419180d70f8924d6285801b06d20df45ef82c118121ae40d289239246075e48781d689ab2e9c26a8b92924f428c0c681da920f160c1eb48a78f7a0c3c1dc8f8707ce1eb60de91068d43006434fc0f52599077e0e081de8d2f14dc6db80f90ade35aa23fc01b06fa0dfc03844619d52084c75d42c18c1200620e2c02f1c5e132498540ed81da36320bdc9070582364a077cd7d1b9a048c6b7401f99ae0254677401980360df400c86df08c1006607a801f00360dfc1be80710032364c187801b06fe0df4038840d02f600641c080ef022e07143938bff18161eb461041c580e207141ee8d9a838b01c434b40ef861e11fc00d837f06fa01c4206817b00320e040e280ef04ee1a7c35083b504fa314c13e8c4918821eb61ff8d8c8d4309dc1aa469f8e4e1a5e1aa83db1b3503be187801b003203ba22ec3d91e4d03be1bf837d00e203bc6c442c1a17a359a0e2c37f06fa01c41c082a50a220b04378862d08ba36241ec932f12d207140c98d8488bb0a1c13e81c508ba0ed40e3882c88bb11745a741d19736087c0e8417b803205ec00d837d06fe01c46cb4423921613ac9b742b5837e099613c90d881db3cf40968e70803303b400c80f5081a0c3c0bd801b06fa03bc1328355010b0edc1da808484cb2c0c15a808f1dde39b479182651e310ad66ff8e031bc2381c9c08e1084cb08ac9bf40ef86fa0a941ec932f05921a6c4b4909281db006400f817b00360c3c15280ed081a03bc79e81590076010c253937306a9056615a8f1e81df0f6467a826481db0064211847f003e05ec00d837d06fe0da418782a5081a03b4164869b0d6e03bc13b83d912d242a4416938316ee06f44838b3b21b22c52077c0ed1df23cf47af8f1f0b8a023c04a8b391c1a3d4c4838bdb0b5e0f5c53e40eda65e2c0467a8f1f03da023c1db83b5010a383200cc01b06fe0df41c08019022e11fc1b480ed17f630846038be1183e305c59c87910d8612dc0d285a1119a249a076c01b06fe0df41c08019022e11fc1b4833701de2fe45ee8bf717fe2ff438286c70f2203b439a40ef80360dfc1be83810032045c23f836901de0ffc00f840d1e7903be08b8c0518162f7c60487910d8223444878b351246069200cc47f02f6006c1be837f06d20e0421182c100d62d9c206801907fe056413b806b05823d0431680ee82b301ac00c83ff081a1a5a077c0ef053a0a5496f81c480332dcc5ad8b7102b2006490288d08d2f3d0411282191f45108e00f817b084606341158f9c8847007c0bd8697084608947af4697803e006c1be932f1df1199e489890d11ae229c2e6869709991356382832324be069223fc6d300360df4230c30f01ea2c0c164445d88ba313c2a48c4888bb15342a58c4288b7350404a8c7e88473f9c10c8fa68583318416041178846116c08b8c1a88b715342a58c04838b116c0e2854b0a8e2c6a22dcbc5178e1524593444b975a112c22e879108b511765d7828117a1116e5d8828117a5112e72a808f1bb10ad60478e0c83a308346ce41c597862c7a08bc5491815029622e92a28147116c22a8024803f03d405285350a5e35ac22a801b07020dfc00f850b0146319c287844b022e18440e8808b061e006c1be801f0a1e0da41c0837f0a16028c0528455089616b408b8bd70b5614d42978d6b0c22074458082c90d6e14cc3d6850508fe05ec0e281bd05ce0f9c13b846103c61a7c35041c583a21bbc1be837f06d20e0419b882d07b2199c0c48e4508de0ad208bc30f03de071466d934b0591029600f801b06fe0da418780a5022e16b42d183d6814b007c2d180a482e30edc26a817083c738049938d86814b006c1c0801f0a160dfc2b5837d17ae11fc0bd83691ad6143c28285ad014a09dc1ec90a903e6184414a86ef241e2c0c0f1882d0d6e06f4230869f1167361c350d2eb1b091a7e230806b0d3e43645c68b87161e2de45c788f30c5a15ec72b469f96522c645938b21162e2bfc58e81f70c5a15ec7e4446188c21a7c86c8bb30f0a2ec234fcc0917fa2edc60f83ff1e7d11862308c0917fa2edc60f83ff200d118637a90d91216) (ReplayFast.packedGroup 6 0x34cc3098c9b093e06941708ceb0d5e1a143bd82ab1a4e10f42f886010ca6492c47881671a110aae7938d330c260b94691846d0556238c31a85bb0b8a492c68442ab87de184c02d82a705561f8445b901524ca3f1428d81571a5e046c9578cbf0a4634b2172cf271a66184c23b91891a12059c4788fc5242e34ba0b3c82f02ce3452160c67b19d5003600681a502ba33ac300867b0582329c652924b24160f6c64b42c199d6057417186b10bfe19ec30085f1034a4464925920b0582023c64242c182ba0bcc12b849f0c26194c47888e5011e31c45588c7c801b00340ae8cff02ba0f74675867b0d0a10f417182e104e60b946528ca9192e327c64c8613092e470c9588c9d20be20bc90588e311e216ec304911321c63f1421a8ca11946169416042e5893e023c6638ceb02ba0f7433d868505c60b8413986b10d46112c2dd85ef0c120b943098ccd2562417c41788e311e2195423b8409086a45ac2388d0318d633cc160855d00e5112e9058ce105ca470c666400d99d606940ae924b2656191422582e10d5e1a8c16b86850c121dec1f0875b031a0b8c170827319560a9c152845d08fe30fc6158c3118760d14006447f85162ed46b68bba88bb2ef41458c3c8897069499582391922023c63543dd995634dc9a98c9a834b0574675860b0c1e1a1433d81ef03490f5e11c914e85831e143c38c4c834b0b8c90581d505c209cc16081a519a60b84357877b05e60f5c65283db993a470c64c43d784ae023c63e8c8b190a2ac42e288ed18aa314441f878d05190bce644808f194d0b0667f8cc724160b0464d8d231a6611b42e286130c6a238c82f909f1a290b06171920b05c21abc3bd81d504e60b0465582e519c20a9c152846d0c2626ec2e288ed18aa30d46288c2f107e0bf414683390f1a293a160d03300e6482416042e585c60b8416b82e505e50b0690582e10d5e1dec17182730d461d641608d511a9e350c65085c504ae3154628878518a50b06351920b014e1acc27386af0eb20b843bd82e304e60b5c15382a519c20f9c26482c1055e32ac6228c331892311c62585c50e0a1e148ca42c1985a0a0c62d42b58c8e1e145434265950a0a3202bc30300ae0f4212fc18d048506a62a58734834b31c464b808f1a1105c61f78499238905763378cea822f16141e280e3065a1ab427d4113875a03444264103820648da00fc9710df1006e00f8c6e803300641eb801b035e0142052cf211ae63c7a01fc03f1f4608646dc403f841a08946d7401b861e006c1eb82bb003206bc23f808507b60f740ae837d06fe0da41528013007e00ec01e8f871b5a2ddc37892bf02e215d4698866d04e6045a042c0a5061e006c1eb82bb0d42057400c837d06fe0da41c082a500e202140d282eb076e0ee41da83d900a2004c089817b0ace4534280858b0352097c5cc8265011e383a132ced5023e3a4a0d4c58b1b2a2e646c4827d050e2e520d2c30f010a006c1bf837d07ae01c405282bb0d420da4152817127062dda0b8d093056a31ba052c30f00361a840ae837d06fe0da415280a50a02021402893831b5a00fc7c3858b0aea05c41ec8cf9212505c61f383b51e42045e08b8b1504fa2c5a08bc281050e2caa05fc3f907ea11142b484e6814b006c1be837f00e202fa051c1a90dba0a948b980a501460c8205fc6a102ba0b0415280bf076a14443789092817f0c3c042801b0d420574160837d06fe0da41c08337054a01442889383007e1bc46d68f8704ca02fc5d68b81166e05c45a340bf8ace02fc22e811704fa05c60d28f26822f159c08b8b3d089605c2042d0a9010a0f9a22ecb4f16861e442a38f628847359c8608de087af006418780f521450c8638d88da82bb006434f80f502b90ad665e811f195909c629d91f084bf097c10c827084bf3aac08f8e6a83af19f42f7415d861e1ef40af81d702ba142c00c801b06fa0dfc1b48381054a428c15a807104be49e463385ab00a200fc7c3866307ae01ac19043d78bc21a32190cc6f04c9097e0bd825f0a764e0c08c42b58c020062138d2d11d7509961ec909284bf0f5c9c1811283af1ef4187815f02ba006c1bf81d7162e006c1c0837f169e0da45a0870505822d3435c87bd066e0c3c453890b121a13ac477825f04ee0f9c1ce83b906422d4410687850e65097e00d837f05822d341c08b4f0d721ef486c838106fe2d3c0de81c11f0e2d2c5a886ef0f0a117441641d782ba0b0400d837f06d20e0419b827d03ae2e345b08b25074e07dc84781bf10be20ec12f807911e64e0c6d641d782ba006c1c0837f0582142c13281d705690996132801b07020dfc0ae836900320cdc5938b19165207dc3c2866b0c9e1804591426580360e041bf82c10a16075c0ae830f06d21ef413e83371f0e241c0de8265164e2c6457f83a703ee423c03f885f1076097a0ebc2710d722dca0d2c1a5164e1e1459441a5834a2d8c5b98b9103ee09c421188a6834b1ae43c28b65114e25c4847415d80360dfc1be815d162a142c59a82c10f7a0c3c0af8b2b050237f20b8c9811e4e1e1459f415f876a0a541f3415d8f7a142c160801b06fa0e04187815d1762309460586bd02be0edc1f38277052a43640df8bd282bf006c1c0837d058230942858c0b06d22f9415186bd0dc60c1c5cf83a90a0a304c45380d712164414426857b037a3e1c614415d8582))) (q (q (ReplayFast.packedGroup 6 0x205405884c912ee052470644f5902a0fd4703844500460fe457492a9047238340a18de1099229bc27385e509e920561af83f51c0e0fdc7048445089a29ac2148e0b0d0a48d43af81a486bf0d7c3d6c7c51c050d7e13b866506bd1d163428e0a8e731ce43a288da86bf38047018e1304de094450a41a59c0a38543d687290e56384470688151c060f941e5835f034a0d744bb883f047a05146ff82af1bc120fe7028e151c060d141ae82050e5238441fa8e071aae00ac237806d0fba1f2470092291077199470941a59c2a38143d687291c221cac70688151c060f2c1f281a514a2324464a8a3509ca115401092f10276046c1798a830f2229dc332905089cb115c22a871b1516236c3c286d3150506967028e15102a380c1e583e5146a0d7c10287ad0e5638343948e1107ea381c22a844507f60fe418d882d1aae00ac2379089023a04ac2b58de109ca0c7c84d81a4905b08f4963916f03490d7e7028e15102a380c1e583e50f5a1cac70689f300960d7c1ad83491aae25dc51a8a51027e2efc1799027034b069454148159c2a38143d687290cfa38423d6c7ad0f8b005c82447ad9c2a381470183e507962a1a3a0c7410ea6236a39ac87f20b222044e1812f0e5e155c21f86308e671b641634707813a148c264914310f221fc81c87f120b2491a359c1c30c9e2162358c6bb21b11ab606092a4839303740e446a1837e09fc0ec40498b460124467919c88030fb423284008d3f11942ca851d23c5194e14790608bb714ec08a458588e21c9c961939e8af307a4997904500aa06cc36e89be8aeb087c78b45718e0a0c8a22ec45d1165150e2f3840c8a5b012c6cb820504ee419c7a0852d27363842296c09320663d5a230c0931c21012e112804b04163c42025c04b041608742f08eec8097082c10e820500960254785404b9dda19a413b808f1c02012c230803b094e13569b9826c88c302540478f0b08763802001c0031d55071681285db1d35000e00181c51d5a082c10682071aee15d475d41ffa6e605d2001c4d51d66118475481c51d5a14b45408eb120de3aec350846d1d7a125c2a1857104723abc3f68deb1d56016c12b800303fe23c447190e327220714756809324ca3ad42bc847d242e3ae22b8d06f038a3ab4819939b0ca507fe0e28ead0a5a1184754906f1d762a04758846d0d423af48b585bb09aa3acc24b800311e234a42f881ef262e47ec75f40038a5a11847548a811d6241bc3508ebd038a3ab41288ebb0c261354759849708da07bc1f788e5105e15b48b586372452240428d85bb0e3a000c0be81b504723abc98b858b06963afc75b848715e239740ff84c522e1150e29684611d5241bc75d8a811d621a8475e81c51d5a1354759849708da07bc3f187e511ca20bc463916b0b763aac4808d2902fa17c40da81b704723abc2c58eb715e20bcc308452d88c23aa46bb81c51d5a023c3f68dea89ab11849c78ea888c3118475d84d51d7a14b43348eb48a5b1a7c26ac4611d76071475691611d62161475a84910a5a3acc7558251253217c49b184d48a5b07147568cb719763aac260c42908c6124401883ed00be09449588617253249dc8cf88310f9220bc2f985c710fa228c47892390972195426085430ae21c1c296458588c219ec75d446188c235dc0e28ead197a32e43568eb508fa1da43378deb1d7a095c30985851d622ac44718685242e22dc75f8fc51d7116162308d770d6211c42c246b188c235dc81285bb0d5a3ad43378ebd038a3ab48b588e320be4ac475546ad8c4e071475684b5012637ac0218abd1d62182c81246a1838a3ab43378eb50086135234fcebd038a3ab465e8cb901b6135234bc60b1579194e75a84d5812637aa230c1c51d5a32f465c8095011e3ad43b48dea838b1a2475a90a91bd613540e291930ca6118475546538d123ad40e28ea923263aec3298eb103e6407c7598429268a19c475e465383e6071475486531d36120c83390f3204a015426282050466047475585bb01ca41d475781811cba0abc0cf802d1db919ae02088448ca735dc8548deb0d12024475a41c5a15237ac3448eb5038a13522d2c041207d071648184871d6e461c7589135023a08c40f4929d265e411402a8e5d0b7606cc07282ad0389162e30a821715a516163d28eb68aeb41bc7544547a0ce4dac87944e988d64ada26ac0911aed1346928808688ff010c490445da64a45e2225d3211c210f7635e8b5922061bda1edc6bd097e23fa1ebc3c123090d46362835105650ec60da92c6866315ec1d88b5925ba22d449942f38da64b22172c10f13610b8e369831105910ade0cb86c7056e173446b884685830dec19842ab80be185c24b8898854f184c24f8898837707ac0dd4167842e05760c085c50c2a11b441a908d20a622041a290c4801b05740b382c11a66003410282a71a12345410c821718f23c5c1eb860b26550a9e0b3815d058234cc00682131a29059e00682a7142e059c103867b1a35059e1538a1702ce19ec68742a782ce0034153821f041a341a153c2ab02ce057400682050d5e1a8c17082d7054e0a946a58d13190a1a1423e821b1e6601dc0a4875907ce0e4a155c16702ba33ec0064167801a08140f7932a801b00340aec68919d500360ae8ceb05c200341718166834b1e14545416784da10ea006c15d07ba05740068d370582) (ReplayFast.packedGroup 6 0x21f48898d831dfd240678f8f1b11e73bbc7818f231cda05c400148ed8e4e18dc47187cf10a6148c76a48499e82381c79c8ef31e0e39c400181711e7920fe12782571f7120564ef87b1102a20fc424886d9e32023c7034849805211bc4ef884910da3c94781825d263a3c8a436ce3b1c4618542e291e0909321240478e1323863842424c08f1c0120fe77789df011e37fa40acd851b0e365c40a8dc31b724c74126825d0876356240ac815049a093c128843b1ac1205698e8d8c8f630814819818983a206246d989091b4d07460c481d0800f149c003476b813a1daa0b1c1cb02c5145e30785168f5b1bc49034745838e0f5a3a1c5330ad51c8e4788fc48cd311e491a44f585ba0b640bc43c98162440211ac0b10a9221220e5c1cb17e61e145f841cb8f1a1e24612416398522fd43c98c26810b0fd470381cb1c2211b404281630b761f1470182351aae00ac0258095080a382c44089c322d619bc70942358f8a380c11a81630b7602141fa8e070396384423683c9047237fc70089a910690f263e28e03046a058c0e58e1107ea381c22283f900ee2f5c0a18e0d1bc21324700820d224a27e2135c59b117d08d63e28e03034a0f9422a80211c0208d41ef83b3076e0ed408d866d25e2384c1288a10846b3804701808505b60b64135866d1c26094450c41638f5a0fd470381cb1c22021411a8dff106a22040b1846d102908d60d2823509ea0df443642358f8a008c0d283c9046a0f7a1e4c30b062606da11ac163034a115401083b3076e297c08d92f082c7072c70881a507ea381c22a8023004217146ff8163046a06d40db87c506fa0c2c70183df07660edc1da811b25e238045088251046f19b47094235839638441fa8e070b8a07bc6ff416387ea381c0e58e110b8a37fc0f781a5004606d40db87c502c502160e58e11034a0fd47038023002e0f2415e82350b8a37fc89981ef01e202140db4235857a072c70887c51c060f241fb8e0907ea381c2148e0b0e8606941f2846d08aa0fac010893b140619bc95a836b1c26262c08c8a5f092e184c8b5800311c603f442941cb87ea381c1fb8e09039610a433d8e0a839719ec1fa8e070396355c7058dc71241072e0d29077046e08fc33c83e4834b380447681cb1bfe069410782111c0a29746ab41a591da20fc70583f51c0e1154222801d089a3254648823508de11ac6ab8e0d26ee19fc39f81a4846b23b441f8e0b046a185c3348e12846b1d1439183f51c0e072c6ff8031080a22043e4818120a60ab43d888ed06be32546489121040609fc18d83391c06381411a8741072523b63a28723039637fc1fa8e071c2211b441a8881138622cc700483f8e8a1c8c1fa8e07039637fc0188463080a22044e18e01107e3844459c615042618d241fc83f1c0622cc8c98d569167072c6ff8e01030220fc70187450e460fd4703803108c6101444187df06be3254648821100da414c08e82ad069e381411a8741073520fe1fa8e0706be1d1439181cb1bfe00c423184050516220440e883f1c0a086c991483f812a355c41f8a5d1c2120fe3a2872307ea381c0e58dff0062118c2028881102b32cc700474587ea381c0e58dff06be325464885bb0b8a384433c867d0cf638547018e0b079638143a0892b047e02546ab4743840a012c8198d568e471f14701835f07ee38241fa8e070852382c0e58dff0cf63844700828305164c7215ec60b0895072e0e582bd035a112e00b805087930fd470383f71c1210a43a242bd86be41dc6ab82bd08960f243d6444b83d2380c02589f48793012c14589cc857b41dc6ab83f51c0e0fdc70484290f8a382c70181ef009641a4337826e83970d7c0e58d57057a380c83b82391c0a0f2c70a81ef1c060a0c14589cf0cda09ba15ec02304624b920e5c3f51c0e008c6478c9308961adc41f8e110f8a380c40a81ef1bc206dc15e86d90dbe1b4c70283cb07921d0c4f089e713b227942de8723098e072c37b483f9922325441f444b87f60fe464a8c910d6a112c41fc83f1c0a19f470183cb0cf2385241fc741047624aa225c44b1bc21f1440ac0231c0607bc0db82bb1c0a0f2c70a89210e891d0e1458e02889713d4033844b0f8a091a27ac02303de06d2225c22f1c0621b4117845708aa1114226838906e20e2c0d58aa90e36000c08f896304fe436c4b5435f88ae11141fd83f9089a3254648835f102a13d46ab883f1bc222cc3a1886d057a1ad422589f3071225dc554885f823e000a3a1c8b3107e378427a8d57102a0d7c1fa8e0708aa11141fd83f9192a32442f2885f0d6a13142648e0d08961d0c2b185ab13e6382c1178920916720fc6f084f51aae0d7c70883f51c0e0fdc7048455088a0fec6ff85c5045629ec49f85ef1c1a1b6c36a85630b56382c2148a6a907f13d46ab8815066e0d7c70883f51c0e0fec053883f028e38344598dff0b8a08ac53d89f30bde0e241c786cf146a2a1c5418727119f0bf452748b3802e4b5a436c023235920fe40a8023004220fc15d80cf098a46b442fc3f51c0e13d46ab802b06be384423685bb080e22044e18e010896410a41fc35f1c220fd470383fb004237fc2e28a7b0bde1b6c36e80ce89eb20541af8e1107ea381c1fd802109ea37fc2e28a7b0bde1b6c36e883f23a6378241fc35f1c220fd470384f51bfe171453d83fb0bde1b7451a86db14de)) (q (ReplayFast.packedGroup 6 0x1d040468d231a32093c64e4b4787ea2d1c545800d0cca181c3a08a7f0c9e35125a4c66516892d1e1fa8b490f1a00343238741168e28225a4c3f5001a191c3a08a0d168f09ec6924b45878a41fa5a1c06f0f8a05741fa8017089a1994307883f011a2cb45a08af50f2e1e3456b905115f52d060ae8b3d0f261e248288af8965b05745438a830f0a1e44545905114ed116e03787c502ba0fd422d86650c1e2c8c59b883e950b0fd400b844d142a418441fca85165a20fc12e8fa2965b38941288e30964f3f547db824f1c8d116e0f7815d0f8a01bc22d8445162b191c03a483d87ea3ca2103cfcd1f5e081c7c2445b87ea005c2268241164e183c49289f31412303c3cb878d13fe28348b7902913de02341a08b2c851b3ca4132c3cb1e3101be3e283e500de116c4928205078e1f1422a83f507d600841fb823b047e0e0c1b5811904ca3df47c58f751d86368c58a805f0cca3e4c1288617092e0a34508896b0cf620f407e8f8d08d2214a132c02100de116c492836b08aa0e0c08c82050f8a0fd41fb82651fa23e8c7678181162a19947eb8b41166e38c25a0c4970c2e00e412e9037142203ec4b5426584ca0fd4783426580de116c492823f040a0c4c1e387c507ea005c22683e705220edc046866504ca373c0478e4884cb4ac41288264924b182c495445b80de0c4c3e283f5124a0f841c39285001a19ec3a0845b1a49249617082eb0e821cde3e283e480df1f141fd83f500460fdc39b8925001a19943238643139a27840da8ae513a2065c7be8d0d0e820f8417385ff00dd249639b87c505be0b5c3bdc74107c91cde3e2815d07f60fdc4f386650e6e27943c2879113d227741dc877b20a21c544cd89d30546260416d82f5062a0c2c2ff894313a2278c6ba890b120209b44e747378f8a19944f3862708ae11141fa86050c120c5c4f1864b13c216cc36085c911ae249439b83e124761e9c03789cf13d2193c7eb4737866e0e0c1b5896313a61c1439b854b0a9a277428489d8967b1e4c3ca8ad49677255c3c9894a967323544868d74966f005c9b24b35945a28bc3c28a2a949f0f0c2fd406f93c60fd400b844d076a0ee41db89cf13d201bc046864f149d2cbe16d906a9657279c3c489e896531bb438588da86a30bdc1a8466388ae11344d8831302be198a593cb551b8a36e410d8da2964b2a845518785154d2c8e4b88a1496432c7c4f34b1d963a2bba58fc9d50f26279258ecaed0f2629fa58dca6b15421e4c5514b1988aa1114286850f0ac524b6520878f149905763e28f27125a057258bc08f1c2905760ae8d9a962b0c4c1484b11802e013a581c45516052c2622a844d0b2216324c7c98f082a260a496c00d125a023c68287691c2924b60ae83491eb5194e36c81b68843005c226865286930d2470a90a91e4e02546cd43498122366a0aec15d1eb60d2479b8849206608e452e83f5002e108402843498cf6005c81d8b09069224b473f4349869201cc78082af066e005c02780510d5a182c52285c51ed92c26819829908950d261fa8f4482bb2c44793919316223c9c22283f500ea240c10282331e6e3d145848f6d1e02057478a433b86920cec19f8a0a869327cc1a48a8686832c4c4f9834114692c4e19d833913d92c466828a17002e113404992831c292c3e2228075070641ca586c09301092c261fa83f71ea210a47a24b078012066a433c94512ce02ac4f64817863a0604433828b0506066c96a88168e0f0484235802f0e0d0d2e4bb8a5106962a1a4afc2dd12bd2c1609592a09607008408a837702352bfe2cd8fc695a7123c988484b90be212c74f4a859fae293e41f8e488a231bac28841f188e23a6c81284c50b764b0c2ab41e5a12607c40f2803d26a1277e6398c71212526fe1f6846311311d1632387af0ebd0c6618c87448f3b1c2c366879d0eb506a635c8703035126c6189829d130124d613d82f7203a42cc49a49918e221d824c5cd87041a36224bccf0b04323d5a4b8ca2d0f2628aa2d8c79f20fd04ee06c83c50b0605d43be813b0b61062e1db818a859b26441664291876a0a42499c6c503220acc8fa89328ff30bec05586c506ba1fe23fec7fd104e48c24b2c07f1c150a4614883e68c93192486543bd90ea24ea160c56120f1043e08783bd0581251e36482b2927f0e2c93e493b85060e841ea429786260a5c1ef493587420f3a499c2792605159e26d856682674b8c099880f10c124a630a91e2924f1ba416a88b509e104d6099885f0269248e05880ad128d2476738885f1b1924263648907832a2d5a480c6e70386044a476c30b06fa0f82424c2332065207e24084088d230e840df82ff1041173e2418a428b97172c34885ce902b023c79147b1811e3c6a210c7b103aa079c303866f0d0a10f44ef8815206611f40398243242e04740a1813d029221242108901103e37ec6f88def238637b240fc46d07da017440f8f271c7a38cc71b8fad11d9207e40f8e531c52470c70d481f80ba11b41f68523103e386470f8e21092e1c9c8fb481f88da00c42e2881f1c4e38b424b91d092030fb470e8e2b1c96396471d8df91ca2094430b818124ba11ac9c444219202241c0018f6d1eca3d7c73d85970841241e00189071ede3c548e18f00920f24244838e6b1cd2470c73e49099e1a3be48e18f60920f11b439385230992155c46088bd1386) (q (ReplayFast.packedGroup 6 0x3d0484d87270da23a7c057897e909720b42878992905b0ec44bb815d002e11343c987970f1a26544c38999242a40a4046896b12c2069603f81a48ef70ec44bb815d08aa0fec1fa83f9002e1134010882d1096264c3cb878d130e2664376921520521c2c006808d12d604544b0875511b6409c36c897312de0ce43bd484b876225dc416806f02ba0fec1fc86eb1096261c3c7899911a700343aa879c90970ec44bb882d0d9a1bac1fd83f507f200842ad850f019625fc4a085ab1a7e1d5446d82f30e2225bc5958972905b057422a84450ad226542b587930a12264a05fc4550da202fa3e2ccaf0ea91e9e28480ca8ef701fc71f465380461b5432946fd83d6406a32ec0170099191622290728763139400b83b112fa057a2e8c6ab0c210ec600b844d20c201bc2e4895f07ca00841d892b506d636b4010845502320fd4722866f107e268c508896b08b703ec00143b187ea116c1d845c9853a112a272c445161e01d414d83e488b70fd41f0c03f1e810ec64f5883f0cde39121b8c99513261e444c342e58b061df215bc3f512390ad61fa891d03c30084064850b019d06c69a68f4081df212c077406f856a01bc33d81b116aa2c3c0f042b58cca06c43e28b37076a496c0af424184820ad456d878515ad0ad63c5879115f5090657a8af90f0e2b520f0c3f51ab501be0f082410cca06c43e2815d07ea01bc18583e124760ee459b883f166901be0d881e1001a0ad4037845708aa0fe417583b907661c6c2e8406f80de07543e281b1002e0f8418a8052856b01bc0ea82b70cca1f140d88b2f0cf62d5415a91a1166d0ad61fa826f107e289450781951f1a024c70b41e1801a06c403781d50f8a0fd4323864303c22b945ad8d0d0ef50906332800d03622d5403781d50f8a0fd401186eb062e182412086470e8207841d8923b16b62cdc7c28f75107e08244f542418dd6003412086fd11b509060d8860908ae111432583170f8a1154120836b13021c6a120c31708ae11543d3936707c1081e36b84e6836301bc22d81b115060c1c371815d040e0ad43e286270c8e19143328a8714f62cb43c886b9135629dc120835d270a4b8453f87150afe07042d98a5114e6172415182e484830fd400b844d168e28520d8c1b1040e0cdc22d806f0c4e05741fb86eb001a191c3228605150e29ec5358a7f038216cc12086c10b9228d446983710712139485684eb14a225dc9458571082a172e4d5811714e5090617c86c5120d081e5aa845b00de0a1c4f941b196aa116c03781d50f8a0fd40d889f303c2081c10d82091ee9078601189b683631f140f081b104810b961d488d701ae21420d8c45b16aa01bc0d88281142906c61ae845b05ca06c453d806f031a189c2e588d3215a29fc94588d5121a23644158647150e1b0432e8731914e2a0a32eca6b082a48c4539830525710d761fd83f70cba4082172c06f03aa008c1728645036d0b960f087c50481078622d806f0f8a0b940f08a3485cb191453d8647150e08f41fa844d032a3e143328a85068a0d741378a5112ee351c172873083c3116c3238a87047a01bc0ea815d258e20b40f0866516590786528845507ea00844d5811b03c20d2c4bb82cf81f63b6a0f0c0170d5a01320edc1e1059e076a5add34f0322064c5224b59882a140c5394b558f8a0fd478c4b518c122c6a22dc3f50f8a116c78c4b4d967a2bec3c78ad6967b1e543c48ada877f0efc87349e38f2a1e5c57a4943967a2bd43cb8ad688b70a2c03742b7804617840db406f8f8a057422d89e300de0adc4a185090c1e2d0e5a689dc92872d0c4a1860f13b12d0e3758023054a1d0496385e10c1e191c1d849438c1e1bac1fa802113a22d344ee850f128603340578b4307963a2a5a6c78f242a27a25a1c3f51d3232bc3a04b2b867202bc74c42b793c6116c90a8b4300de278c22d87c50c4e05741fd83f7001a19943239021169a27945718a0915da2be42d9878f15422b545a8874116561054563850509fa255c55c82b7149207bc6074b5187ea0fdc3788d3d082a2b1a5a7c07902c12d36181878d15d62bcc35d85b324d617225a1c64313c501be4f1845b00de05744ea860f242a2a0c3138a8b0f16190c3038a7714f629ac53f86bb0b66172446988d5215a24345a14b4b86123a225a1c6bb0df20b3c1849289129610542828a72949f105453949e388b601bc313815d13c6249430786650c16181c58d8b1d149e2a0c15a8a7b150e2cb497086c10b661e444d5856f0b9229dc469857f210229cc20a80d709e1293e0ae89e30c1e24945278b4316932be43c48af4949f1f1422d89e30cca293a595c3f507ee3f441e58ff093c7116c037862702ba0fec1fb89d513ce2c8459587950cc227744f186650c12414497089d713c2266c2b7857f0d8216cc4ed85c9082a035c469908109e1116e03787c502ba0fd400b844d08b627544e78b4913ce2cac3ca89dd0cca41445a34b4982ba1f14037845b13aa2d2437583f5004600343238643245e1d044e683b1040e0d344e84b49939e27541fa8017089a2c844f287970f1a27744f490290cca2d1e046883e856b2a0c15a8a8a96871e4c3c6864715f5116e037815d08b62d0c50a8b470c1e2c8a5a3c15d168e28bc376800d0e812d1e3c6860f14552d0e22d806f0f8a05745a18b490c1e2d1a5a4c7c507ea005c22686ed1692) (ReplayFast.packedGroup 6 0x15041c8806f02ba0fd40cc8a870d823d04394862d13e606b4541879114ee157453783770356275433388a686ef29ec0c68023146a06dc6ee8607108e29fc46b833b8b6617320d6c199031e039c22a8445004606b42b186d1063e1e620d6c3f507ee05741d88199150e01bc7a087291fe2181453f8b5914d506660c780e70a820e441d8855f0ac229dc0cc8a6e833b199c6ba4199876229ec363818d00de05740cc8a830f162a2c333870b1aea1d6c36c8a34833329ec363818d0046183c30281b714fe0bcc2d980a70b9a22ac267418f81ce0e441d8806f02ba063c0cc855f0daa1d6c53b870b15161e2c3048a8283330ec4543806f02ba0fec1fa83f907ee3d0439487251fe234ec2f28b510c16182430089d5150629fc3c28791060e070420a8a8b14ee29cc84d81170a0a25f4528418f831a0e441d88337031e0e3c1c481ad150e28d44ea86c505f20acc858890d12de1cc20c7c39101ce05240a083b100de05741fa89f3031e2a1c0cc81af13aa0f8413b818d07ea3d044b786010e4a2a0c98a8a7e83332a1c0ae8023072606cc3068a830f0a0efc545418f82920fd41c686fd07c1039e1c883b100de008c073818f150e1d7c1c6838f03321a840d941998762063c543806f0ebe0e3c42589f2831f0fd40ae806f033a0cec5b483b1031e1b3c53d860f13aa06540c9898e831f0fd40ae806f033a0cec1328b69076224e41f583f715061e147a08a8b0e4e25c4303860b14fe29ac53d84150826105c31686290c5629cc4f9811707120ddc58189ab146a29447718199031e03fc080911092e30ec40ae8a830f2229dc3c28a8b00de0fd438e8f41163e26dc53d8b510c0225c453f49b78c5a06544c7c9f3071228d24b8c3b100de0fd41fc83f70be210543088a730d5628fa0cec15d00de09941fa8b690e3a0ec41fd802307f20fdc4b88a830dc61e1435c8791151629dc0f7819d163e2d442f28601060e426c53f8a510382105453981170a0a25f64d58d7b129525c60ae806f07ea2da44b7c0230c12183c0ce40e781ce23ae0ae806f07ea486219dcf910e4e3e3a132c3f507ee3ff43938ffa8277005c84140e7872201bc01180e702761d7c1c6838f04ca0cec350c60b03710cee037875f071e0ec40ae83f5002e113419d81b114121e5c3c689ff141a40a490a899d011a06944f5433b80de1d7c1c7907684cb04ec1c8806f0ebe0e3c011838d066e039c0ae83f50366427413280230366212a132ca0913da2734181878d0d7e2d6c50682b3242a211c4f588270d4104ee0738391076201bc0ae845507ea00844f18af515ae3d043c68afb12de09ec19d8265045e08c4475815102aa45bc4ac811b20a219dc09d426593ce08140c683f500460994146838906ee08e40ce8a4b14ca4e8c2dd8ddd073e10d442088e909d641641458fd51b72155489891808677063457a81ab035a181c5258ae7163a1afc2d98b390b9909ee0ae8af50f1a2bec03783f51e82282c19d897b12e209ec0f48fa307c2085c0fb8fcd14ca04f41df497b8786197c412c2930bf50cee505818d02ba2bd43c68afb06060ec41fd802307f2279c0da81b3050a1b7484d860114ca2c741cf833b038207644128873079925be03783f5088a25bc416c82d141525be0ae8af50f1a2bec4f18ad7002e11344a0829912de0f0c32f81c720a2021c139496f82ba25044b8829907ea0a0c78c494182ba2bd43c68afb13c62b5c1d8806f11d6256448385d112e206944e383c501b2160c0bc45d187ea0d742e89384920f005c226808720c2197c82848eb81ca19723bdc3890d5a19741c483f50c5f0a6414640e7872218bc3bd80e711d60e2496348eb81ce183c47540af815e105474e48eb949601bc3678ae713ce23060ca87fd87ea3bca367c3fb07ea1b3a073c60901cd1e868418ad681cf008c07387998c1e06da073c18d071206ac179929b13ce029c4ac82ff0c0a2bbc3fe80e68ef7008c3bd86090c1e06d2367c6cf0bdd1dee3178a0b00de212a317c39100de0fd401183f90ebe1b343ac8711071a0e3c3bd8799037218bc3d08a45159e280c307850f036227844aa81430322139c74280af15651e861c6838f00461b343cc81b9088a0fd43d0882d13d91e861c6838f00461b343cc81b9066e0fd417b86c90f42212c4f7860f139a2d6c7c78f75056611c430a88410c6e13ac474853720b246ea425c44507ea20b603a81b08f430fd47a0479987f60fd42f7860d203518be366806f0eb21c2c1c8875f071a29341c78a0d00461bcc0ae83fb07ea1e6449b8f410c1e22ec91789e9269a17bc0c8813d15d63b0c7c7862f23751dee366806f0eb2008c3af838f0e16057422283f50f1e28347a0860f245e01d49a64391876201bc0ae89770ef620b44c983910f2a1e3c4ca89990d9a1c2c3ac4391905a264c3bd806f02ba0fd41fb89870a0625ec1c889951e821814393898f1ff50e461c8896f105a264c4c3850f0042142406582f305c61114954806f07ea008c1c5896707c207ac9174391930e20b44c9877b076225dc0378457088a0fd41fc844d00420ab417b884b1282032448389950ebe1b3419b84e70eb21e844bf8aa90e22266436580af0eee0e444b98ea11d3e398c420820508e2148c275855526de230430a88ea920f0ab441689930ef60ec44bb806f02ba0fec1fa83f90e3a1e245b48999072a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1114010811906f201dc076416f87ea0474222818e823f02bc08e8455088a0fd42b2811f1ce2047422a83f5004204ec8148115204e05bc13d8a310162295213dc33d059d05be4d280b11365047e1fd83f9023e04ec37684cc82772afc0588a4c823f0fec1fa83f919621f1201fc0af023a0ec40ae83fb07ea0fe40108a83027600fc2ad8ab9023e2924067834f016232c4657827a823f057405783b1150604ec2ad8ab9023a01bc22a83fb07ea0fe401082a503d60464531833d02de047c4ab80ad196209ee3aa8e98823f1b64152811d088a0fec1fa83f9061e45ec164875525523304658811f18fd07ae36c871106ea1d6a0b7c11d07ea298c19e8f29088a0fd40b7403f82ba02bc1d88a8302760474037844507ea0fe43af803f0dae139c0f0816f87160aec03b816e807f01bc3af80af023a115c22283f5089a3d0413d8711155207ac1c58077141203bc01f85eb036107ae08e8021019e07aa13dcab900de1d7c057811d07ea008c010875913fa1b645718a49019e02c40f58379037228240cb8e8483d70fd408e8455088a008408c818fa0e603ba09dc11d08aa11141fa80210b962b54376870b001a236c36b86d90aca033c55c8a490a92039e0588e9e815f0ec4037815d07f60fd41fc839101ce063c057813b04f60cec2af85cb0dda1c2c006875511b6194c0f5828c867706341fa802312863d042ae833b164206dc17f8601163a07041a887931576292c35e90d70796246a1a8ca4915722bd4361872916ad0cee3058607163a0cec46c88d50fa224341c48a4906a22bd21c4c7931aea292a19dc33b0f262aec57385b30d7a173219dcae315ea1b0419d427b889601bc1fa815d02760e44073818f04923d0405781af035609ec3c98ae30c5a282209dc0af0046183c30481b7072202bc09d8017253644ca09dc4cf01ce02bc00b8b19226502be0738391015e04ec963814705c504ee057818f01ce0e44037815d088a0fd409d879304921dec416424982ba157c1c68388827702bc0c780e7072201bc0ae82490276157c1c4c6d91d82172a124c3f502920e240b7c1b1141104ee0ae806f0762063c05783910d5a19741fa8f4115ea0754124862d0b6102be0c780e707220ec4037815d07ea02bc09d816f1e820e4c57a8a490c5a1ca450484131f0a06543178b2088270fd40a485b908262c7a1c9c13b015e16ec0b7839101ce05740c789430aba1b841d8806f07f60fe43c9878d14962bec84d8a65067217440a483930b7225022e8c3f51f0a06540cb89e70c5e282a0b7c15d031e04ec1c880e70abe172c37680af07f60fd41fc800d0eaa05bc3cb8a490ffa06540cb84170b6318bc504416f801a05742e586ed0e16236c35b921514822b54510816f13ba065413f90b682df4854510800d0dda1c2c46d86b700de181c56881c30ba219bc90a8a2107ea005c2d890fd02de1a2441f45d18c0e2b4417b86f91216243485690b110b2407432689ff05321a322e5c5cb15b61e3456a45cb8f2e1e3c57c441793ba1e5c4f2413b831e039c1c8806f02ba04ec2af8417099e1e7430785bf93ba1e3c4f444cf8dd6039c1fd83f9099b00343aa441782761b341c880e70abe02bc2dd818f00de05741fa84170d5e342c3ad838f16b5105e36686eb07f60fd41fc875511b61e74388892d032a3e1419c8a5b07c31e3c533413b815e063c0ae813b14960bdc364860f13ce06543028aef038216cc2e688d90fa220ac15983cb03b104ee057818f02ba1e541f0813b1182290209dc1d50275104e0ca8ef287c302bc360818f02ba1e540738541072201bc1fa8f410e3e183c4e889dd0542157428189d913b61ba425f84cd114a22bc47e87d10b7e0d421edc50f162102be0c780e707220ec4037815d07ea00841fb819d033209243678ae7148a27843ca8acf0c0e15742818adf0a1e2acc54c8ac512aa033405742499642182c573879315c506761fd83f50abe067496d81ad959e1e5c571419d87f60fe437586cf159e1e3c4698aea83330754225418f876201bc0ae83fb07ea063c0cc85ef0d561b3c36a86dd15062a1c51a87850c160bf46ba8a8b13aa244c9c28827182a28520ccc18f01ce15041c883b100de05741fd83f914f600340cc8a870abe158453b8a6f0d8e06744ea86070c1e29fc541878b15161bb490a8755142a0f6c0e18a351aea242c33390ad032e21644f9864d053243f434692a7049506761d88a7b03322a1c03783f51e8200340c780e707220fec1fc819d071e06b43aa8b5b1a1906761d8839101ce0664543856114de1b1c2af8a77031e15041ed8a35032a09240ce8a8284930fd40c783b103322a1c1c880e70abe29dc1ed8a35032a3e1403786cd0eb61c44528834107ea09248d3939c87b70ec4037815d0db24b1c3ad8a830e160dde3c58a8a833301bc1fa8f41031e039c1c883b102ba0fdc36087290e3e18b44f9837715061b8c3c28791151629dc2ae8a6f07c227542e88307142a06fc0cc8f851a7216fc0ca8a350d5a252c37c890b121a044c1ed85ca87c3063c073839100de0a6441e814904890dde1d8806f07ea3d040ae8729031e0e441bb860f13a90dde0cc83f51f0a4b1c0ca8a3483330fd47a089b71de5063e1c8818f03320cdc1d88a7b00de0fd47a081ad146a1b241bb896f150506b61c68389150e18b44f941998762063c53d818d01ce) (ReplayFast.packedGroup 6 0x3bc54b41b1814e04740ae83fb07f200848ad80cb0a1213fc5a689510a2e2b0484d86050602277437480d314b62b440e080e905460e7c3fb416f814e0d5c08e80211492032417b9301108213ac2b889c501cf0f142db40af878a1ee2037c06f027605bc08e815d1286047c19e8793078e00fc1fb80e7015e16ac99b8b1b085239d2073c0e709fa29242858ac712ae034c3fc416f823a05744a1811f067a1154222856b0c8a05ea09dc0170c1e0142077c03f155e02b630483ff159d01be08e8457088a113403782a5015a1bac1a886d305e60a3446d8aa902f502b608e815d0f260f1c01f8943023e0cf442f80af01ce2ae426480ad167603bc36e8ae3024b0ffc58d40ef861e047c08e83c7088a0fec1fc909b22f60b241cb92a9035608bc590828b1b79039e1fa83f9017f1b7c27340af823a05744a183c7088a0fd41fb85ab163641cc87c406f823a05743ca80bf00de02bc2878a4101622aba05fc793078e250c52480ab01622cec2858ab8815f248c51d80ab129d01be28480be807f05741fa806f076202bc08e803f01ce03bc0b7812506a2063c7a081b115f61c9c74f8509027506c60ae812503620fd4057816f01de1e2452581e105ba25620f0c03f02ba039c09283b10a1e063a0d8c0af023a00fc092816f06a203bc1d8806f02ba0fd45438a351e821c9c74f80ab0162252c2868a6e831f2d345458a870f0e29da092c18f007e1bac1fd83f9099a00fc366816f015e04740378455088a0fd4010875b0e220464839812510be37140908d7c824b3a6473181251add063e01f86cd02de02bc08e806f08ae11141fa844d0ebe1d64554818e82df03bc01f80af023a008417140ef807e02bc08e83b100de057422a844507ea00840b781eb023209943af838b00ee03bc0f082bb036209ec4f9878f13fd09ee010850f0f4d09960b7803f0da60a9437580af023a115422283fb07f200843aa82f3063e032c287856482df00fc07380af023a057422a844502de09ec59e834304c909ee0ae80e702de00fc307801715f61e3c3d0426580de0fd40ae80e702de3d0422b8455007e1bac15286d311b61c6c0578357167a3fcc194827a82df00fc37582a50da6236c07380af023a0ec4037815d08ae115422283f5089a2a2c543878714ee09ec2848f41155215ac3948ff281cf00fc057811d076201bc0ae8455088a0fec1fa83f900420fdc15b816f150e039c369909b0232294413d8a770ad2152c1328ee301f618144d58a6b14fe045c52740e7807e02bc08e802101ce0b8e41c80ce81cf0ec415b816f146a2a1c01f80af023a01bc0ae83fb07ea0fe41a88b69072a426c3688a6f0a9a039a15bc03f0d9a0cea0b7c03f015e04740378455088a0fd4171850d0ad60cb4057811d056e008401f82e30a1a033c22284550ad60fd45258abb01623a7c2a48ad7067a05ba171c2e3015e047401f835111d50cb61968f4086a311542228569068714242b5432d82ba1c9c1fa8f3c85c702bc08e82b7004203241fa895914960b760558e70856f00fc057811d08aa0fec1fc801700421b4c84d811904f6183c3028053015e047422a84450ad200fc037815d07ea0fdc2868507056e2b2455d8aa315ae2bbc20a85491ff50ade3ca826515822a5c20a8ad0851b0b8c95482f284f700fc057811d088a0084287850901960b8c17992a9056d03f62e588f4807f02bc08e83b102ba00fc13d8a83150e1e143c88a8b14ee0cf41df80af023a0ec413d815d007e2a1c541879114ee1e14545833d00de0fd47a087270e3e1ca449c8455088a0fdc52882dd13562cb408b866f0cb619c432f8a7314fe2854196856b051a0fd41f583f71db63fc47968faf01fa105420c846712510cb61fa8017089a4184593428d815e04741d8803f072a09ec543815d15061e14545806f07ea3d04394871f0e4e1e4453b833d05ba26ac1e28583065a1a74596865b14fe0fdc08b8a73051a2c6c20a8264851b047422284df056e05d4954828c85bb294407d832310c2203c09a42b58a16252a13dc0af023a1114839827a851b0b74164427b815e04740ae803f1286047c19e82b5015e04740ae803f1286047c19e83b100de0adc15f827b072e0aec2dc844a84f702bc08e815d007e250c08f833d07ea09ec8288671051909ee1fa83430f26298c13d89c486870fd4532827b138d0afe1fd83f9204e0afc84d433d88aa008408c82e50229047e5a487930f1a2bea01fc0af023a01bc22a83f5004200fc08f81eb02320cf448e811d0c890cf603781eb015e0ec40ae8021023a115408c844507ea0cf41a1838b057627cc03b81b086870474222907307ea20f46b28d8c867b0a9436c8b29023a0fd43c68a67067a3ca40f0c2a50db22ca422283f507160aec03b81b11419047e057811d0042047c06784df03c10cee376870b059f003446d41e1815e047401080cf0dae0ec4037815d0eb2078438585cb06ee29da08fc0af076201bc1fa83f9023e28d417e86bf059e1d7c19b8d75121a42c41e4820714dd0b3e0ae83b1015e00341fa82cf15161e2c53b855b14de02c473842cf8e161bb408e8455088a0fec1fa83f900421d5446d86d714de159405890291d3204541a1902714a1047e0ae83fb07ea0fe43c6811f0dae139c2ad85cb0dda1c2c0068a12823f047c057811d088a0fd40c7806f07ea1d7c057811d08aa)) (q (ReplayFast.packedGroup 6 0x4c0442084eb109a0c8c0f5c0d3138a2b1c2c08174819705743c28a630146257c524834507561b1415087030dca0fe41fb8a0903d628ac1da835d02be2bb416d82f506260c54065826d13ca255c420864d038225b43b8884d0ade034c27d8ac683d705743c28a0914c6028c0fb81eb0c0e198c576864f1e2507ae5048a49004627940d982791319032e17a8313056606444f240a39492008c14d8295053a28240d98a2b13ca06445144077823e00d40ae80190f0a2a0c3b2800d0046014c531807706fe390c1f2827b05360a7436e8a0909ca24ac0da8b0a80ef0c2c0af805302ba1e145318a2b088a264c051837d141201dc0fb88428147264c1f2829b0c8a0d1c504405386160ecc1b483e2803309fc55d8035150e07ac185815d023e1d940068241007e0fec1fa801d002e008459283ff15ce1b7413d8e4300a600641aa83e305e2075c1b480a280a7005c01080cb259a014a13fc76502ba047c132824084f7115c22a82eb07660c820f5c11f02ba1d9412081eb1576099600b82538a16013a0f5ca4b04a62bbc13281eb13cd09960ae811f0eca00fc3058ae707fe2c92129c11f15ea292c35f860706ba279c51681bf050243620f5c11f15ea1afc453890d2162244c41381c105fa00d4543923121b2064413b8a0b03d6440419b83e483d700d454380b1256a265208fc609023e2b9c01f801715460ffc0d88aba823f18240ae8787023e0f6c56741d9802e063a08fc15d0f0e005c08f83db155e06c6286818f8c1e014a08fc15d0f0e003408f83170eca00fc26283ff152e18143078a9b13ae06c451b818f0a062a4a0c7c19505f207040ae8787007e0ffc54b86c10e0612fc0c787d110560acc0ec833704ee3baa0d8c6eb08ae1154010850f0da6236c38d83b306d2390c06582f2831f16cc37288e10d321acc15082a3143228dc529829506d248ea08fc765006a00fc0ae818f0a1229bc062c60914f601be1ff8a6a806b00fc0ae83c7006a1d943c4818f023e14243048aa315760ffc573403580de2bec0ae803512860f1c57a8303057a2b9c58d8af5007e05741ff8abb1d12242c48b90ad2102031482889c7233629940d884fd159106c637180d710ae03be0ae83fb07ee06f42ff8b1d0386105459184f10ade4b82062c64d0cbe196c5918b1d03862162057c1c1037e2c741ae8b22806b18240378afb0c0a2bbc573803f07f60fe430789e715460ffc55d86d1213629940e086e7073e0a8c2868959060213fc56480d30fee00d2037c15d07f60fdc3ca806f018a02bc0d88987169a19849c2860915a21a7438a8acf0c1e296c4ee833f05fe070454b80ef1212290418880c7058e25bc16441b1815e01bc062803f0a1218241ae81fb0a060f0c32f938520a21dfc38087150ade143c30781b102c20e8c12989d9156a253c55581eb14a9094e1ff89e115be25545628a5f03d70bfc0e080d3082a0a8c49341b193ae2a3c54c894d1526294c54d82ff03821b0c06986e9097e0a8c1cf9046815f01bc062803f036207ac284860f015e078630481fa815f00fc28182e520a202bc380850f0c1219340f089d7151e2a645498a530cb61b0c25f82a309562a6a0f0c65b04a60ffc51289e115be255456281e114bd094e50d89d9156a253c5558a5503c309fc37380d303c107ee5538aeb07fe2afa0f5c15d0f2a0fdc5a68a21022e2b0430789dd05fe06fc13f86050c122b445678a97082a421c94441b180de03140ae8795036228844dc860f13ba09fc0ae8b4d07f60fe43028ad1152e1b9c077850d0da2254484d80d114b607861518690836301bc06280170266014400b844d011a0f1c01f860d0a1205840d28a2507fe286a0b0c9bd07fe26ca099c017089a02341e38a19034a26ba062c15d0f26005c2268993023e03144e2813314c61c549c2808d078e06945914133818a057408f83c70f260cfc0998b3b02c20bfc17b8b211492030496682c315c624ac504897b0c5a07ec591416182ba078415189c503620584504828f002e1134043826e82c3057408f894325c215fc56380d7078e0fdc1fd8661163a05841d1897b1642070414283e8836327141e38017089a06c20f0c9c5023e0f1c00b844d0cbe06c6591808d034904ce15183c702ba1e4c4a1811f02c203144e283a306020344099884f02df05bc32d865f163a070c591416f837a05741fd83f70bfe2c740e181c116462c841e1882482c305741fd83f70dce1ba458e8ac70cb617fc2bf82e70efd04ce0ae8793018a27140688301067e0e8c08f881310e60f3413b81330cbe4b84137856f169d04ce1e38283164503160ae811f12860f1c3c983f7078a2d041728583022e483c32f8a63158e2c746328b23186e0a8c19f81c3018a255c18080d3109e217497180f901d3241c0b940c582ba250c08f8583078a0364483817880df05743ca8793078e008408e835700de029c0d88943023e0cf406280c912ae032c15f830114c60a8c1cf80e9138a0f145a084fd0b06483c32f8ac7163a319459180d303864102074c0d10ae221743fd80e8818b04740ae87950362250c08f833d078e029c1ab879301ce271409983a3018a1404524816f158e0a8417b930114c61ba406b884121621c543be884d102221c49c2856f02c20f341298b228267029c1ab811d0042033c55c82bf0a9a298c1cf80fb026506c60d8850d0a1e) (ReplayFast.packedGroup 6 0x29fc2d98a6b0c1e2a0c01a866d0f060adc1618a73082a234448590ad210217d42fc8255037a0b4c50a84f1143e09cc1e08a8b0af626aa161c6f1006a183c303800d07f2005c226804f03ce0b6c0e440dd83de00d433c86850c1e0fdc303800d056e0fe400b82c7058629fc53582c9009e079c16c841514e61bc406e84fb05b703dc28287750f7d0b6670c80931f290b1e1fa8017089a010c04393731a1a494a161c2c303de00d433686790d0a1e0c30782b7058e2a84164828305ab09bc51542c987ea0fdc7c08f7f08523df2163c60f05560c0c37b891710ea244c46b8d6d0c16181c00b893b04de283c5138a25143216cc2e683ff143618cc02742c3806a19b433c86850f06182c3078607056e2bbc57a8ae70b660c0c35d86f71226245c46b88750b9a010c49d826f14590afe26a9060856f112c14e8687006b00d400f8a86856b245c19f8875079d0aae1fd83f50d6e1b0435c85ef15c50a8e00f87831542294c51b8345119d0a864d3834513490a5606990a48523364c3978d8a837f06fc3584125805a0492073c12f01cd0a363d48906850b0824962427f8d960f2213dc4710b1509e61f782aa84c711c49cf42418dbe0c7a060c027018108563c3821483ef1af445341eb88ee485a00fc71d003d0776238854483b3083c56e41d388d6447a0c8c02725cd063e24d928c82df14741d7415f80be49da09ac02f080504961139030823f11ac91e40ef88e64c6a074c0272155039e238924481af11b48e840c588e64172060c22d25f9028e23689ba80a711b47de401f82ba008c00b801f00a6030412086ed077226c400680d7062a057c051865b03a603da051c01f02ba014c06082410dda035c18a8981001a0314272815f01ce466c051879114b627fc51081f70d12078a051c15d00a6030400f824101ae0c544c084e502be0ee493680e7141228ac53180a303ee0dfc421837081af007c0ae80530182035c12040e7803e057402980c104820ee422a844500420a6c95a88ed13020f941b8856909ca0c541b580c9023205ea06bc01713620132062c017089a0c5413140c180a6007c00c803f001a112c189829d1362181c14883e715f22bcc51783b7076609ec37186b90386272c533860b03f61b7c52682fd1af6142c4ae408d96b627844e881971399014e029860f0332275a029c01f002e023402989b100a1014e304800d0dd6007c00c803f08ae11540fd8a4d0da2014c190408d803e0c5c0af8609003200fc06084c507fe07ec51283b9130226c41f1829b13c20cdc0468a028183007c18b815f0c12006401f81d90a1a07ec50d83b9130226c41f1829b13b20cdc4fc808d85f224ca00fc019006a00fc1fd83f91516023451a801f0c1218140658a7b14fe252c17d80c107fe29bc368909b0c1e29444ea834503822422060c03514d502be2848a6f018a00fa00fc035011a28d436282a100322a2c0ae83f907ee2a0c3c882fd14ee02bc3be8a51068a007c539811709f614144d584fd05d2252c537877f241e1ddc32f8b1d10822404591401f82ba00d400c8a8b011a28d43628a8305fa1e4453b80af0efa29441a287051622030459680e70cbe03e459183a7003e25d2060cb11006a2a0c0ae808d146a1b1417e879114ee2c6c01f89ab0a1629bc1ff8a7b0c022c7420a84ef22061be205fc15b000502be01a815d15061e4453b808d146a1b1400c8a8b0ade15fc2c18a73135602bc4a58b1b006a2a0c15082fd017e294406088b5122a35d2060c0351506035c3718019151613c420a8a7f1af6196c07740bf81ae00d454186e302ba006454583fb07f21c5484d919b270a193432d8b23163a0eb40e1885105aa237c45a885909da29ec36d8a6e815f00d400c8a8b02ba2a0c3c88a770afe29cc2c189ab01ae15bc0468a3505fa142c8828a6e811b006401a8a8b02ba0fec1fc811f15061ae43c88a77015e02fc84d80c10b060232060c03500322a2c08f8a830d7205743c88a77015e0cf406080e9135503061fc83fb003200d454580bf2136047c54186b902ba1e4453b80af02ae023205fc035023e057401f86df0dba29bc0928a7a815f057458d8035017e02bc53740bf87ea0fe4063855d017d02be01a8a8302ba0a9400c8a8b0dda00fc1fd83f907fe29ec30086dd0c162c7446d909b1642294418388a71226209c057894b01820c3c164818d246102be0ae860b164202bc01a8a83060e1b8c1fa8d7b03ba26ac0c68b2d0cca1aaa08fc0350227005c0c780cb8c1229ec01f850d00df01bc537408d8042115408d803513562944382815d0f2229dc4bb834b064603ec42e8861101e04d42a68a6f056a0ea41518019006a2a2c0ae816f06b101de07d807f1aaa217c6ef4019806a05743b2811f048200643c28a8300ee05743c28a490226032c04641138d8a09dc14d8295053a282451589e506b606fc17c81910f9a0aca065c3b31492008c01083e507ce0dac1b68313062a28244c989e50366255c0648191015639a2046c15d0f0a292438186e508aa005c226802114c60eac05183e501960e0c4c981190226279418986070cc6057c1f38aed14560edc32789c5011a03ec7658ed9049e37ea089c95f068a0be413c8a2b037e044c1f383b708b62712089c2a105b20c544ab80ab2602210408981eb109909e617c834505420ed41ae815f15da0c540e089570156))) (q (q (ReplayFast.packedGroup 6 0x115422686f114da33e42b9898280af2c4403b8011004203ec19b80570dae1d2436686d902ba03f406780ad019625dc5378a350a9202c473b40cb8042033c3cb92151572264c5248a2b0a9202c41418e90815b01dc07e801114ee261c5578ad514820c0c13f90b1242a21c4510828321b9015e07d80cb00ae057401f82970a1a2abc0568a9680af01dc53b833700220fec1fc8783001a1cf459486eb15b62b541d28056819703ec00883fb07f20784065800d0e7a1a1400d40cb80ee00440ae828700ee032a0f0c011088a1134139815d007e1e3c14b850d097a33ac59481e0852f01dc0088287867603f213ac6eb0dda03f2139c0fb002211141fd83f9089a003439e84bd003503ee07d8021002211548f9425594e615cc545417b85160a24098893f13f615cc506413184aa27a208cc0f51cd903ee03b84450046005c2268021097a09d44bb89870262006c25b8ceb1e3a0a0c0de896b09a2021203bc2a301f60edc1d98017089a4dcc17082eb0b9211141559073052e00441fd83f507f200841c083850eaa01dc36b84e701ea032207dc5c9088a0aac839801108aa0fec1fc802104e60dbc1c2811905420f9c16f82d7056a0ac43aa817b12cd01de0108455023225fc4d980cf14aa27e403b80fb00d6286c6bc8a33050e2762139c5c904e50ad601090c285630e141c082df06261d0480d8188855700441c382a38e6e0a863da80108187030c36b83f507f21584273408d83aa008c0d983fb07ea023436a829d8c8617ba14bc29708960a7418987830c160a8417583e685430a5c225878300220a8c1c082a084fb288413e89fe85470a743c183e485430a74006803f0022008c58783850e8206e40c48a0307fe27d212ac2550aee266a14bc0110f6a0572139c3df152a0c4c32e4011802e004402842558ade15cc06e89da842b2b5485b8a2083a328ac0d289c4837b023c6c841ab81263c920d4ca21034a26e206ec3f907ee038c27d403595f215cc56a401f86120c04541401989a24182008c0350032007c3d587bd0cda19e400883b3062609543058607056e037482a81d106d60ecc1ef40dd8032007c33c82b701b9006601a80110c16183c30382b715de2bd457380190f0619b43d58afb11a2242c85686b3145a071c6a34011837a00d418982550c16183c303800d00321e0c3de87ab04e600445778af515ce299456b88d1121642b44b686b31b6e00dc5168573138e2ee45644011803200d43de8679037a0c4c12a82b7002e113400883df076e0ed49b98de5048606ac1508215068a28dc50781a9148108565298a5b142206a625b89648023183c3058035062609540de87bd0f5609cc33c8783056e11542228021066e2c3c1be83830ad204641558215002206a45318a31052e25ca008c023002e00845718a45052e004210ac02108aa046401180170546085409842ab95aa29044c38297919e0856053817a8353183c25b81a91326152c7a941a987561c0c468890b121a25b4477876d042a06a42b7896101ba05ca139c78315f62be45538a6715d62b6c35c84b711a224344778273052e0cdc1c182b10a962662139c017089a0edc1da9373139625945174019806a0c4c15b801884ab0adc12a41bd806a0c4c15b81bd04ab1a1400cc01f0032260457d41bd806a0adc49280dd1466182c30381bd0d1a1ef43d581d1888a01d41fa80171c8a357c81d81d113ea280c5028a0d13d627fc2e2864f096e3e620dec0350c0e19b433140dd802e113483093730bf619b43378043007d00d601a866d056e005c22680dd20c24dcc2fd40dd856a03740de81ef006a19b43c1860f056e0fe41fb828304aa0bdc181830114922bd451589570c66071c50f827305a62c2455c8af905d2271427d8331158d095615a80dd037a0a0c01a866d0c1e0adc16a82b501ba06f414180350cda1e0c30582b704aa2b9c51686bb038e287c13983bb05a61bdc57d839d14ca271c48582c30e1225b4564857b0ed9095615b81ef01ba06f415a8283058e00d433686790f06182c307860705561bdc489888d059209541698a27144a287420a83f7085a17147a642d3838e4df2164c0350f0607bc307867905561bdc48a88cd121625b415b80dd037a0ad414182c70cda0b241698a1f0f52268c51083a3096e167c4c2856f067e177450842d384de28ba164c2b501ba06f414180350cda0adc6e4826f134615ec1618a1c858f00d4336826f14310ad606e81bd03de00d433686790f06182c30782b7056a2a8c55082ab06061bdc48b887506060b4c49d839d20aa286215ac2b707ee3c6c06e81bd03de00d433686790f06183c30382b7056a2bbc57682ab06061bdc48b8875058e09bc51342c795da0c0c01a878312750ad61fa82b7006a1a141638415006a1e0c305860f056a0e84164807f04aa2714169c30307aa21cc48786f70d721aec57342c987421e0c5638ac90d720c0c37b92d3122d0ad601a866d0f06183c15b82c3158e2b2450e86b90606071c13983bb0dee0e7415a8a56837b00d433c860b0c0e0adc53d8a7f14d606f41648415058629ca164c3f507ee3f442e28fdc858f38c42148e3484ab00d41fc83f7058d06f653583f70c0e29fc01a86790d0a183c00682b707f2005c22681bd0086021c9b98255082a29cc163c0e309f616a4673425587ea005c1fb8d3d24a506f63058a7b0c0e) (ReplayFast.packedGroup 6 0x1360348057009901a60088445162a008202bc011088a008403a9073071e1d1402b8069006a2922034c71102f61abc35283030312242c48b896d10ea24ec1ea83d1051601a202bc011088a008403a9073071e1d14388817b0e020fe400b844d14c628c4533830324c2242c098896d0c0e1db42b785730392295a026c011088a008403a9073071e01dc00b844d0ec21924366804d149200d4531810f0d1e021c0e8403585ee2be419c921110de25b46db80370ade00d407d89c4809b004435b86a30d361114010907301860c0c37b890b122e25b443a893b009a05ec1ea83d1051601ac02b8a5480d71a8c34d8069867227445268a0f006e0c644d2405788aa11141fa844d1422274c52f8a67063212f452989a70b1a12dc1ff8577200101361818011088a008483980c30dee245c43a893b00ea043c347813b1346181c811828b139d00860cc800d00ae01dc0088021165201344ea85bf010101360068011165201dc30780fd0101008602b807700221b5436686d900422a0c53d89d5146a0a644f9819712360cdc343867d0ebd008600886d90d9a1adc0348057004229244e8879706061bdc1498917077a283a010c01700d601ec02682f700d2004436c86cd0daa015c13b8299052600840ae8797035a28240e18a2b203a0e84863402180221b6436b8021019a1d240aa407b80221b5c01086d900d6033403486cd0daa1adc02b82770046005c226808d05320a4c0dc906100f61e5c0ae868b0d02108c22e886680f7008406682f70386255c55c89930156428411a406b80d2004436c86cd0daa1b5c35b805704ee008c010807b019e023414c81b901fe05743cb81ad14122ae44c9819700d602c46b440ff8d0e015a046c2f713b2258c20b834f01620b3203dc2f700d20044366805704ee01ec087837b011a279420b899b24c24394811408d80221b6436686d50dae1a7435b807708aa008c1fc844d07ee0a641498607037245bc197858d01fa0ba427d815d027605b434081c31ae101ee00886cd0daa01a402b807b13a6297c531829905261e5c4f78a11069a24d203dc2f700221b3436b805704ee0e7c19c83cd10e6243c03d89e513b2105c8e5407b86720bdc35b839f00d2015c13b83cd10e61f4c88080a700221b3436a869b001a11541fd83f900420a6403d811b02a61cf40ae8797035a4074504407b80221b3434d805700ee0fec1fc80d902aa1cf44b4815d078a03f2034c07714ee015c00880691482021435b86d50d9a2b3c03d89dd032a023203dc299052627fc51083a100f5023656a8277219a085414789fe810b01dc53b82f7001a09dc00883fb07f22ca456d83a5010a1ad43888a5b06720f3443987d30d0e057407e860f0c1227745678195128d01a602b867d001a004436c8b2900d201dc02b80230d0e05743af80fd071a0e2c304860f130e27fc56789dd053e06d403581930782277a042c27501031a1c0ae406980ee29dc02b8011002e113404389b9074601a438881a90d1e0a4c04086d906ea1d744c8408193ba27fc00683fb00460fe452081b3011a01ec66586b70d6901ee17b827707f60fd41a683cd10e61f4c80e82b3159e063436a81d680d3008422a811b14b601dc4dc844d002e021c02b801107ea0fac04281a9000601ec0409215051e03fc080815b0b1a27fc79f8d951eba3c3c235806903f109ce52d868f127628820e1ca49069a28220c4c0c324c21bdc35e8a3a82f70e941cf8a6682db282450689f9133a27ec18183dc82a30fec1fa829c82630e94485891712da21d43b683d5051604c209dc017089a0fe422a858d03920c0c37b890b122e25b443a8151027624ec517413b86060e942b9813b0ede2ad43278a1a82a324ec50e413b8ae60f743b789c10c9e268a08bc01100ee03f490a800d165204ec3cb8a4914120a2408b413b802227fc13e8a41022f06241a687531e2d032e1c78ad880af01dc00880cb00ae0034594813b01f9031e141828b1686273a02bc05702ba031c008800d022d031e0ae80c7002200343d781c321aa282207dc0dd158d031e0658057002203ec0ae800d022e070c06390d513fd045e08e871d07f60fd41fc874d0e7a335c6718c6f19fa333c025802b1359031e02b80cb01f6057400680111652045c1fd83f9038609cc06389ef0e22264435a867f0035031e50683a502aa029c0a880f90606004422a831b0e1205b40bd885b0a6e2c4c57080c7128a27e477091cb01a6242c4fd896d01ba15bc3b64273a1aa00420bdc303125e24348e5817b14ce0e943b6856f0ae608b606e8a5682f721c44978011073e0f441ea8339045a09cc6db857302f628f2139ca4d018e2afa116c8cb01ba15bc0b48b0d0b3d045e008815d00ee045c0e190d513e507862b780dd04a9070e0e18cd71b123c5c39c822d1e45070e0258c6f1b161ce408cc2230a59045e03b801107f60fe41c7873d13e6335c0258c6e81f71bcc14b40cb80221b3406580fb00ee057407e803f0dae005c22683f7038629dc557921520c228840d48283022e3c7c26481190a25070e0ae80110db21b5403b8017089a1e5c53d8a35242a418450a808500fe26ac5a2864d0cb629fc0e18d751222216207dc07702ba03f40088445002e11345418ad5242a418451581d105060f1478f92030b36485c78e40cb80ae004436c80210dae1d247418154815b)) (q (ReplayFast.packedGroup 6 0x39ac1578ccf091241cc08e803b142e013c8bf80e5096202cc3f88679114242fc25c410fa0de3bb4018848920e62974786810f022728040a7410fa0e6047484591bf1e1e39ac085c51d0b2a13a2082cd211e8102ae77e824302be04f40554103906603fe8e38809020903f6291851d0006422c7a540fb9df6422c00140eba4424db2046c13d011a3782070c51d0b2a047a06ec4e91cd903662448f250962297403a90731e063c5c102811d01a64a7c00140d38c2e148c18e810b04f1033e77f906f1ed5032e791906f1ddd032611582291b15031e7028e0702ce3802061c21300be059c03b8f35000608cc09e90568177083c9b640b7841a130a058c20d0a5902be23284671ebd02b60ab81692252000a055c5230005028e8df8002811b074c00140858fde4832040c989087a482c80886030a024e6203bc46d0c2a060441a888110f21f2442981030f8101be008809f1a0204548cc817909ea0364070915b058a0322035d0f32412419a034c0bb000202da02bc30d035e3f3a026c04d012a023c79d80431c15013678e847f1e3100fe6c88d8d1b12024c6908d56806f009c42f806c806b08a42ba40238de21442010c51d02bd007e28e87a3221900762368d1c802f360c83680a28023007400b899f0046007c010815d003a01dc008803515721e3455f9029242a0a344d981a5143500d6132801c8047131400f8021007e057400e8b110a1e0af401181fb0f1a2a841ff8ae28047004400e801f20524854099801d051a004490a9029098a008401f82bd00ee0ffc0b081a51449007e010803f00ee004400f86d70daa00da00fc077004200740578a83007e00441fa83f914d6008c4ea860b14f60ffc537855b09ce13f428580a714e6252c069801f01d62d2a011c077004629fc010801d015e2a0c00883f507f20754183861102a20634918882910561ffc48b81f714de156c27384fd0a16029c53982611295008e03b8021003a02bc541835d0c0e180450a89d514f60a040df402180221ecc00ec07700220074011815d0f5e2a0c03b801d0046057401a8a350d7e0bf400880210e761d1c53b854107f60fe4006879f0d6a1bc412a86f70f762452011c077003a008400883fb07f21e0c13a803f001a1d5401180fd0e162ca476f86d7006f01bc53d40238f0601dc089801d804201dc008845708aa11141fd83f9003a113401b8275009a0cdc0068ff5004641cc2b286d716521ad407e871104820d4c0358246804700741fd8457004201dc01b8275089a1114008804d001a3fd419b8783004601d402b8903051e1084034806b0ce203f45a2808480af04fc02b407b8b8a3bba02bc00307960cdc781907d063a296c3c7879714ce1e745314023803a0fec22b802100ee00dc13a844d088a0044026800d1fea0cdc3c1802300ae01ec040824901fa1c2c76f8247037102160e88797035102060088023002e183c30481b715c2013a03dc057003a0fec22b802100ee00dc13a844d088a0044026800d1fea0cdc3c183f9049601a408b83410d9a1e7435a892d0e220d344f74057803a0fec22b802100ee00dc13a844d088a0044026800d1fea0cdc3c1805700d201ac07e807b0532070c1a0916f0f2e296a03dc011242a01dc727406b803a0fec22b802100ee00dc13a844d088a0044026800d1fea0cdc1fc86cd0f3a1ad4496871106720f840424069a58e092202bc0172075013602680370f0600fc03b82750042004422b844507f60fe400e844d07ee00343aa8ff51e66015c78b8f2b00d2362c4818ef10b8a0672034c07d1665015e01b80770022031c141860f01fa485451087971455013600680110042115422285650dae01dc01b8017165206c407e4037804200441fd83f902ba1d3c3a3873b006a003459486b5006e158422a844d14da1bc467c8cdf009a015c1a780ad1331015e526857314790136520834f130d00de0108bcd02ba00d40088455089a1bc417882eb0dd61bb4536803714822abc56d8ac115aa0bdc93083dd121626e4275810f14b605d419c8324806f057437686f1006e00d40108541002201341818189122a23342ce85a1096e2a4c2b98aa6809b11542268a6d0dda1bac3788af9158e15cc67c4037809a00dc6e0404d8022008439d8747059d00de01080110e760fec00687ad142500d600880210e761d1c3a783fb07f20a9435a82df0e6600d426f8dc0806b11542228ae1221100860088035088a00848398ae100ea24fc32e403580ee00d4222802100ea0044839838f006e2a2c034879f0ebd00de222802100ea00443238077006a01345288a3514ee0044222802100ea41cc1c7875f0f0600dc498890f00d6498454140378e120eac3b280370eda07844d5404d80ee0044222802100ea41cc00b844d021e1a3c04389ab142a01fc1af403580221114010807520e60e3c01a8a4105ee0134034874515aa1afc37b890d122e42c443a827305ee0ce447d82b304ee097a026c011088a008403a804d20e500d60088445004201d48398035009b1e0c0654035802205743cf8011009a015c380871102f601ac57e80350df6242c48b896d10ea0f4403d8339149a1db401b856f0ae6269406e8a3c80f7299c3b6856f0aee15cc11689a680d70044222802100ea41cc1c78744806b292401a8a6280af01340348445004241cc0088075071e0b043b086cd0a31) (q (ReplayFast.packedGroup 6 0x4bc43c887f110a416420e8aff0be23c9c39a85bb0b8a3bbc0f791fa819712d46f28f1908c6285c0088cd700c23c0c0b38da51dde000c09b91bf013e01c422380f300de34048f4919902ca0cbc01e9071214d029e00880390126016c1f78061096a3c8c065848914ba00c48398de51e0604740c080a71be62bc48d38e6d0006076404e8f25001e460c40489191c81029e0498f030302122403a820520e60474018842908c6029c73684c922860abc09a888110f2414c40e87c9110a17040cd909f083a0c140e085f7210a077a053c48900ea0814839811d01263c0c23181370006034c046c6651e49001670380a71c2202342438af1234e41cc03a8de1023a052410284b51bca381c70184631c024bc40638615151a38540f78237085200bc30a8c8d0b76094400285f123f5023670380a71c22380c25a8df31c0210a424683ef00be185492c8dff0156381411c9227011a01c2055c3ef00be123421486150d3e383c2318c95142e09ec6d288e7000621f429d91431bc204dc04f91e901ea4664079816503da442a053ce03096a12248378a5d20e637fc0558de51c02047401880e115e2469c0538de081c3380c25a846320de38042449073023a29746f280ab1be60384069883a81c300448378dff006212242148e03191e324c25a8003098246fc7098de122d213240708e40820737847028e0125e237fc30a8181223a080c49e936c818f381c6ff8429018d03fe15790f3023a419c102848303e6102c02a8e9b0b760394262936d103601a2029c24f00a503f621488be81b7381c6f08e15085209aa067cf071e22254c77640b789921542005c0f523d90026291800b001243ea055ce05043637fa044d0a90111025e04e8181005a4592044c0ab21a2025c919824d2292055c25991b7007602ac879811d0906419c1028089016e173c52e92ad027a02bc00180cf01b6148c07e80ff1ce63bd489490af225503fe1f7848d235103f650b8cfd26a1036e50b8cf524a5033e01d8089142e333c9a840b78022025c2599233229202ac24190f300c202dc088865908bd02de05590f3029e473c055c097096a45249198157049a02ac2438af1234e01d48398003040a04740a4866500863d047838f291ce21854989809d249102ae04b8a17096a02ac52e804319c6036a055c097096a02ac05b8f188157025c25a80ab1e7202de690938d091203f2055c097096a0fbc24680ab211602dc02180af1e823c1c79e8f291e7e185413d805f0a3a472205bc01122921224254811120e502ae2468097096a000c0558465019e41bc9c68f411e0e02dc79440cf800612d40558465091a033c07e848900863d0478380b7816e037207ec0750cca090a067ca1719be036a055c011246609348a481571e7a3c347978d21271a082418e84891df212a483981810a3604740fe90af0211025e067809721c202ac78d8f4f1e1203f48688f4881fb43cc08e9067040a03f407f8003027a3cac39781f081ff081423380dd1e5608e477a92b120be238c9b48a3881bb002c6d240aba1a20fbc879811d20ce02ac7928f031e3e017c06e8003211604f4790816f1e2d0376102848301fd02ae87990670c4e0374055813d01f72a0412140ab87de08142418003015608e407d80ffa23a4e8207dc3ef08ce285c67a8f0d1df2057c293917f09623d7206ec3ef21e60474833820508ce3c4c7b0805f0c2a0374001908b1ece14742ca87cf26c1037624180d98a46447431d40cf896a025c313804321c23ce478c8f4300760fbc2338f07019e121c57891a720e639c4001811d029202747949313031e0a140818f3e819f3cf4106803b07de036407f80ce81b3119c291815f019f40ec77940ab8906033a04bd0e1012e03647a68f6b01562a0403540ab87de3c4479190f320ce3d7c0578a81015503668b08096819f44dc0a74097896a0414870848920de297403a9073040a047404b8f1b1e9e3c2479c8f2b1dea185c12883ed08c600c40c090fb01fa3d2457891a71ce6029e07d8002812f1224839811d00ea081452e807900ce12d41f780a719a2335479280cb1e063c6478b80970302118c21480310fd2033c57891a71cda000c04e82af08a6414c29585290b8e170444a40cf9e4a122478f80d301b2000c0528f21237e147406e40a7891241cc08e8075040a2974030810f019e029c57891a70006042c30b92b110621f2441b887d1146044c7948e71005a03ea089c01100be08142318429006226fc91c84b90a36149c26285930ac619043a5845f096239e407d933882173d0c79a8e7d006203ee1578816814f043c067848920e6047403a820514ba03ec12892990be603fc0858429014d042e7948f3d08ca034a053c48920e6297407c814f014e4ac4418887d00ea081412892990dce20dc30b805f08c600c48cf89bf2472171c2918cf104d103fe95887c90c2e017c1f780032116042c21480fe82173cf47668f3e81ff4ac43e488a304a24a643738463098212e4678859519ed03ee244907314ba3d0c7b084290062044c839811d211646fc7b3810b1cf9033e1f7848920e6047403a820514ba41bc01d80cf1de63bc4231842901f63be457891a71cd2000c04e8285063a063c41980ff1df503ee30b805f07de034c34f80fa821f41bc7838eed08c610a4018810f15e2469c7358003013a41bc7768a5d1e0a) (ReplayFast.packedGroup 6 0x36146b382af1b120d241f283cb18b24a4473340978852371a044cd8d00ff42a44584077a65a0014500800e8027363404a8f18801f24846c480931aad001600280890926003c8c98f4d08ce004c833918704663bd47848f2b00ee03fc7394077a0ce0814879814523723d2406e80028027003c00291931e9a119c044849300b63ce41f68013046636d48a980711e9239cc09e80030a463c2430a81d3088212dc82c92c08027003c79c80051e56004c0558ef48027003c00291931e9a08a42e280131e922bc48d38e7300063c2418e818126da24f491b4013801e00148c98f4d0b8a119c0098e7309921cd47174013a65a0012007c089000a003c03b90d1012e185424991cf00fe151c879811d20ce08cc1029187090600e450b90490816178c2e980131d3616ec262809b014e060407f8cdf03ca45d4195853f02ae46443388f34814f119c778872f0c7223a482c8aff2665026e30a846700b6018450b8e6f1cd232b439780cb0c7239f447187cf1f0639e204bd1cf00fe119c8338233230e3c147358eed0e5e0abc879811d20ce081424181f31d36015426280e500d21fcc3f789c3117a4dd203fd0670466461c7978f0d1df203fc73b4077800a003c8c991871dfa3c4483382331e6601dc07f8e7a80ef473c007c089000a003c1198071027a000c03a8447023a464c6da80af22a60fbc249805b00ee025c04d8f3d1e0e39c429186150ada027442988990fc6221c45c880d2252246403f8f3f014e12dc2aa868724323d12053c3ef0166495c2d48f448137111c1f7849300b610a404d8523014e074c07e880323fa184c30a859b02ae3c3c0618f12814f0fbc2498e6b0c2a15b444e80a7016619d473f40b38926016c2cd91e2814f39f427b86871cfd026e73b809d005e10a40f48b01159a41142dd80e503661014156935710fd025e1f7849300b63d047af8e7b1e2210a40e980fd1006185c2cd859502ae3dac7b687731ec901de01c805b012e01dc79e8ef31e0e05c4738407780720fbc249805b085201dc059809b014e074c07e880323fa18542cd81571e1e030e3b98f14814f39ac0538e688167148c249805b0c26074c20085c51cd1026e73e8eff1e2600b406140779e1a39dc77c8213005a01da04bc3ef1e823d7c73d8f111dfa10a48a1802f013a44b2007c00f000a022401c83ef00b6026c2438af1234e240c03a8003040a02cc7798f291e0e4c4c04b8e7081670014044809b090e01d41029073023a469c001890315e215040078467232600e41f7849300b609dc21480c70166059c18e9287198a3324734852b0a52149c017809d22ca061c07086711dfd02ce214846700720fbc02d8eed019e39ac01885c510f221fc441809d055e22143f887cb0342106c059817f0529026e002809b015744d411885788137003c002808901363cf47798f291e0e083c39780cb0155035630a820f01d5032e84f8439272902ae3388f428137003c00280890852031c04d80ab02ce4cb473491431102270c13d40c78852119c01c83ef00b609dc66e8cd91de23c14018818112a6171415c82131b4221e412c825b20a622143e082f90836035441040ab81563bb2053c031042601da04dcf2f1e1a059c77c400f800a02248c9803907de016c7a0809b090e2bc48d39073120601d473d80032032047477e8f11040a00bc04e8181001e1f0c40488311f622bda04dc00523263d0400291931ebe10a42318f33014e026c89a811d026e39ec264914310fe416457f86871ed9026e00291931e2210a42318f330112124c13b8efd041e060404d9073088e031c73d84c9228604bc440887f0f92416484f8aff1ed619b47b640c7a3263c4401c8ab702ae46443388f6a8137060410780310852118c01c83ef00b6047409b8e7b0992450c1578135110221e440e88850f82066c20e809b21d9029e8c98f5f08523ccc0018707265a39ea044c005011238241f7848d2326384423380a70906419c8c38205046637fc7008e05223a031c7068af1234e040a063c61520ce08146d2872f000618e48dc88e71bc220649b640a7a326384405384871b6a240c06340a79c0e10a48c98e1107de3834053823322a601c46f0813d2286000c43c80db1a5619d470940a7814e3832055c72f0452433a053d1931c2238147038e010156031a002c089014e001406590d1012643cc8338483096a37cc07d823f255a290c09e88f281f7419c082862701f5041604980d9a2c23c8a065c0a7000a02248688e0322c2384423390f3090612341f784b51be6032c09e8e0101b2000a065d16101f6419a053c0891e36024c704400581120fbc2468005012600e478c8429014e032c00884b50112121c83981491bca024c5788e6d234e000c04e802f00ea081408e85410c4e118c66a8cd100b6018478182430c2a059c18e928722ca14ac2948527030e061479081ef01c23c949008333191a170c47f88dd104617dc0ed86571781038618e802f08c63b2412e85c325aa23fc471889b11964d6a065c00501263c64214803900b612341f784b51be6032c0708e6d1e0600bc02d861503a6000c09e8071040a08e477785c5191903862148463091a0fbc91381431dde01c40188953040a220443c8f030f92185403b81810f9e000c91b8f21063609c2065c4b51be600140498f190852118c24683ef1bca032c73684c92286))))) (q (q (q (ReplayFast.packedGroup 6 0x37c440843f23dd037e23588c31b050226258803b00c612248cb91b5159641cc06f826d0bf642640e68088835f14ec91641ad886a18dc2dd843f152210320d4d1c10faa4af2042c027010906960ee8d82834740f46b1417d8ece05f20d0c493091e35720cec46d23be38ba074c12d0e4e358c07487db087e455a0ccd1c111c6367a0cbc2070dae4bfa0cac523013a44a46618557016a02e41e982fb10ba1fec38740098c2e09440048f888327149c0af418f8052087403641898dde10920c3c0931c0d04ae2e289a91b05005e30980168037110c20440198886006c00c4085825602120c2c6650126384a0bec25102e105de02f849b0c2e09440bb417b917624da0bcc61704a23b143914177a5023f120bac12d1ac6416c05b41718c2e4ac4530865482df127c0c0861704ba083c87d40ef805603ba081cfff1ba6040c6e5415182a241ec03280968217088c08540b788d602da04ac05f0129037623880dc82db121444b4167812606f2061c485018505861048816809324140244007841a001a0aec05b054d054e24f919080ef01dc0a9815d1ea901de03b8f5a82bb165c7a94153a1be16647ae4127801e049a081c4690205054638c832e829f04bc97d413b996a001209ac1ff010d049e0938e0a8267073c2134129800a3d1a092c31d041204a41b188ad10c902161578b05024a02143ec405d80be0172075c4c9055e2c1c05c405d805a060418e820f00ba0274075413188220012093c1bd1e39048609783cb0e56256c435801e823f00a40138e86822f131c26588fe813f019404f8024822b019429e809682273cb48648f1c821f082410d8f7682171ca47b841098eae051c11d82bb07320e6c1d98334820b176411d916c8207118c2328dcc81b3187c06c40ff8c2e487204ac521012903f6240840a81f7027409080b881ef131440f40f38e5e14740f840eb8f8e10fc94a40e1805a04bc10d82af160e086c157911a81bf122452e91ae80bb048404e805d03020c743e1880715ed036e10f821b1e65032e25780ca81b314e404b40d38252034a067c4b126b100f60308137013e34040799199063600f491b817d0049032e29c8623012d031e29784b1012d030e3a884dc817b188427040b38466458a04ac619111d02463b293aa803f086c157872b06cd004e02e91da800b00140098d8f003e42a40488e08803f00140098d8f012a3c6a00ac1210005004e00a8671002a004c00290a922c2007c0488e111c26184c8b080911c22412c0f98055014a37fc11584b521a24cb4706842301d21a1c1a440a583e6029200fc005002600546cc90a91aae31bc824803303e601549c1904b22c2285c868932d2126007c052c5e70a8606d40db822f02ed007e6b38d851b26365c2338613091a0fbc6c3845d04ba0604065888921f640dc14880030a36055c193811a802b005400f892080fb03d48918a58803f007c2598a1700fa335c00cc03b003101f604a8014803f0054490801500260fbc00284b500fa006c04a8f250c2600ec2348059142e12d486888451e3e00647368443096204b42048f21014a131400f40118022449a057c0110e19029e008904e812f004422f4089802202f203fc01103450096008802480fb0054009809501b100fe0938002802b00140078005002600ec02881e7009e31bc50b80f726e6110c305840a8027004c00a84b5007e01f403f403f8c4e12d402640158026001425a90f9007e0054338803f0d0e366401f808903d208bc25a8d8d0c4e34846ab848d1b36361c12e861308ce4a745808d670b7600bc202888110fa270c463889f0c624c6432a40899b1a00fc04486711b3102263138d8508ba4d1200ac005002612d487c803f0ce200fc25a8d8d0c4e34846ab848d1b3202246c286131b16119c3438d9b0e520054102828f053618dc6c388e31386097445b88a30caa30e43c784b8802b07a481d932d1f6600549848de2811303249a2403f896a189c01f4013812e004c04484b500fd025e0098097011101de86f8f628027022425a804d002202242348077000a285c25a801b001e004c04a80630076029c2428757015e186c259918309523c0c04393731e4214c4299853502ae05d400180df01662ab485d8e6c81670814108864b0bb23bba057c077000a022400980a7012a003c01d80af20763bba057c03b108a39b47928757090a00ac2148469091a0fbc057820521d63c0c79086170322000c99e8a790b2613144da40af8cf23c942348f271e06185c10890eb1e421d9c0c88c0105a2000a053c00f012a3c7c0538a011cd9029e214803b22864dc443c8f212072422c8e392550005022603b80051b2e19f400284b521f2029c0448d84814f19946c68d891b32003c05384850eae361c0188463091a0fbc958815f10621f2428d887d114648e44cb84b8814f36646c98a011ace4a3c33c8d9a80ef001425a80771b1a01fc009407780ee001405380970111029e03b80051b2e19f400280898fda003a03bc005096a01dc0448077000a10a46e393428137083c84f4077800a004c03b8005096a026c05380af1a42024470840af815e4d242148463012a3c5c7368227025601b43ec87d710fa227493184c5001e018c25a801b090a285c33c834915a63c8429784b10e7e2a72057c429012a3c5c73690e91e3d029e04a8eee8137365c21486791b16) (ReplayFast.packedGroup 6 0xb0623a803682170c7415e886502150af612788ac857710e46cf42b9893a037215bc21f0302477449e91b2856b086478142b3a4f6092a158c66f03e10aae0478f24846b08941068234854f11f48df42a580ce0a72151ce731e1202ec79542a1801e067c10e8471022e470c95881f120be120c471911d1165073e81681ce836309f46c640b180063c1c79481250cfe3d1201ec19f045a33ac24f805b043a02c415081f107da014c08b803d000603749138258807b00f40d88258807b320414788e30a36417c01e42a1843a067c24f84832372000c06e8a4304b10a7603c8126839f128c0e7429988e245aa14bc53b2426405a14ac13d04b10a4e2e28d83045245da100d2cf04010a462388c810e5e4dea0cac123032906b623881ac8023018c00840eb825e03aa044d1930111069623681a4803f0f2c00f40eb805e03aa147c47109b1007e097801e851b02bc3ac4285a1fa1de4389856284f711c40ae422b84f604bc10b88e311ce417c3f791b0834b0fb424f805b0c260a12014c3ed0052184c11585c503490a1e014822b0a9e499a142c8911b050a068fc811a84ff15642198552834708440d1915484fb023c78c4275817e07f2139c08f1ddd00d61028b310069011e236804684e316ec05d426d82324c5a135ce611b6a045c0cf91a715e20964001805d03c9043e12b825d1b5501060208588800b0014087411f800a047a089c005022509a60028ee684cb00144bc4261800a2daa12fc0052295096e002880084b300147964255800a375a126c0051ba9092e0028f58849300146744241800a33b211bc0051afd08d60028db0845b00146774227800a3f0210ec0051ead086e0028fe2842b00142174213800a10aa107c0050861081e0028fd2840700147f241ff800a3f7a0fec0051ea907ee002900283f300147fc41f7800a40020f8c0051e7507b60028ea483cf001475341e5800a39d20f0c0051d1d077e002901283b300147f041d7800a3d6a0e4c0051ea507060028ee8837300147d241b3800a3eea0d5c0051f6906860028fbe833f00147854189800a3f0a0c3c005201906160028f94830700146e8417f800a3f620b8c005201d04ee0028f96826700147c04117800a3bda06cc0051d0d03260028f98812700146dd408d800a382a020cb450b0d006e0028d90801f3c74002c13b001e00140c2801a801f0014049801b0c4e023485481b2800b04ec0028067096a0794093400581b20104002801b001e032465a84910126189c70a81c91c021d9c0b8906f1bfd036600291ab196a024c7074041801e024c00d91930305003e06c8277000a01040c4800f095a4d8c93785fd09f2285c9b991a281b303640498d5681b342a46c4408d811a006a049c09300f2006c25a906f024e07b404940c98cf2006a049c1d903ca04cc0c3811701b203241f6817f08c601e400d84b5012637cc0e88f030a3a05bc78b41878036199406c817f0356006c9bb8079096a024c6f281e1234e3c0c94b80028267079403c800e8193006c33281aa803712d4064801b1a4211840f280c91e45006e00d8f410193032425a801b03ca0132078d0a90099038e24380f08193079c06480e30266061c00d8005244a32d47038e0d1bfe384c1f685c5043e184c00b93a11f3e1314001800b1bc1061e07181e50307001465a8e02826703240f2922281c70794071813300b600149128093000a0104233801b1e323c947778f1f07da184c2e287a310f221147178e6c826704cc0648141890e0524839413381c6079408b8005244a05040d5849300b6024c1f684671dde3c7c2e280350a3a04ca0a0c005244a07940d580c903ca038c08b849300b605040bfc0931ddd05061f684670b8a00d409981318a4e07c208bc0790036061c78c40f18a6a077a071c1d903ca036603c8df6819312d40eb8d21024e00149c78005244a366430984b503ae34846ab805b008207646ca81f307da119c6c285c5212a359c0648d930f460362064c1d703b212d469081a11b2a00149128d991aae016c1f6846701921a1c0dc8d9b01c6000c0a081f31f664e0c078932923cd038e29381c08193001402081f3244a366484a8d671b0a17143098c6918da04c41f684671b160324071813311c6239c29288b7103221f40cf8d83030605fc08b88dd0bf219443b386871b35078657881e083e3469c00141ed8b4a001206fc229099204bc06f41e984c63cda0c3c01b030d079e9c7800483cb4cc400241e1812639b20efc13f0ad1076e31892b3080d07668d5800483af006c6c641d3811e3c7a05dc09b127a02ea0e8ca5d024d006e00d80048393095c0e4401ba25e074499d9305003507460209116839f14ec04b40098412002209ad0d3026907260d982511c01070e1048617008d070602d8613118a15f20dfc09b127a171405d41b7a316438a099c61323924e5a071c229261d036643c8e2e80e3122403084b101b205a44548bdb22fa022a037c061026e46fc038844700dd011e02f85272481004602384ad129204d407181330021056e30b81b6820f02740ad8107119215f20c4c6f1031106f62eb85e909b6120401191ff231d06e66ca85991b3506de12e8fc4822b12042f4811482a30cbc38b8150822b456408a41b59d3640942418061083e032c2da41b39076384206ec21701b906c607a91cc81bf1cbc23585c51b06)) (q (ReplayFast.packedGroup 6 0x2ec41b85bb059e03f410340d1a0de00da065c037019641bc08b40cb806e020c12c862703ca015c0fe85df03e211ac09080b58cf2075a01bc08304b200dc06580b501b6239c47487ef103221a410e872f03ca04bc15780df06ce07c4241828b01c1032e0418037031a078412c821b01be4e2c10340378106096400780b511ce1fbc43e81e5022e04bc54081ef159a07c482280e5006d02d600380ca8157463407340838106025652e821c8107020c0c68627054201d2041c083022e0b0c001408380ea184c238800f093e016c07c852303ca045c091809d0472419c0f880f307da00bc26488f1088227c43f8880920b202d405c9129123202dc2ab80d105f61e1c12d4075800e092a034c0cd093e097403487e3010601d40f24083a3d6055c0418033108901d602b8471019a01d40f89025015616ec5408117268e4a4a03ac0690fc6097402b8627019a46ac094926502ae01d4150811701660b1a03ac02f099207bc566938301ca176c115829480d3097402b8613093e03e423880cd11ca20bc43d912b0212042c1248241022e07940f883ed228638bc2b680950b8616f428f80690d322234431821500ea00e40078aa5190214dc4ba83a9011d042e29d8d01026e0c6c1004109a04a16ec14c80ab840a085c14a858e80af015c10e4075816602aa02bc19f000e015c12580cd20de12248c991ab14ba41cc08b807504b20474102800f0133185c12e935f0f921f944198869106220643f78181093e016c0f8812907da11ac018803924ca034c42a87c302ae000c28d809923d2046c0f2831b055e03ac145836081e707c400183ed08d6004a02bc0cd22820334003807903a241bc02b80fd04b2045c0f285bb0176092a066c01d0035028611492f88123055c048408f893e06dc04140298a7604e414b401d8052023c00e90c080534cb4014408f8d1200a60338079024e19ec0478815054a03cc24f80cd0142042479085a702163bbc94e807d03a6183c01484c524e5042e93a80cc82130334084927504e5042605082a501e6033403e868503a60a1c79340f381420ff408582aa819b023c00e8e6c8143007407982a480fb4a742d5860f25b1015e07a84e300fa44dc05080552246451c20680cd088e1124306805706e60e3428c85150de215fc38d90f081e7023c73693791e3103a6242814702121d5c3a140c38d0a3c9a060c47b242d01a628f852111250076003801c806f132471791d500d1007601b801d010200dc060808f0d123c92060c0370d1203cc06180370d0a023c060849f00f2056413e80e91e4d030e01b86891029030601b8a230039029e0038f4e803b00dc04780c30f62001c1f784991e4a029c13e846f01e63c8c30986851e4e030478b80e91e3e11e42d5927b1e42069c00192e90e3a0ad400e88e3116e056c78140e98c2611bc26480290e4e03a4777819d040a07bc98f903a81e719ec01b40a7800e3c9401b90d103d63c7c79080a71e462d4c77781a31e05029e28e812d004e029c78140c38d1200da052c0c322b100de0478007049600340078037007204a40cf91ab03fa097430b85a5022e455441788f10d0e3f140eb403783e602940f8846f004e067c079811703464554108818103921f240a993830fba055c0368279006d03ce0cf861704ba07cc07980a503e20fb424f8027045e4cbc2dd85e103c608741328879110607743f087df0392020c95e82c12706055c13cc11d0ec5078e079822f03e602940f8822d0b7617842ea85e51c5e08740e488f72706424c1ec90ef053e047499a885e81e719f412c821d01821a1c0eb40a5800e092c079806700f2049c033807903c63ecc82581a3014a045a0f4c1e91e6107168328116836b148c03687df04f1063e958903d031d032e1258c810439000612580030002067a05ec52307de125c0af40658936057a000c25108e63e2400092f4800f042c00381eb0562001c08581eb017a006c085822d000e33ac0da8129007212641f780610906032c332821d00ca44dc0e2800303ca045c444819e817b001c08581eb01e6042a053c47507de12640d4406580ca029c20480cb0179001e3378006856f04f403940f3a1a20722003c2b1056e1994085801b090619c40799073023a067c00781fd043a000c0e48471000d03ce08584830cca01d48398205023a04f412c81fd043a03cc0e442b7a1a2042a158c6710549042e158866505720b4416a92a7043a042c93a800f022e1714018929d03aa0adc0cf42d585a219bc14e40dd81ba067a168d32d02150b3e1f6846b21210ae6332866f05710b3616a8d8685730b3c16682b9043a0b4413a83ed08da003c0fe8003093a149c0cf82d58c2a08341278fa121f61f8c4e442d185a2042a169d15304b10b4603c806e857301e4085806f22a609640cf81fd043a000c15c81c8859b042c03c82cc859f0b14085807915e20b36996812682171994085416582ca0bb215dc615041a0aec4fb42c9844a03a2163c0df04b1042e158866f02150b162528668821719c414e810b043a079423682c5001e045c0e484c90256067a162c2c503921324007802f033e093c0e482590456039456642c5839208e40cf861503de19b40eb8b010e4e16ec0ce42c38472458a085c21d03ca042c08b800f00a6067a085c29d15d2096424391a700ea0054102800f0006067c085866d03ad) (ReplayFast.packedGroup 6 0x11c053800701363a0474b87a5006a3a2a04dc68903c9011e0038e7d03ca095c0148613014e028c24e8289013639a43d28a23234e2ba47388069000639bc0238e6a8157052403940a3800a39dc00e8d6703ca02ac9348ae901461a141f240ab8f4a39a405180ab053640ca055c0ab000e02bc04d8e96815f026c01ac029090e288c74680350c261714236863511c6099c6a440ab81561a2404d8e8a81571e9474240a3803a359c05180a70156121c0578e69016349a473640af83c2240c06c40ab814e09dc2b7800700f239f412b91a704de05cc05f8ba2814f001473b40a3800a39dc050809b800e39f404d87a5093a00a402d91a71ce2000c29380d6814307943448e6c813700746b3409188b2187430f863d25d900a6014867b0121026600280071ec102460028f5f0122288c014409181323c8c7a680071ed60244014825700e64a9c8d38af1023a3d9400186951cf502663448028812300746cb867b00530334014821d000a02440e44095a6ee0962048d1670292096409f8145023a464c0f28003005a0abc0078161033d00a60488029043a19f4837829c812300a4048906f012a024481a8f4c812b0244934809515e2469c039811d000e4a9c04c8fef1f563b5c74a93931fd502667b28f6b1cf61dac0014095800a3d7a048c01d0cf6365a02bc005003a364a014c1170cf63bf200fc28d015e1892009d2f70a821c9c3978f451e6e36a42a34005800e004c0029033254e00a400f8f671ed608f411f91931dfe3cd47898f25049e015c8b08f4280af11f42358094803f00a40028013206a007c7a68057000a20140148005003e4de473d8091002640cc77e80991e4608cc79980bb1e210266014801f000a3bf49bc8e7b2416004c9538f650a3a01cc08e90330a8209dc34292b51eda165c0838003056e3ccc165875f24e20abc62e401f802602642ef801e813302641fe8056813300140099033047e08f424f8091254e40d402d8f4b1dea3cac78482a30c2e026c9bc8837059e007a048c029000a004c9539035206616ec8128069003e11ac04c80911e9a3d2c11e823f0a3a3bd4795816f1e11026600980050b76409400f846b00524a9c819800708fa3d9c7b5823d047e464c77f8f351e263c9412780958d0a3dbc0908125014639f2048c0130b76409402bc01f08d60014009903500d200a4039811d254e1a243428099012a024483780571e45026615b8a5d00063d947918f6d1e22148c0bc40959e6e3c5c798851d02f23c12048c0911e423bbc28e816f1e050246002867b00af3d947b687670b2e4bec0bd879a803f00a400280132066001c23e80791e823d0c11e823f23263bcc794883f1e0e3c64058809b237e20cc73888690d0a007c7a24029800a004c81a80290b76409402b806987da0fbc79c40578026001401485bb204a4a9c23e805b00ae127c0348f3f0b8a3bec3449275255a2b347908f0f1cf23cc40728257005e132411540698b76409495386852066081430984710f46238c88988b90a3a01cc08e847d1e8a17147808689255a3c9c14781e880af004c0028471254e40d400380a71ece126428e86890d0a3c947b78f130e4e0662014c013000a4a9c81a80070d0a004c0028073023a40cc102805700520fbc7a585851ea1015e039811d206608147b385851edd00a600280132066081402d849f005214749c34029893e11c43138013000a01cc81982050a82016c03c8f690d121c9c79092b523ee095c2918003056e3cc43af83cb04de30f2009c013000a015c003801d1b2e36646c6920b100a16ec6c280691b3637d4471905f2526361a009c005003a02546ca86890d0a001400e91ab1b1e169c02b80071b32127c6cb861308d60fb46c482570052000c00987e311e249944f88091242d00a6002801d0b4e128c635853b02ca02640148d668133001402b8007003a36646c482571b2e366c8d58d8f0b4e128c26480171b0a07bc04c815724ca1f8c472898b2225026629d858d23364e0c08d40298946169c01480f50f5a42e2014c16b0051025628e849d08d60fb40028057000e007402d8d971b32184c44788f10d12362412b803d0d0a366a034c6850009015e003801d00ae01a46ca4075803a3652034c0c10009015e0348057003a45846c6405780ae01d400e8d8880eb11ac1f6801d0a3a00146c381770cfe366a034c01d1b31015e3418005803a001400d403d8c263f1201bca47222500160028541006e00f402b854703e1015e03a806900ae184c2388095007a000c04e81230a46001424f805b07da00bc264815d10a606943fa8879022e02e47178231055a16ec0dd4095806e0792034c03703ca00f413a8269000644a4406803d006e001403a85412326151c10e81f107da09ea01ec06903e200dc0f2803d04b201d40cf8a81204a09c408b4069807a096401b81e5000a01d424f805b08d601a40fe8095043a02640a7868103ad026645c8d4d033d025628e846b07da184c0554069833e01a403a403d8166001201bc00505a600dc0028075093e0874397803d01ba000a041c3ed2392028201ec137043a067c89a90f3022e3e6c0f84037a326001601e800f006e025412c821d20de045c8b3811d0cd601d40cf9161000a026201ec627001e00dc01e8074806f01d424f805b0106096401b86270196078402b81d901a204cc0dc86170136))) (q (q (ReplayFast.packedGroup 6 0x6600c803900ba0002005c02b08de012c0364001833e00e4854800f00721fb4026805b0002002c00c8039007607c4125811700de075c690811d00a612140fe852f212e15ac3ab8260809b016c00c80392152013400080750a6a134a03ac05b0002006403a869300f207c41258117000607f41f6846f0936064a03cc01900b601d4105800103e2092c00181fd07da11bc30b82510936070c0c8825901d2079203ac0f1007101be0f8824b022e11bc0c74053893605f2000c00b0036000400c800b020600540188053031e092a029c03f04be011c7638258806300e4854800e800300e4854800f002a002c00c810300020964125803100b6014c0f8802b00de1f546a681fc80df082c03681c5008d016e005801a8063002c00d824b0032002c00a8103041600fc01881f103fa00ac01ecd4d247d00c601f820b0016006408191ab03e2000c094802b036900061258015020600c400081fd0936002400140018412005408191ab0002060c069823680630cdc00a8039215200ec01881fd096205a406781af0776351c8b781510bf6073401e809f02aa47649aa403183e2006c1f680ee8017016c08b80392152003c037824b00ea067c0c092b1106220640058af103ca00c401c8d21227e081452e8259055e066c0ea8abc801700e403a8d21227e08140cf92b1106220643f788370c2e017c52e825907da01bc00a8089196a11ac43b815f059e09a400581ed157a07540754075803207c2037c039003201763328d2103e1016e3f6803880af08640dc4053a11600e2024c093046a0932023c12d03c9006601c8ce521523a6c00c8408807b111c2218591275500e6002808c806b43fc1254029802a2b0c00ec0051c05005e78f90a9000d005600281c91c1a33cc67a8768800f3834002c005000e00740b3927b000e00d403a4007807a023c01c92a7000e00e40248128800f007400382570052184c24f80390b462a24243805b0282096411181e5008e045c06b8ab1002e0abc04d88e311d2131400180150fc221a454e92650e3a04041b2404780722a240a0825903ca00bc014801d044611b4243819f20e62b348d3811d01ca000c04e82bd063a1fac68882ba800f00e400382b2807b4a9c01cc035000e3d9c01a8039007a02ac798403d8f4a00d479f801d0052088c01c8035234e000c23683ed04ae184c24f862700b62bc45118f4b1cf21a1400a8f6904da2a3439488e323ee1f840809264807300d40fe401d807200d47908039006a1a240d08039006a007400287a50d1207dc01e802915e239846da81ed027606fc7984039808e003c029803907de0014135801c80a7014c02b868900ba1a1c0b8405d80a6015c00e80050d121e940fc852f0b4600a402e81b3000a0074243803d00523e6c481818480bb121c38e87290ad2052412c4057800a012400e4053800a0074023804902fd007600e8053000a024c01a927b1b7d014e34480cc808f49ec002403d800a00f400e8007006a376c93d8254807b00d4003803d04064a9c7f6403d800a00f4511803d000a00d4003804903bd00f600280070d12061c003803503be2a240f3803907de39846da80c904b2469c0e0805d0311001602b8005039200d400292a71eb900d601e8053006a0014023932d03fd011e01a8af1008d014e023803515e2011c01a92f726f211f401e856f0052001c00280791fd23f54819866b00de290c309846d040a3f6c7698f1704ce238c98b80c2807b00d4002801d007a473c8688d92807b014c01e816700a7014c01a800515e20722029c035093a00a4002805b00a601ec23680a300e6050c93a86850132000c7978ef90c26149c804808280f700d403d80051e79028e578803480f705140394053854e00d605880af008e469c01480070152000c05f80a7008e02bc0298db524d200d4059802f005211b41f6849d014644ec85a8ef1023a238c43c85ab0b8a076a029c035016600bc014846d07da02bc0538047093a014c30985ab017602e405f8003014644ec9658f17023a238c43c8ae900f6076a05dc02900a6184c059846d07da02bc023849d00b6095c05d8fc511e204c444740bb8052014c30980b308da0fb405780a7008e00d424e80ab1e6e02e405f80a2817302bc8d3804680a702e40598029000e3c9477f80531e2502e602380a708fa41cc0148007015e011c5748f35016611b41f6849d023a04fc0018527250e3c4a059c0a7008e1a240598073008e02bc3d2811d027e3c640538047006a095c81a80030d2a3ce2059c0071e8602bc3d28046815f02c405780a7008e15bc01480070c4e001404c8f1f1ec6184c12b87671f8a23e481a87e71e9240cc0399265256a02fc09e875f1e5e40241e58c5f25c230f2058c685014d02be34480a7800a0724014808f008e121c01a80070496184c0578259234a029a057cae91b6a045c00791c3033d029e014846d07da12742b782750147000c00a913a813711b43db80e3098a1c74149408fa1a207c2023c01d003600f6003801d1b321a2400e8d890d12015c868809b0a6a007408780290c26011c0d88d8f1316361c01c80531b0a1a140f78d9b27061d9c01e808f11e2055c417828081370074087802900f2001c137856f02e602fc4d090d10006026c2368d8c8137149c24e8029003a0b346c440479446015a01ac01d1ace011c0f280b103ca) (ReplayFast.packedGroup 6 0x5a059c1ef00a102c60288319009d00de2408036800f1144003409188920242041c2a901050106010804080d7177c03540a7814e00c2027c03b009d014601d8050815f008453640ad81260792055c093000102a61898074814304b4050406398ae4b840314087810e00ac0184005808a199400240a78096006a00ec08f03f5001600e82bf0009003e00e800e80b7016c002401f81660012003c007003d012600e80488147001c14640118022001204fc01d022501ae00e806a813702b400240998316001204bd373000902568e3800481272804002408f9a420012046c43b0009022e9268004811300747904087803a3c62040c01d1a2d01fe00e8c7a80fb007469a407b800e025a03cc01d07c901d600e83e680e3001c03f406f803a091a034c01d048500ee01d8004804b001c01240638116001202ec087000901368178004808b129c0024043800e02fa01fc005008a071c8174039803a0912017c01d1b1100ae002803b08ee4044129924c805300142d3800d007629f421d921714e2494200ed0a90009004e5618004800f018c002c00701120014393802e800b004c07a932d000e013405884730a82010c014802b000a00fc00e80ab239a29a4046805d098a04aa015c0290156004c996801d0072013405880430056089450386130175010e01c8013265a013402180b0809b02f40174043a6f221b2003c007002601f401c40138086001c009802f807219ec0554013802602c423980a9007200bc04d84c90192027c1648689003900be239803920221a2404484c505920072009c039254e004c33780388027010c00a807b005e00a4054809b0072147403480b108fa40d4039806f023a02dc45c804d002601c2026c46b07da147403a80a7092a0132034c4c9025a02ac0348092807b11cc01e402f80f600bc01c808100f100be0218007005e025404780390cee0072047c0390ce613140478b1701321994055409988e60b24054408f807202c481285bb0ce600a403980c1023a081404f8585015501be2c98009097900be01c80a3016220140178092809b470404c402f8052004c037808f015e013401c8053005d028e051849507de010c00380a9015614742398027025a06a404640a3807211dc8af4095a02200e2021d0d10086023e34480388087026c00e8029011e025406180ab014602a423783ed00f6024c3098191000600e42d58535012601ec015803908f2010c47880c9018e027a064c6850071031e24d876701fe0232061c029016202ac05ec039002602ee3378092811f007405d80b10156046410f808f15d2017205dc04b0039028e1628038812b49ec01c40578432015a044c0390d0a027a041c481047617b43c091390c9501c66a6804c80d3147424d861308ea01641f6802b059e43fc98387df10f201b43168406807b082c01e40658ece2fd202dc063094e025a02bc6151905012602b8048808708943eb88e525763dcc08e91e4806f136c0de840e805f1a1402d40098012129c010807b0012129c017809f0cfe0024253802f013e02ac01b868b003900de2388009094a129c04984a100f20fbc00980b100b243fc3ea88e30c26110c1128f730c6a152c2dd800b0816026a004c039001242a402181f1006e006c34b9024806f110c2598021001212b4854804303e200dc89b812907de019410e847100b20894023811f00da1f5401ac471006a07f201bc5e70815002601b802100ca01a400d8009033d01a601081fd08e6008401b8039095a04a41f786650a3a1fb400740659ae60762017c0210b2e00bc253807a805f00843c1854100ed008625884a3007100262ef8029000207c4010866500c22bc4001824b04120724235800901a6126c094890503f9000683780210cca177c03081e503e2092c0018117033e00bc98682af10621fbc07d84c5000100860348020801f092c0078117033e01940fe4021a32619948d385df005207c41f6824b227e08f400a800f196a11ac08b819f03fa21dc010406980e200a2030c061012a00a4561806180d2018431f903280c30184034ca5d04b1018633284890052129c03080970052129c53a8073232600ec5658089022204d201bd0a9007100a633d8038802700dc0348029018600e497b80c1046240942dd83fd08e21a2c047805d0152023400980d4805301a401c8037204a16ec74d84c500e60474060820508fa184c03080bb00523c5c238872f0c7223a482c855704fe148c28e85930146073c04140bb806e02ec8688014817700dc03480391d361314039811d011e0a4428e92a700f501a601c8073206a030411c82b702922124046801500f20074001805d08e202f201bc0390d0a01a401c92a700e604740608205017600dc04f4069807200540398149011e00e403980150cd2122c953813f023a40d404d8003011a01a403d846d2015030e3d28014818340cc01c40bf8dae0a3205dc07b04c6027a02bc0bb00ae086a05dc2250416089a05cc2ef0d4d006601c80191a42136c0f840b380c6031a002c00523ad02c60028d56815f001471d40ab800a3842054c0051bc1029e0028e4c814700146f8409f800a385204dc0051c0d02660028e2c81270014709408f800a3812046c0051c01020e0028e3880f700147074079800a382203ac0051cb101be0028e1c80bb00146ff405b800a396a026c0051c55)) (q (ReplayFast.packedGroup 5 0x4c022803b0f06001c02680290cbe018a003c015000e2cfc020801317ea1e0c00f800b012600bc1458bb3005603b4600860b18460ffc606867b032d001e00980290126002c0098041008a00ec02e814d0222007c00580130f06005400b8c1d0076013425d805b0c7a1964003401f801a007c0b14017801600cc00b859701110106819801280672fd43cb828b184e183c5d94015802a004c0228783005b012418a802d00a90056009878300a201040e580530f1a005400584bb0c16010460f8bfd007e0034022867b0086028c604869b07fe021c1418bd1007607d402e803307ae1452029c00b00a2004c3c180410396182c3b2804517d22fc43c58bef17da12ec33d804301462fac36c83ff17b235d4489888d041d0106006801f8dd602da00ac78f0f1a183c60c4013803e024c00080a7002a024c00f80010076006c05680471ac6004c01bc7d5012a40e404d40158016005200fc00b0392087405680110126006c013804700ae067a00cc0ab0021004e0058783002607f400d80ad0392358c239851d0fb603140ba90590e4e07c42a880f70439004e0058076801f023c0f8400b8026006400585ab003e07f4332824b0b5a075c018819f00a602cc08b400b890a002c045822c8017002c242808a8017024c00585350a6214cc28d800d012201a4020814b020a003c01b81f0801f01a400f805f0cca0fb4237800e80830104034805f015a029c29a80030076146c227856703e211bc48f815700b9010600f86650e960102005c00d0122007c332848500b60194005816d0ad2010687e8040801701a402f84db090a016c0f8807b003e07f4332824b091600c408e800b0fba231c33c81d70ece03fc0cf4065803e199424284d30ac60a14020c03100d2017c3ab82590442191c33281d70082027c03c80650495007e0068485003e14bc2d180af012101a605584850141017e24280a100350106332874b090a33ac11681fd003e14bc02084f30149012604c80748067003402280971f960172016c09901510046024808f03e20124540819f090601f4879906700d6047403481c9027a11c40018523005a04a48d58010805b045c88e83ef015a0274016818100be00c4659863b10161f1c24a8437006607f40ab809480fb0874024c0450076023404b866f104a014200ec049040a01f4047807f20ce007203fc031040a083483381aa80fb493c024c04900fe0034040807d0416347c05b407d809201fc040800d00fa02da040c00d044a086404080b680ff012403f8c87001a02da03fc0bb041a01fc00680b7009102ee0248c7518ee02de022803b011a02c402e40a18b56022a017c02f0142) (q (ReplayFast.packedGroup 4 0x9c01b806c8003001c33280930002007c0188ceb015a08b4125801b008e029c0138d6308e61f743ea87d90fb61f2481c87ef20b2003c0f884810026102c40f91450012131426b8117022a4ac40ca8002801f024c00380010cca006c00f80ad0062092c01380470039001e00880670062003c053821d03fa00540038258803f002c0e440198016003401585af016e1a6c35484e70045001e00380190023004400d4019801600140e4851d0ade001c10e84710032075c12080ad049201640258d630fba1f544e1866d0dfe092c01a93911ee60fcc1f8872d0e4223f4445890b04261bd454f4007800a002c00c81f1045a075c05681c9066e018433280070e9a029c1258d6301061f7408b87c92562067a00ec1fd007a067a00cc005016a023a00bc0190035005600581c90e5e02b40978d630fba1f6c4e190590359004e0058007039211cc0568481228a207c2058117098a16ec0424009801607240568d630fb641642398021088600240fe851d02ea15440f884c50811001e04980010035001600980050cf60072002c0b30026001c00280150cf600e2002c017000e007c037801300a200fc01d8004803f004c003800d008a014401d808d00ba025c0278073267e043405880710172009200bc0290025005611f8010800f004c0228783005a) (ReplayFast.packedGroup 1 0x930002000c002400180320002002c00d016e0002001c0051a09000600b800b0002024c033803b039202b40538473008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32422 : (runProg 6 (evenMask 217) (s32422,get4 s32422 0) p32422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h52 h66 h68 h80 h85 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,Z7743,(R u1 Z5 1)⟩,⟨Z1066,Z4346,Z1066,Z1066⟩,⟨Z1733,(R Z5472 u100 100),Z1733,Z1733⟩,⟨(R u120 (R u116 Z2674 116) 120),(R (R (R Z7069 u16 16) u80 80) u85 85),(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩⟩,⟨⟨(R u8 Z309 8),Z3639,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u8 Z1207 8),Z4542,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1937 101),Z6070,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2900 120),Z7203,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z634,Z3837,Z634,Z634⟩,⟨(R u27 Z1400 27),Z5058,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2253 108),(R (R Z6344 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3105,(R (R Z7410 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z836 1),Z4158,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1539,Z5175,Z1539,Z1539⟩,⟨Z2415,Z6926,Z2415,Z2415⟩,⟨Z3263,Z7504,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1109,Z4396,Z1109,Z1109⟩,⟨(R Z1813 u100 100),Z5497,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u101 Z2738 101),Z7094,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3692,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4580 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1985 101),Z6146,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2933 121),Z7254,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z677,Z3875,Z677,Z677⟩,⟨Z1469,Z5082,Z1469,Z1469⟩,⟨(R u37 Z2284 37),(R Z6442 u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3166,(R (R Z7429 u16 16) u80 80),Z3166,Z3166⟩⟩,⟨⟨Z909,Z4199,Z909,Z909⟩,⟨(R u27 Z1558 27),Z5221,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6948,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3293,(R Z7567 u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3563,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1142 u85 85),Z4444,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1888 37),(R Z5549 u100 100),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2788,Z7122,Z2788,Z2788⟩⟩,⟨⟨Z497,Z3747,Z497,Z497⟩,⟨Z1353,Z4624,Z1353,Z1353⟩,⟨(R u57 Z2070 57),Z6256,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2951 57),Z7309,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z707,Z4052,Z707,Z707⟩,⟨Z1505,Z5103,Z1505,Z1505⟩,⟨Z2329,Z6540,Z2329,Z2329⟩,⟨Z3193,(R (R Z7450 u16 16) u80 80),Z3193,Z3193⟩⟩,⟨⟨(R u27 Z945 27),Z4236,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1596 91),Z5358,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2551,Z6979,Z2551,Z2551⟩,⟨Z3317,(R Z7609 u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3595,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1173,Z4502,Z1173,Z1173⟩,⟨Z1905,Z5796,Z1905,Z1905⟩,⟨Z2850,Z7177,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z555 91),Z3792,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1383 91),Z4682,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2157 108),(R (R Z6310 u16 16) u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2998,Z7352,Z2998,Z2998⟩⟩,⟨⟨(R Z749 u16 16),Z4124,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1521,Z5135,Z1521,Z1521⟩,⟨Z2374,Z6899,Z2374,Z2374⟩,⟨Z3209,(R (R Z7477 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z4292,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1654,Z5448,Z1654,Z1654⟩,⟨(R u116 Z2580 116),(R (R Z7038 u16 16) u80 80),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3382,Z7662,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,Z7771,(R u1 Z15 1)⟩,⟨Z1097,Z4360,Z1097,Z1097⟩,⟨(R (R Z1760 u66 66) u100 100),Z5478,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u120 (R u116 Z2684 116) 120),(R (R Z7073 u16 16) u80 80),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨(R Z349 u72 72),Z3645,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1215 8),Z4550,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1941 101),Z6094,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R u116 Z2904 116) 120),(R Z7226 u85 85),(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩⟩,⟨⟨Z642,Z3854,Z642,Z642⟩,⟨(R u27 Z1404 27),Z5065,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2261 108),Z6354,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3118 57),(R (R (R Z7414 u16 16) u80 80) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4166,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1543,Z5181,Z1543,Z1543⟩,⟨Z2430,(R (R Z6934 u16 16) u80 80),Z2430,Z2430⟩,⟨Z3268,Z7521,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3514,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,Z4410,Z1113,Z1113⟩,⟨Z1819,Z5508,Z1819,Z1819⟩,⟨Z2758,(R Z7101 u85 85),Z2758,Z2758⟩⟩,⟨⟨Z465,Z3710,Z465,Z465⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4590,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1995 101),Z6166,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2937 121),(R (R Z7293 u16 16) u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z681,Z3879,Z681,Z681⟩,⟨Z1483,Z5087,Z1483,Z1483⟩,⟨(R u37 Z2294 37),Z6462,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3173,(R (R Z7434 u16 16) u80 80),Z3173,Z3173⟩⟩,⟨⟨Z918,Z4210,Z918,Z918⟩,⟨(R u27 Z1565 27),Z5318,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2467 108),Z6958,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u120 Z3298 120),(R Z7573 u85 85),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3569,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1146 u85 85),Z4460,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1892 101),Z5557,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,Z7135,Z2797,Z2797⟩⟩,⟨⟨(R Z506 u66 66),Z3757,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1357,Z4644,Z1357,Z1357⟩,⟨Z2135,(R (R Z6295 u16 16) u80 80),Z2135,Z2135⟩,⟨(R u57 Z2955 57),(R Z7324 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z717,Z4078,Z717,Z717⟩,⟨Z1509,Z5109,Z1509,Z1509⟩,⟨Z2342,Z6608,Z2342,Z2342⟩,⟨Z3197,(R (R Z7455 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z970 91),Z4250,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1617,(R Z5421 u100 100),Z1617,Z1617⟩,⟨(R Z2562 u52 52),Z6991,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3326,(R Z7624 u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z259 8),Z3602,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1194,(R Z4514 u100 100),Z1194,Z1194⟩,⟨(R u37 Z1909 37),(R (R Z6041 u16 16) u80 80),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u120 Z2888 120),(R (R Z7188 u16 16) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3814,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1388 91),Z4690,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2170,(R (R Z6317 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7375,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z765,Z4134,Z765,Z765⟩,⟨Z1527,(R Z5150 u100 100),Z1527,Z1527⟩,⟨Z2379,Z6903,Z2379,Z2379⟩,⟨Z3232,(R (R Z7482 u16 16) u80 80),Z3232,Z3232⟩⟩,⟨⟨(R u68 Z1027 68),Z4312,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z1658 u80 80),(R Z5454 u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2584,Z7047,Z2584,Z2584⟩,⟨Z3394,Z7676,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7789,(R u65 Z24 65)⟩,⟨Z1101,Z4376,Z1101,Z1101⟩,⟨Z1765,Z5485,Z1765,Z1765⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z7079 u16 16) u80 80),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u8 Z357 8),Z3663,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1232,(R Z4558 u100 100),Z1232,Z1232⟩,⟨(R u37 Z1961 37),(R (R Z6110 u16 16) u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2916 57),Z7232,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z648,Z3861,Z648,Z648⟩,⟨(R u91 Z1424 91),Z5071,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6372,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 Z3138 121),(R (R (R Z7420 u16 16) u80 80) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z894,Z4178,Z894,Z894⟩,⟨Z1547,Z5192,Z1547,Z1547⟩,⟨Z2434,(R (R Z6938 u16 16) u80 80),Z2434,Z2434⟩,⟨Z3276,Z7528,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1133,Z4424,Z1133,Z1133⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z5521,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨(R Z2774 u56 56),Z7108,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z478,Z3716,Z478,Z478⟩,⟨Z1327,Z4598,Z1327,Z1327⟩,⟨(R u101 Z1999 101),Z6196,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2943 121),(R (R Z7297 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z691,Z3883,Z691,Z691⟩,⟨Z1496,Z5091,Z1496,Z1496⟩,⟨(R u101 Z2307 101),Z6476,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3179,(R (R Z7439 u16 16) u80 80),Z3179,Z3179⟩⟩,⟨⟨Z927,Z4218,Z927,Z927⟩,⟨(R u27 Z1572 27),Z5325,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2485 u80 80),(R Z6963 u85 85),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3303,(R Z7585 u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),Z3575,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100)⟩,⟨Z1152,Z4472,Z1152,Z1152⟩,⟨(R u101 Z1896 101),Z5574,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2827 u56 56),Z7160,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3764,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1365 27),Z4656,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2140 u44 44),(R (R Z6301 u16 16) u80 80),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2975 121),Z7335,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4096,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1513,Z5114,Z1513,Z1513⟩,⟨Z2351,Z6670,Z2351,Z2351⟩,⟨Z3201,(R (R Z7460 u16 16) u80 80),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z980 91),Z4264,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1629 u16 16),Z5428,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u116 Z2568 116),Z7001,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3339,Z7643,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3615,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R Z1198 u85 85),Z4522,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1913 37),Z6046,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 (R u116 Z2892 116) 120),(R (R Z7192 u16 16) u80 80),(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3820,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1392 91),Z4706,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2195 u44 44),(R (R Z6325 u16 16) u80 80),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7400 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4142,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1531,Z5162,Z1531,Z1531⟩,⟨Z2385,Z6909,Z2385,Z2385⟩,⟨Z3237,(R Z7489 u85 85),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z1032 68),Z4326,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5461,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2594,Z7056,Z2594,Z2594⟩,⟨Z3417,Z7688,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R Z4384 u100 100),Z1105,Z1105⟩,⟨Z1782,Z5491,Z1782,Z1782⟩,⟨(R u37 Z2720 37),Z7086,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z406,Z3670,Z406,Z406⟩,⟨(R u120 Z1240 120),(R Z4568 u100 100),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u37 Z1971 37),(R Z6118 u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2929 57),Z7238,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z669,Z3866,Z669,Z669⟩,⟨(R u91 Z1428 91),Z5076,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6410 u85 85),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 Z3150 121),(R (R Z7424 u16 16) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z903,Z4188,Z903,Z903⟩,⟨Z1551,Z5214,Z1551,Z1551⟩,⟨Z2443,(R (R Z6944 u16 16) u80 80),Z2443,Z2443⟩,⟨(R Z3285 u56 56),Z7544,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,Z4434,Z1138,Z1138⟩,⟨(R u37 Z1881 37),(R Z5532 u100 100),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2778,Z7113,Z2778,Z2778⟩⟩,⟨⟨Z484,Z3742,Z484,Z484⟩,⟨Z1347,Z4612,Z1347,Z1347⟩,⟨(R Z2032 u56 56),(R (R Z6234 u16 16) u80 80),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u57 Z2947 57),(R (R Z7302 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z703,Z3930,Z703,Z703⟩,⟨Z1501,Z5096,Z1501,Z1501⟩,⟨(R u101 Z2316 101),Z6493,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3186,(R (R Z7444 u16 16) u80 80),Z3186,Z3186⟩⟩,⟨⟨(R Z934 u66 66),Z4228,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u91 Z1586 91),Z5333,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,Z6972,Z2537,Z2537⟩,⟨(R u120 Z3307 120),(R Z7595 u85 85),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3589,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1160,Z4486,Z1160,Z1160⟩,⟨(R u101 Z1901 101),(R Z5598 u100 100),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2836 120),Z7170,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3783,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),Z4670,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2147 108),(R (R Z6305 u16 16) u80 80),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2979 121),Z7341,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z737,Z4116,Z737,Z737⟩,⟨Z1517,(R Z5128 u100 100),Z1517,Z1517⟩,⟨Z2355,Z6889,Z2355,Z2355⟩,⟨Z3205,(R (R Z7466 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R Z1011 u52 52),Z4280,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1634,Z5432,Z1634,Z1634⟩,⟨Z2574,Z7026,Z2574,Z2574⟩,⟨Z3375,Z7652,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z300,Z3632,Z300,Z300⟩,⟨Z1202,Z4530,Z1202,Z1202⟩,⟨(R u101 Z1933 101),Z6054,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 (R u116 Z2896 116) 120),(R (R Z7197 u16 16) u80 80),(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨Z618,Z3825,Z618,Z618⟩,⟨(R u27 Z1396 27),Z4728,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2205 108),(R (R Z6332 u16 16) u80 80),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7405 u16 16) u80 80),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4150 u100 100),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1535,Z5169,Z1535,Z1535⟩,⟨Z2398,Z6920,Z2398,Z2398⟩,⟨Z3258,(R Z7498 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z1047,Z4336,Z1047,Z1047⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5466 u100 100),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2618 u52 52),Z7065,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3433,Z7733,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,Z7745,(R u1 Z6 1)⟩,⟨Z1067,Z4348,Z1067,Z1067⟩,⟨Z1734,Z5473,Z1734,Z1734⟩,⟨(R u116 Z2677 116),(R (R Z7070 u16 16) u80 80),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z326,Z3641,Z326,Z326⟩,⟨(R u8 Z1209 8),Z4544,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1938 101),Z6072,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2901 120),Z7204,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z637,Z3839,Z637,Z637⟩,⟨(R u27 Z1401 27),Z5059,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2255 108),(R (R Z6346 u16 16) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3106 57),(R (R (R Z7411 u16 16) u80 80) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u1 Z840 1),Z4160,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1540,Z5176,Z1540,Z1540⟩,⟨Z2418,Z6931,Z2418,Z2418⟩,⟨Z3264,Z7509,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3509,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,Z4398,Z1110,Z1110⟩,⟨(R Z1814 u100 100),Z5498,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u101 Z2740 101),(R Z7095 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3694,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4584 u100 100),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1986 101),Z6150,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2934 121),Z7266,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z678,Z3876,Z678,Z678⟩,⟨Z1470,Z5083,Z1470,Z1470⟩,⟨(R u37 Z2285 37),Z6454,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3167,(R (R Z7431 u16 16) u80 80),Z3167,Z3167⟩⟩,⟨⟨Z910,Z4200,Z910,Z910⟩,⟨(R u27 Z1559 27),Z5224,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2462 108),Z6949,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3294,(R Z7568 u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u85 85),Z4446,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1889 101),Z5552,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2790 120),Z7127,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z498,Z3749,Z498,Z498⟩,⟨Z1354,Z4626,Z1354,Z1354⟩,⟨Z2112,Z6291,Z2112,Z2112⟩,⟨(R u57 Z2952 57),Z7310,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z714,Z4060,Z714,Z714⟩,⟨Z1506,Z5106,Z1506,Z1506⟩,⟨Z2330,Z6546,Z2330,Z2330⟩,⟨Z3194,(R (R Z7451 u16 16) u80 80),Z3194,Z3194⟩⟩,⟨⟨(R u27 Z954 27),Z4242,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1597 91),Z5383,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2558,Z6980,Z2558,Z2558⟩,⟨Z3321,(R Z7610 u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3596,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1180,Z4504,Z1180,Z1180⟩,⟨(R u37 Z1906 37),Z5805,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2858,Z7178,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z557 91),Z3810,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1384 91),Z4684,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2158 108),(R (R Z6312 u16 16) u80 80),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7356,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z761,Z4128,Z761,Z761⟩,⟨Z1524,Z5136,Z1524,Z1524⟩,⟨Z2376,Z6900,Z2376,Z2376⟩,⟨Z3210,(R (R Z7478 u16 16) u80 80),Z3210,Z3210⟩⟩,⟨⟨(R u68 Z1018 68),Z4296,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1655 u80 80),Z5451,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2581 116),Z7041,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3384,Z7664,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3447,Z7773,(R u1 Z16 1)⟩,⟨Z1098,Z4364,Z1098,Z1098⟩,⟨(R (R Z1761 u66 66) u100 100),Z5479,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u120 (R u116 Z2686 116) 120),(R (R Z7074 u16 16) u80 80),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨(R Z350 u72 72),Z3652,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u8 Z1218 8),Z4552,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1958,Z6098,Z1958,Z1958⟩,⟨(R u120 Z2905 120),Z7228,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z643,Z3858,Z643,Z643⟩,⟨(R u91 Z1421 91),Z5066,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2262 108),Z6362,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z7415 u16 16) u80 80) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4168,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1544,Z5182,Z1544,Z1544⟩,⟨Z2431,(R (R Z6935 u16 16) u80 80),Z2431,Z2431⟩,⟨Z3270,Z7522,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3515,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z4412,Z1114,Z1114⟩,⟨(R (R Z1839 u44 44) u52 52),Z5510,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2770,(R Z7104 u85 85),Z2770,Z2770⟩⟩,⟨⟨Z471,Z3712,Z471,Z471⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4592,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1996 101),(R (R Z6174 u16 16) u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2939 121),(R (R (R Z7294 u16 16) u80 80) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z688,Z3880,Z688,Z688⟩,⟨Z1489,Z5088,Z1489,Z1489⟩,⟨(R u37 Z2296 37),Z6464,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3174,(R (R Z7435 u16 16) u80 80),Z3174,Z3174⟩⟩,⟨⟨Z920,Z4212,Z920,Z920⟩,⟨(R u27 Z1566 27),Z5319,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2472 108),(R Z6959 u85 85),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u120 Z3299 120),(R Z7575 u85 85),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3570,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1147,Z4464,Z1147,Z1147⟩,⟨(R u101 Z1893 101),Z5558,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2804,Z7142,Z2804,Z2804⟩⟩,⟨⟨(R Z507 u66 66),Z3759,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1358,Z4646,Z1358,Z1358⟩,⟨Z2137,(R (R Z6296 u16 16) u80 80),Z2137,Z2137⟩,⟨(R u57 Z2956 57),(R Z7330 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z718 u80 80),Z4080,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1510,Z5110,Z1510,Z1510⟩,⟨Z2345,Z6618,Z2345,Z2345⟩,⟨Z3198,(R (R Z7456 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z971 91),Z4252,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,Z5422,Z1621,Z1621⟩,⟨(R Z2564 u52 52),Z6993,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3327,(R Z7631 u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3604,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1195 u85 85),(R Z4516 u100 100),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1910 37),(R (R Z6042 u16 16) u80 80),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 Z2889 120),(R (R (R Z7189 u16 16) u80 80) u85 85),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3816,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1389 91),Z4692,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2191 u44 44),(R (R Z6318 u16 16) u80 80),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7396,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z766,Z4136,Z766,Z766⟩,⟨Z1528,(R Z5155 u100 100),Z1528,Z1528⟩,⟨Z2380,Z6905,Z2380,Z2380⟩,⟨Z3233,(R (R Z7486 u16 16) u80 80),Z3233,Z3233⟩⟩,⟨⟨(R u116 Z1028 116),Z4316,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1659,Z5455,Z1659,Z1659⟩,⟨Z2585,(R (R Z7053 u16 16) u80 80),Z2585,Z2585⟩,⟨Z3412,Z7679,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,Z7810,(R u65 Z25 65)⟩,⟨Z1102,Z4378,Z1102,Z1102⟩,⟨Z1771,Z5486,Z1771,Z1771⟩,⟨(R u37 Z2703 37),(R (R Z7080 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u8 Z363 8),Z3665,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u120 Z1234 120),(R Z4560 u100 100),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z1962 37),(R (R Z6111 u16 16) u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2917 57),Z7233,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z665,Z3862,Z665,Z665⟩,⟨(R u91 Z1425 91),Z5072,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2272 108),Z6390,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3143 121),(R (R (R Z7421 u16 16) u80 80) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z896,Z4180,Z896,Z896⟩,⟨Z1548,Z5193,Z1548,Z1548⟩,⟨Z2435,(R (R Z6940 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3277,Z7529,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z88,Z3522,Z88,Z88⟩,⟨Z1135,Z4426,Z1135,Z1135⟩,⟨(R u37 Z1875 37),Z5523,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2775 u56 56),Z7109,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z480,Z3719,Z480,Z480⟩,⟨Z1329,Z4600,Z1329,Z1329⟩,⟨(R u101 Z2000 101),Z6202,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2944 121),(R (R Z7298 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z694 u16 16),Z3885,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1498 u85 85),(R Z5092 u100 100),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2310 101),Z6482,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3180,(R (R Z7441 u16 16) u80 80),Z3180,Z3180⟩⟩,⟨⟨(R Z930 u66 66),Z4220,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u91 Z1580 91),Z5326,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2490 57),(R Z6968 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3304 120),(R Z7587 u85 85),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),Z3577,(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨Z1154,(R Z4476 u100 100),Z1154,Z1154⟩,⟨(R u101 Z1897 101),Z5575,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2829 u56 56),Z7161,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3775,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1374 27),Z4662,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2143 u44 44),(R (R Z6302 u16 16) u80 80),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2976 121),Z7337,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z722,Z4098,Z722,Z722⟩,⟨Z1514,Z5115,Z1514,Z1514⟩,⟨Z2352,Z6884,Z2352,Z2352⟩,⟨Z3202,(R (R Z7462 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z985,Z4268,Z985,Z985⟩,⟨(R Z1630 u16 16),Z5429,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u116 Z2570 116),Z7010,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3341,Z7644,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3616,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1199,Z4524,Z1199,Z1199⟩,⟨(R u37 Z1914 37),Z6048,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2893 120),(R (R Z7193 u16 16) u80 80),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z605 68),Z3821,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1393 91),Z4708,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2197 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3052,(R (R Z7401 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨(R Z772 u80 80),Z4144,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1532,Z5163,Z1532,Z1532⟩,⟨Z2388,Z6911,Z2388,Z2388⟩,⟨Z3245,(R Z7490 u85 85),Z3245,Z3245⟩⟩,⟨⟨(R u116 (R u68 Z1034 68) 116),Z4328,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5462,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2606,Z7057,Z2606,Z2606⟩,⟨Z3418,Z7691,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,Z4388,Z1106,Z1106⟩,⟨Z1787,Z5492,Z1787,Z1787⟩,⟨(R u101 Z2729 101),Z7089,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u1 Z408 1),Z3689,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 Z1242 120),(R Z4572 u100 100),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z1972 37),Z6122,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),Z7242,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z670,Z3868,Z670,Z670⟩,⟨Z1447,Z5079,Z1447,Z1447⟩,⟨Z2276,(R Z6418 u85 85),Z2276,Z2276⟩,⟨Z3155,(R (R Z7425 u16 16) u80 80),Z3155,Z3155⟩⟩,⟨⟨Z904,Z4192,Z904,Z904⟩,⟨Z1552,Z5215,Z1552,Z1552⟩,⟨Z2449,(R (R Z6945 u16 16) u80 80),Z2449,Z2449⟩,⟨(R Z3288 u56 56),Z7545,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3540,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1139,Z4436,Z1139,Z1139⟩,⟨(R u37 Z1882 37),Z5539,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2779 u56 56),Z7115,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z485,Z3743,Z485,Z485⟩,⟨Z1350,Z4616,Z1350,Z1350⟩,⟨(R u120 Z2051 120),(R (R Z6235 u16 16) u80 80),(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R u57 Z2948 57),(R (R Z7304 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z704,Z3950,Z704,Z704⟩,⟨Z1502,Z5099,Z1502,Z1502⟩,⟨(R u101 Z2317 101),Z6495,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3187,(R (R Z7445 u16 16) u80 80),Z3187,Z3187⟩⟩,⟨⟨(R Z935 u66 66),Z4230,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u91 Z1590 91),Z5337,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z6974,Z2541,Z2541⟩,⟨(R u120 Z3308 120),(R Z7597 u85 85),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3591,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1162,Z4488,Z1162,Z1162⟩,⟨(R u101 Z1902 101),Z5599,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2837 120),Z7171,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3784,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),Z4672,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2154 108),(R (R Z6306 u16 16) u80 80),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2980 121),Z7343,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z4118,Z739,Z739⟩,⟨Z1518,Z5129,Z1518,Z1518⟩,⟨Z2367,Z6891,Z2367,Z2367⟩,⟨Z3206,(R (R Z7467 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z4284,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1636,Z5443,Z1636,Z1636⟩,⟨Z2577,Z7029,Z2577,Z2577⟩,⟨Z3376,Z7654,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3633,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1203,Z4532,Z1203,Z1203⟩,⟨(R u101 Z1934 101),Z6056,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 (R u116 Z2897 116) 120),(R (R Z7199 u16 16) u80 80),(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨Z621,Z3830,Z621,Z621⟩,⟨(R u27 Z1397 27),Z4732,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2222,(R (R Z6338 u16 16) u80 80),Z2222,Z2222⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7406 u16 16) u80 80),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z776,(R Z4152 u100 100),Z776,Z776⟩,⟨Z1536,Z5171,Z1536,Z1536⟩,⟨Z2401,Z6921,Z2401,Z2401⟩,⟨Z3259,(R Z7500 u85 85),Z3259,Z3259⟩⟩,⟨⟨Z1051,Z4340,Z1051,Z1051⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5467 u100 100),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2626 116),Z7066,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3434,Z7735,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3443,Z7756,(R u1 Z10 1)⟩,⟨Z1095,Z4352,Z1095,Z1095⟩,⟨Z1735,Z5474,Z1735,Z1735⟩,⟨(R u120 (R u116 Z2678 116) 120),(R (R Z7071 u16 16) u80 80),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3642,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1212,Z4546,Z1212,Z1212⟩,⟨(R u101 Z1939 101),Z6090,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 (R u116 Z2902 116) 120),Z7205,(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨Z639,Z3840,Z639,Z639⟩,⟨(R u27 Z1402 27),(R Z5063 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2256 108),(R (R Z6348 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),(R (R (R Z7412 u16 16) u80 80) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u1 Z842 1),Z4162,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1541,Z5177,Z1541,Z1541⟩,⟨Z2427,(R (R Z6932 u16 16) u80 80),Z2427,Z2427⟩,⟨Z3265,Z7512,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3510,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1111,Z4400,Z1111,Z1111⟩,⟨(R Z1815 u100 100),Z5506,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2748 u85 85),(R Z7097 u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z455,Z3707,Z455,Z455⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4586 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1987 101),Z6158,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2935 121),Z7267,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z679,Z3877,Z679,Z679⟩,⟨Z1473,Z5085,Z1473,Z1473⟩,⟨(R u37 Z2290 37),Z6456,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3169,(R (R Z7432 u16 16) u80 80),Z3169,Z3169⟩⟩,⟨⟨Z911,Z4204,Z911,Z911⟩,⟨(R u27 Z1560 27),Z5313,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2463,Z6951,Z2463,Z2463⟩,⟨(R u120 Z3295 120),(R Z7570 u85 85),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u85 85),Z4448,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1890 101),Z5553,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2792 120),Z7129,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z501,Z3752,Z501,Z501⟩,⟨Z1355,Z4628,Z1355,Z1355⟩,⟨Z2117,(R (R Z6293 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u57 Z2953 57),Z7319,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z715,Z4064,Z715,Z715⟩,⟨Z1507,Z5107,Z1507,Z1507⟩,⟨Z2339,Z6564,Z2339,Z2339⟩,⟨Z3195,(R (R Z7452 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z964 91),Z4244,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1598 91),Z5388,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2560,Z6982,Z2560,Z2560⟩,⟨Z3323,(R Z7611 u85 85),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3598,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1184,Z4508,Z1184,Z1184⟩,⟨(R u37 Z1907 37),Z5829,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u120 (R u116 Z2886 116) 120),Z7180,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨Z565,Z3811,Z565,Z565⟩,⟨(R u91 Z1385 91),Z4686,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2162,(R (R Z6314 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7371,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z763,Z4130,Z763,Z763⟩,⟨Z1525,Z5137,Z1525,Z1525⟩,⟨Z2377,Z6901,Z2377,Z2377⟩,⟨Z3211,(R (R Z7480 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z1021 68),Z4304,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1656 u80 80),Z5452,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 Z2582 116),Z7042,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3388,Z7665,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3449,Z7774,(R u1 Z17 1)⟩,⟨Z1099,Z4368,Z1099,Z1099⟩,⟨(R (R Z1762 u66 66) u100 100),Z5480,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u116 Z2688 116),(R (R Z7076 u16 16) u80 80),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z352,Z3656,Z352,Z352⟩,⟨(R Z1223 u56 56),(R Z4554 u100 100),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z1959 37),Z6099,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2909 120),Z7229,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z645,Z3859,Z645,Z645⟩,⟨(R u91 Z1422 91),Z5067,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2265 108),Z6364,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3136 121),(R (R (R Z7417 u16 16) u80 80) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z883,Z4170,Z883,Z883⟩,⟨Z1545,Z5190,Z1545,Z1545⟩,⟨Z2432,(R (R Z6936 u16 16) u80 80),Z2432,Z2432⟩,⟨Z3271,Z7523,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1115,Z4416,Z1115,Z1115⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),Z5512,(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨Z2771,(R Z7105 u85 85),Z2771,Z2771⟩⟩,⟨⟨Z472,Z3713,Z472,Z472⟩,⟨Z1307,Z4594,Z1307,Z1307⟩,⟨(R u101 Z1997 101),(R (R Z6176 u16 16) u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2940 121),(R (R Z7295 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z689,Z3881,Z689,Z689⟩,⟨(R Z1494 u85 85),Z5089,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2299,Z6470,Z2299,Z2299⟩,⟨Z3175,(R (R Z7436 u16 16) u80 80),Z3175,Z3175⟩⟩,⟨⟨Z922,(R Z4214 u100 100),Z922,Z922⟩,⟨(R u27 Z1570 27),Z5320,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2473 108),(R Z6960 u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3300,(R Z7576 u85 85),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3572,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1148,Z4468,Z1148,Z1148⟩,⟨(R u101 Z1894 101),Z5569,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,Z7143,Z2806,Z2806⟩⟩,⟨⟨(R Z509 u66 66),Z3762,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1363 27),Z4650,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2138 u44 44),(R (R (R Z6298 u16 16) u80 80) u85 85),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2973 121),(R Z7331 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4084 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1511,Z5112,Z1511,Z1511⟩,⟨Z2348,Z6620,Z2348,Z2348⟩,⟨Z3199,(R (R Z7458 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z973 91),Z4256,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1627 u16 16),Z5424,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2565 u52 52),Z6995,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3331,Z7633,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z272,Z3613,Z272,Z272⟩,⟨(R Z1196 u85 85),Z4518,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1911 37),(R (R Z6043 u16 16) u80 80),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 (R u116 Z2890 116) 120),(R (R Z7190 u16 16) u80 80),(R u120 (R u116 Z2890 116) 120),(R u120 (R u116 Z2890 116) 120)⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z3817,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1390 91),Z4700,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2193 u44 44),(R (R Z6319 u16 16) u80 80),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7398 u16 16) u80 80) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z768,Z4138,Z768,Z768⟩,⟨Z1529,Z5158,Z1529,Z1529⟩,⟨Z2381,Z6906,Z2381,Z2381⟩,⟨Z3234,(R (R Z7487 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨(R u68 Z1029 68),Z4320,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5457,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2586,Z7054,Z2586,Z2586⟩,⟨Z3413,Z7680,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7815,(R u65 Z26 65)⟩,⟨Z1103,Z4380,Z1103,Z1103⟩,⟨Z1773,Z5487,Z1773,Z1773⟩,⟨(R u37 Z2710 37),(R (R Z7081 u16 16) u80 80),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u8 Z369 8),Z3666,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u120 Z1236 120),(R Z4562 u100 100),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z1969 37),(R (R Z6112 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2918 57),Z7235,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z666,Z3863,Z666,Z666⟩,⟨(R u91 Z1426 91),Z5073,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6402 u85 85),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 Z3144 121),(R (R (R Z7422 u16 16) u80 80) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z898,Z4184,Z898,Z898⟩,⟨Z1549,Z5194,Z1549,Z1549⟩,⟨Z2437,(R (R Z6941 u16 16) u80 80),Z2437,Z2437⟩,⟨Z3280,Z7531,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3524,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1136,Z4428,Z1136,Z1136⟩,⟨(R u37 Z1876 37),Z5526,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2776 u56 56),Z7110,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z481,Z3722,Z481,Z481⟩,⟨Z1330,Z4604,Z1330,Z1330⟩,⟨Z2011,Z6204,Z2011,Z2011⟩,⟨(R u121 Z2945 121),(R (R Z7299 u16 16) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z695 u16 16),Z3886,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1499 u85 85),Z5093,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2311 101),Z6484,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3181,(R (R Z7442 u16 16) u80 80),Z3181,Z3181⟩⟩,⟨⟨(R Z932 u66 66),Z4222,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u91 Z1584 91),Z5327,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2516 121),(R Z6970 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3305 120),(R Z7589 u85 85),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),Z3578,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100)⟩,⟨Z1155,Z4480,Z1155,Z1155⟩,⟨(R u101 Z1898 101),Z5576,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2830 u56 56),Z7162,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z528 27),Z3776,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1377 27),Z4664,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2144 108),(R (R Z6303 u16 16) u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2977 121),Z7338,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4100,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1515,Z5116,Z1515,Z1515⟩,⟨Z2353,Z6885,Z2353,Z2353⟩,⟨Z3203,(R (R Z7463 u16 16) u80 80),Z3203,Z3203⟩⟩,⟨⟨Z989,Z4272,Z989,Z989⟩,⟨(R Z1631 u16 16),Z5430,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u116 Z2571 116),Z7013,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3372,Z7646,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3619,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R Z1200 u85 85),Z4526,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1915 37),(R Z6050 u85 85),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2894 120),(R (R Z7194 u16 16) u80 80),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3823,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1394,Z4724,Z1394,Z1394⟩,⟨(R u108 Z2201 108),(R (R Z6328 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7402 u16 16) u80 80),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z773 u80 80),Z4146,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1533,Z5164,Z1533,Z1533⟩,⟨Z2389,Z6916,Z2389,Z2389⟩,⟨Z3247,(R Z7491 u85 85),Z3247,Z3247⟩⟩,⟨⟨(R u116 (R u68 Z1035 68) 116),(R Z4332 u100 100),(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5463,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2615 u52 52),Z7060,(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3420,Z7696,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z4392,Z1107,Z1107⟩,⟨Z1788,Z5493,Z1788,Z1788⟩,⟨(R u101 Z2732 101),Z7092,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3690,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 Z1245 120),(R Z4578 u100 100),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u37 Z1973 37),Z6130,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),Z7248,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z671,Z3873,Z671,Z671⟩,⟨Z1455,Z5080,Z1455,Z1455⟩,⟨(R u37 Z2278 37),(R Z6420 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3158,(R (R Z7426 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z906,Z4196,Z906,Z906⟩,⟨Z1553,Z5219,Z1553,Z1553⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6946 u85 85),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3291,Z7554,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3545,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1140,Z4440,Z1140,Z1140⟩,⟨(R u37 Z1883 37),Z5540,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2781 120),Z7116,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z486,Z3745,Z486,Z486⟩,⟨Z1351,Z4618,Z1351,Z1351⟩,⟨(R (R Z2059 u72 72) u100 100),(R (R Z6236 u16 16) u80 80),(R (R Z2059 u72 72) u100 100),(R (R Z2059 u72 72) u100 100)⟩,⟨(R u57 Z2949 57),(R (R Z7305 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z705,Z3951,Z705,Z705⟩,⟨Z1503,Z5100,Z1503,Z1503⟩,⟨(R u101 Z2320 101),Z6536,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3188,(R (R Z7447 u16 16) u80 80),Z3188,Z3188⟩⟩,⟨⟨Z936,Z4232,Z936,Z936⟩,⟨(R u91 Z1591 91),Z5338,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2547,Z6976,Z2547,Z2547⟩,⟨(R u120 Z3310 120),(R Z7600 u85 85),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3593,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1164,Z4490,Z1164,Z1164⟩,⟨(R u101 Z1903 101),Z5606,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2839 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3786,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),Z4674,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2155 108),(R (R Z6307 u16 16) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2981 121),Z7347,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z745 u16 16),Z4120,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1519,Z5131,Z1519,Z1519⟩,⟨Z2368,Z6896,Z2368,Z2368⟩,⟨Z3207,(R (R Z7474 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4288,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1647,(R Z5444 u100 100),Z1647,Z1647⟩,⟨(R u116 Z2578 116),Z7035,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3378,Z7657,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3635,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u8 Z1204 8),Z4534,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1935 101),Z6062,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u120 (R u116 Z2898 116) 120),(R (R Z7200 u16 16) u80 80),(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩⟩,⟨⟨Z628,Z3833,Z628,Z628⟩,⟨(R u27 Z1398 27),Z4988,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2250 108),(R (R Z6340 u16 16) u80 80),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7408 u16 16) u80 80),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z830,Z4154,Z830,Z830⟩,⟨Z1537,Z5172,Z1537,Z1537⟩,⟨Z2406,Z6922,Z2406,Z2406⟩,⟨Z3260,Z7502,Z3260,Z3260⟩⟩,⟨⟨Z1063,Z4342,Z1063,Z1063⟩,⟨Z1712,(R Z5470 u100 100),Z1712,Z1712⟩,⟨(R u116 Z2630 116),Z7067,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3436,Z7738,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3445,Z7762,(R u1 Z11 1)⟩,⟨Z1096,Z4358,Z1096,Z1096⟩,⟨Z1737,Z5475,Z1737,Z1737⟩,⟨(R u120 (R u116 Z2680 116) 120),(R (R Z7072 u16 16) u80 80),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R Z348 u72 72),Z3644,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1213 8),Z4548,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1940 101),Z6092,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 (R u116 Z2903 116) 120),Z7207,(R u120 (R u116 Z2903 116) 120),(R u120 (R u116 Z2903 116) 120)⟩⟩,⟨⟨Z640,Z3841,Z640,Z640⟩,⟨(R u27 Z1403 27),Z5064,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2259 108),(R Z6350 u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3117 57),(R (R (R Z7413 u16 16) u80 80) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u1 Z849 1),Z4164,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1542,Z5180,Z1542,Z1542⟩,⟨Z2429,(R (R (R Z6933 u16 16) u80 80) u85 85),Z2429,Z2429⟩,⟨Z3267,Z7519,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,Z4404,Z1112,Z1112⟩,⟨Z1817,Z5507,Z1817,Z1817⟩,⟨Z2753,(R Z7098 u85 85),Z2753,Z2753⟩⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4588 u100 100),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1988 101),Z6162,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2936 121),Z7270,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z680,Z3878,Z680,Z680⟩,⟨Z1476,Z5086,Z1476,Z1476⟩,⟨(R u37 Z2291 37),Z6458,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3172,(R (R Z7433 u16 16) u80 80),Z3172,Z3172⟩⟩,⟨⟨Z914,Z4208,Z914,Z914⟩,⟨(R u27 Z1564 27),Z5315,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2466 108),Z6956,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3297,(R Z7572 u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u85 85),Z4458,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1891 101),Z5556,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2794 120),Z7131,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,⟨Z1356,Z4640,Z1356,Z1356⟩,⟨Z2126,(R (R Z6294 u16 16) u80 80),Z2126,Z2126⟩,⟨(R u57 Z2954 57),(R Z7323 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z716,Z4072,Z716,Z716⟩,⟨Z1508,Z5108,Z1508,Z1508⟩,⟨Z2341,Z6606,Z2341,Z2341⟩,⟨Z3196,(R (R Z7453 u16 16) u80 80),Z3196,Z3196⟩⟩,⟨⟨(R u91 Z967 91),Z4248,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1606,Z5401,Z1606,Z1606⟩,⟨Z2561,Z6986,Z2561,Z2561⟩,⟨Z3325,(R Z7620 u85 85),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z247,Z3601,Z247,Z247⟩,⟨Z1193,Z4512,Z1193,Z1193⟩,⟨(R u37 Z1908 37),Z5841,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u120 Z2887 120),Z7182,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z3813,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1387 91),Z4688,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2168,(R (R Z6316 u16 16) u80 80),Z2168,Z2168⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7372,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z764,Z4132,Z764,Z764⟩,⟨Z1526,(R Z5148 u100 100),Z1526,Z1526⟩,⟨Z2378,(R (R Z6902 u16 16) u80 80),Z2378,Z2378⟩,⟨Z3219,(R (R Z7481 u16 16) u80 80),Z3219,Z3219⟩⟩,⟨⟨(R u116 (R u68 Z1025 68) 116),Z4308,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R Z1657 u80 80),Z5453,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 Z2583 116),Z7045,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3390,Z7675,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7775,(R u1 Z18 1)⟩,⟨Z1100,Z4372,Z1100,Z1100⟩,⟨(R Z1763 u66 66),Z5481,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u120 (R u116 Z2691 116) 120),(R (R Z7077 u16 16) u80 80),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u8 Z356 8),Z3661,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u120 Z1231 120),(R Z4556 u100 100),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u37 Z1960 37),(R (R Z6109 u16 16) u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2915 57),Z7230,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z647,Z3860,Z647,Z647⟩,⟨(R u91 Z1423 91),Z5070,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2268 108),Z6370,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3137 121),(R (R (R Z7418 u16 16) u80 80) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z892,Z4172,Z892,Z892⟩,⟨Z1546,Z5191,Z1546,Z1546⟩,⟨Z2433,(R (R Z6937 u16 16) u80 80),Z2433,Z2433⟩,⟨Z3274,Z7525,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1132,Z4420,Z1132,Z1132⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),Z5515,(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨Z2772,(R Z7106 u85 85),Z2772,Z2772⟩⟩,⟨⟨Z475,Z3715,Z475,Z475⟩,⟨Z1324,Z4596,Z1324,Z1324⟩,⟨(R u101 Z1998 101),Z6194,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2941 121),(R (R Z7296 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z690,Z3882,Z690,Z690⟩,⟨(R Z1495 u85 85),Z5090,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2304 101),Z6474,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3178,(R (R Z7438 u16 16) u80 80),Z3178,Z3178⟩⟩,⟨⟨Z924,(R Z4216 u100 100),Z924,Z924⟩,⟨(R u27 Z1571 27),Z5324,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2478 108),(R Z6961 u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u120 Z3301 120),(R Z7578 u85 85),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),Z3574,(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100)⟩,⟨Z1151,Z4470,Z1151,Z1151⟩,⟨(R u101 Z1895 101),Z5570,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,Z7149,Z2824,Z2824⟩⟩,⟨⟨(R Z510 u66 66),Z3763,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u27 Z1364 27),Z4652,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2139 u44 44),(R (R (R Z6300 u16 16) u80 80) u85 85),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2974 121),Z7333,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4088,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1512,Z5113,Z1512,Z1512⟩,⟨Z2350,Z6662,Z2350,Z2350⟩,⟨Z3200,(R (R Z7459 u16 16) u80 80),Z3200,Z3200⟩⟩,⟨⟨(R u91 Z977 91),Z4260,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1628,Z5425,Z1628,Z1628⟩,⟨(R Z2567 u52 52),Z6999,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3337,Z7640,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z293,Z3614,Z293,Z293⟩,⟨(R Z1197 u85 85),Z4520,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1912 37),(R (R Z6044 u16 16) u80 80),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u120 (R u116 Z2891 116) 120),(R (R Z7191 u16 16) u80 80),(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z3818,(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1391 91),Z4704,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2194 u44 44),(R (R Z6320 u16 16) u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7399 u16 16) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z770,Z4140,Z770,Z770⟩,⟨Z1530,Z5159,Z1530,Z1530⟩,⟨Z2382,Z6907,Z2382,Z2382⟩,⟨Z3236,(R (R Z7488 u16 16) u80 80),Z3236,Z3236⟩⟩,⟨⟨(R u116 (R u68 Z1031 68) 116),Z4324,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5458,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2592,(R Z7055 u85 85),Z2592,Z2592⟩,⟨Z3415,Z7685,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,(R Z4382 u100 100),Z1104,Z1104⟩,⟨Z1775,Z5488,Z1775,Z1775⟩,⟨(R u37 Z2716 37),Z7085,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z3668,(R (R u8 (R Z374 u4 4) 8) u16 16),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨Z1238,(R Z4564 u100 100),Z1238,Z1238⟩,⟨(R u37 Z1970 37),Z6114,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2926 57),Z7236,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z668,Z3864,Z668,Z668⟩,⟨(R u91 Z1427 91),Z5074,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z6404 u85 85),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z3149 121),(R (R Z7423 u16 16) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z901,Z4186,Z901,Z901⟩,⟨Z1550,Z5213,Z1550,Z1550⟩,⟨Z2438,(R (R Z6943 u16 16) u80 80),Z2438,Z2438⟩,⟨Z3283,Z7541,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1137,(R Z4432 u100 100),Z1137,Z1137⟩,⟨(R u37 Z1879 37),Z5529,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2777 u56 56),Z7112,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z482,Z3739,Z482,Z482⟩,⟨Z1331,Z4610,Z1331,Z1331⟩,⟨(R u8 Z2029 8),(R (R Z6233 u16 16) u80 80),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2946,(R (R Z7301 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z702,Z3888,Z702,Z702⟩,⟨Z1500,Z5095,Z1500,Z1500⟩,⟨(R u101 Z2313 101),Z6486,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3183,(R (R Z7443 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R Z933 u66 66),Z4226,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u91 Z1585 91),Z5332,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),Z6971,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3306,(R Z7591 u85 85),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z194,Z3579,Z194,Z194⟩,⟨Z1158,Z4484,Z1158,Z1158⟩,⟨(R u101 Z1899 101),Z5587,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2833 120),Z7164,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3780,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),Z4668,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2145 108),(R (R Z6304 u16 16) u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2978 121),Z7340,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z724,Z4112,Z724,Z724⟩,⟨Z1516,Z5127,Z1516,Z1516⟩,⟨Z2354,(R (R Z6886 u16 16) u80 80),Z2354,Z2354⟩,⟨Z3204,(R (R Z7465 u16 16) u80 80),Z3204,Z3204⟩⟩,⟨⟨(R Z1010 u4 4),(R Z4276 u100 100),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R Z1632 u16 16),Z5431,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2573,Z7014,Z2573,Z2573⟩,⟨Z3373,Z7650,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3620,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1201,Z4528,Z1201,Z1201⟩,⟨(R u101 Z1932 101),(R Z6052 u85 85),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u120 Z2895 120),(R (R Z7196 u16 16) u80 80),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3824,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1395 27),Z4726,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2203 108),(R (R Z6329 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3074 u52 52),(R (R Z7403 u16 16) u80 80),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z774 u80 80),Z4148,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1534,Z5165,Z1534,Z1534⟩,⟨Z2392,(R (R Z6917 u16 16) u80 80),Z2392,Z2392⟩,⟨Z3257,(R Z7493 u85 85),Z3257,Z3257⟩⟩,⟨⟨Z1044,Z4334,Z1044,Z1044⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5464 u100 100),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2616 u52 52),Z7062,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3432,Z7732,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3496,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z4394,Z1108,Z1108⟩,⟨(R Z1812 u100 100),Z5496,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u101 Z2734 101),Z7093,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3691,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1248 u72 72),(R Z4579 u100 100),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1974 37),Z6134,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),Z7251,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z676,Z3874,Z676,Z676⟩,⟨Z1467,Z5081,Z1467,Z1467⟩,⟨(R u37 Z2281 37),(R Z6440 u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3160,(R (R Z7428 u16 16) u80 80),Z3160,Z3160⟩⟩,⟨⟨Z908,Z4198,Z908,Z908⟩,⟨(R u27 Z1554 27),Z5220,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6947,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨(R u120 Z3292 120),Z7565,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3551,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1141,Z4442,Z1141,Z1141⟩,⟨(R u37 Z1885 37),Z5541,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2783 120),Z7118,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z488,Z3746,Z488,Z488⟩,⟨Z1352,Z4620,Z1352,Z1352⟩,⟨(R u57 Z2067 57),Z6246,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),(R (R Z7306 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z706,Z4050,Z706,Z706⟩,⟨Z1504,Z5101,Z1504,Z1504⟩,⟨(R u101 Z2322 101),Z6538,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3192,(R (R Z7448 u16 16) u80 80),Z3192,Z3192⟩⟩,⟨⟨(R u27 Z941 27),Z4234,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1592 91),Z5341,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2548,Z6977,Z2548,Z2548⟩,⟨Z3313,(R Z7607 u85 85),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3594,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1169,Z4492,Z1169,Z1169⟩,⟨(R u101 Z1904 101),Z5752,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2841 120),Z7176,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3789,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z4676,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2156 108),(R (R Z6308 u16 16) u80 80),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2982 121),Z7348,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4122,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1520,Z5132,Z1520,Z1520⟩,⟨Z2371,Z6898,Z2371,Z2371⟩,⟨Z3208,(R (R Z7476 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z4290,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R Z1653 u80 80),Z5445,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 Z2579 116),Z7037,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3380,Z7661,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3637,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1206,Z4536,Z1206,Z1206⟩,⟨(R u101 Z1936 101),Z6064,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2899 120),(R (R Z7201 u16 16) u80 80),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z630,Z3835,Z630,Z630⟩,⟨(R u27 Z1399 27),Z5057,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2252 108),(R (R Z6342 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u116 (R u108 Z3095 108) 116),(R (R Z7409 u16 16) u80 80),(R u116 (R u108 Z3095 108) 116),(R u116 (R u108 Z3095 108) 116)⟩⟩,⟨⟨(R u1 Z833 1),Z4156,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1538,Z5173,Z1538,Z1538⟩,⟨Z2414,Z6924,Z2414,Z2414⟩,⟨Z3262,Z7503,Z3262,Z3262⟩⟩,⟨⟨Z1065,Z4344,Z1065,Z1065⟩,⟨Z1726,(R Z5471 u100 100),Z1726,Z1726⟩,⟨Z2646,(R (R Z7068 u16 16) u80 80),Z2646,Z2646⟩,⟨Z3437,Z7742,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32422 ok32422)
