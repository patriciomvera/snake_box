import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s35387 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304358904033) (lf 9445732868219250393148) (lf 155655)) (node (lf 3959775267) (lf 963877533915988008) (lf 3959775267) (lf 3959775267)) (node (lf 1695949) (lf 1135023664799907924) (lf 1695949) (lf 1695949)) (node (lf 8121016421) (lf 1112518865097424988) (lf 8121016421) (lf 8121016421))) (node (node (lf 663567) (lf 3359035) (lf 663567) (lf 663567)) (node (lf 33538661720085) (lf 900827140340645946) (lf 33538661720085) (lf 33538661720085)) (node (lf 8043744303020015894674) (lf 9372026952319524274228) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735787) (lf 6051252713483388846100) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416458905) (lf 3309935) (lf 12416458905) (lf 12416458905)) (node (lf 855787295844221082) (lf 1080980471888609364) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967087323) (lf 9298240003512342544486) (lf 14967087323) (lf 14967087323)) (node (lf 8121131109) (lf 1062937480237760544) (lf 8121131109) (lf 8121131109))) (node (node (lf 53328528793625) (lf 107214464581684) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228420168508112928) (lf 9371846792941266337816) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 12986944728738600452128) (lf 103358119960618) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 139105067049149) (lf 129749620228138) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597587) (lf 9482770506746634698944) (lf 8781641085360360095824) (lf 1597587)) (node (lf 892977) (lf 878300895061114926) (lf 892977) (lf 892977)) (node (lf 14832771277) (lf 1117024659453182064) (lf 14832771277) (lf 14832771277)) (node (lf 8121098281) (lf 7305631307199385174030) (lf 8121098281) (lf 8121098281))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516153) (lf 1144016569262653498) (lf 516153) (lf 516153)) (node (lf 14832803989) (lf 9150593972437638709312) (lf 14832803989) (lf 14832803989)) (node (lf 62129856946257) (lf 891794094777827348) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8043618171440365453450) (lf 3416479) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187765) (lf 1117010368419266646) (lf 106115557187765) (lf 106115557187765)) (node (lf 1567320846489067604) (lf 1112503466699915278) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 16443547861) (lf 8117450185926272122912) (lf 16443547861) (lf 16443547861))) (node (node (lf 123708011454621) (lf 126456924700774) (lf 123708011454621) (lf 123708011454621)) (node (lf 581699) (lf 837761900137103400) (lf 581699) (lf 581699)) (node (lf 15101304993) (lf 107756703342640) (lf 15101304993) (lf 15101304993)) (node (lf 9445872510601273245884) (lf 1062963868517138474) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1630343) (lf 3293461) (lf 1630343) (lf 1630343)) (node (lf 130854635823270) (lf 1080971124630487086) (lf 130854635823270) (lf 130854635823270)) (node (lf 14027448519) (lf 9372026940224896368670) (lf 14027448519) (lf 14027448519)) (node (lf 16846282987) (lf 846754799298150414) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822122132367603810436) (lf 3293521) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 1116998270033264704) (lf 1368215) (lf 1368215)) (node (lf 9076798001593970114710) (lf 9371954905720602493000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107217) (lf 720660605996105754) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990895282853224596) (lf 810731505138958360) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 4362592315) (lf 1144037463741677664) (lf 4362592315) (lf 4362592315)) (node (lf 53332690001951) (lf 84665818234906) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249018041) (lf 90163175047204) (lf 17249018041) (lf 17249018041))) (node (node (lf 99517145063587) (lf 878307491057238046) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 1116988375569465390) (lf 1630279) (lf 1630279)) (node (lf 6778806341) (lf 135804584968240) (lf 6778806341) (lf 6778806341)) (node (lf 9445881521099734106302) (lf 936856480001851440) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 109962438312070) (lf 3244331) (lf 109962438312070) (lf 109962438312070)) (node (lf 7583834161) (lf 1008905281906409524) (lf 7583834161) (lf 7583834161)) (node (lf 12396716473473078771784) (lf 9150422825756193669166) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298240007368016167116) (lf 8707754993589701623822) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429642887) (lf 3211615) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 1117002668079775816) (lf 12416622761) (lf 12416622761)) (node (lf 16711852185) (lf 9150621006130030886998) (lf 16711852185) (lf 16711852185)) (node (lf 2007267) (lf 1153006175592513562) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326799) (lf 1035935126880305176) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325179) (lf 1144040762276560998) (lf 17114325179) (lf 17114325179)) (node (lf 8265145767599913156766) (lf 1112503467907874848) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2072701) (lf 7231970443788607258660) (lf 2072701) (lf 2072701))) (node (node (lf 6912598055) (lf 1134993976845107230) (lf 6912598055) (lf 6912598055)) (node (lf 5436416071) (lf 1008911880117026880) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 1112519962998456388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70926889590881) (lf 1153035862406725680) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1138821) (lf 141304224751841) (lf 8191291225207982391364) (lf 1138821)) (node (lf 4094042155) (lf 1026927928699289640) (lf 4094042155) (lf 4094042155)) (node (lf 1679499) (lf 1035951070067343456) (lf 1679499) (lf 1679499)) (node (lf 7584145481) (lf 666610812995141646) (lf 7584145481) (lf 7584145481))) (node (node (lf 401441) (lf 3522875) (lf 401441) (lf 401441)) (node (lf 103916265447589) (lf 963877535123947578) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327672045637) (lf 9371846811632964010042) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735727) (lf 7674566191972782178324) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1135023667417153620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070931) (lf 9372081028500401651824) (lf 14967070931) (lf 14967070931)) (node (lf 8389566549) (lf 882793492458635296) (lf 8389566549) (lf 8389566549))) (node (node (lf 4362346521) (lf 107215269888064) (lf 4362346521) (lf 4362346521)) (node (lf 106115557171361) (lf 756691609286148126) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321437) (lf 114361222430762) (lf 15101321437) (lf 15101321437)) (node (lf 141304224653533) (lf 936852081955274794) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1351813) (lf 3227907) (lf 9445732879214366670928) (lf 1351813)) (node (lf 1433647) (lf 878307492130979886) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 1144050655263965304) (lf 15906611405) (lf 15906611405)) (node (lf 13282160192310947151912) (lf 8707583856803861233678) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1243039678253408274) (lf 3227975) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 93696104730989123072213014) (lf 954868683447631936) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9003002017000365523092) (lf 9150666030031676768320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584210993) (lf 1062930883168043028) (lf 7584210993) (lf 7584210993))) (node (node (lf 121506840682651) (lf 3359103) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021045) (lf 1144031966183538774) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890928797) (lf 1071955127135223822) (lf 123709890928797) (lf 123709890928797)) (node (lf 1040503) (lf 7674737335355692335136) (lf 1040503) (lf 1040503))) (node (node (lf 8265006124671624773784) (lf 136352529350776) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1859779) (lf 1008898685977493544) (lf 1859779) (lf 1859779)) (node (lf 17248821457) (lf 108863664209968) (lf 17248821457) (lf 17248821457)) (node (lf 115457138711704186634747966) (lf 1062970465587003434) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355901063) (lf 3424537) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1135014320159031342) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972615) (lf 8486403086197690269736) (lf 14966972615) (lf 14966972615)) (node (lf 68727060930661) (lf 990869989521489934) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957885309060) (lf 3359063) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 1144019867797536832) (lf 1515577) (lf 1515577)) (node (lf 14430150809) (lf 9371972920119112007752) (lf 14430150809) (lf 14430150809)) (node (lf 140753663541484) (lf 738675004505620506) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 52229017165839) (lf 864774700667502616) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341807) (lf 1080989267981631588) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664186958) (lf 87964353118240) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389615723) (lf 990882084149346340) (lf 8389615723) (lf 8389615723))) (node (node (lf 125906229469349) (lf 954870333990141982) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 1080962877085319220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162274341) (lf 130849266098224) (lf 59930162274341) (lf 59930162274341)) (node (lf 2105473) (lf 1071964470836232240) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1171471) (lf 3457327) (lf 1171471) (lf 1171471)) (node (lf 7583834161) (lf 1035926879670681652) (lf 7583834161) (lf 7583834161)) (node (lf 1008921229322191048) (lf 8855446057362144362542) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1135037413930598604) (lf 8707800029585975410702) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10330428900450345598996) (lf 3375457) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526425) (lf 1144024265844047944) (lf 12953526425) (lf 12953526425)) (node (lf 16711753881) (lf 8855473106447699329120) (lf 16711753881) (lf 16711753881)) (node (lf 2023651) (lf 8191291202118238208026) (lf 2023651) (lf 2023651))) (node (node (lf 122606218076303) (lf 1116999920173121560) (lf 122606218076303) (lf 122606218076303)) (node (lf 9371810785588751483038) (lf 1135039060579942512) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9371950412022486253726) (lf 999897534305124384) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 68726792364093) (lf 7674728330355460833316) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15503532199) (lf 783718703467708456) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 963880281889751112) (lf 13490512069) (lf 13490512069)) (node (lf 6913024071) (lf 936857586157355078) (lf 6913024071) (lf 6913024071)) (node (lf 70926889394241) (lf 1153042459476590640) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1138823) (lf 141304224555201) (lf 9445795923012080205892) (lf 1138823)) (node (lf 7315218469) (lf 1080971124227833896) (lf 7315218469) (lf 7315218469)) (node (lf 1695883) (lf 1144037461124431968) (lf 1695883) (lf 1695883)) (node (lf 6912811049) (lf 5903651735997144842254) (lf 6912811049) (lf 6912811049))) (node (node (lf 1204243) (lf 3440961) (lf 1204243) (lf 1204243)) (node (lf 134702859460773) (lf 1026927929907249210) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879316) (lf 9150666026733141884986) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773255855) (lf 738671705970737172) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1270064576834265106) (lf 3424633) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 68723839311931) (lf 1008923977362178134) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846119067) (lf 16576307248) (lf 16846119067) (lf 16846119067)) (node (lf 7852433461) (lf 999887084515098656) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357631641) (lf 116561320050772) (lf 88521357631641) (lf 88521357631641)) (node (lf 869299194305118368) (lf 963857192145567774) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101321425) (lf 129754385449002) (lf 15101321425) (lf 15101321425)) (node (lf 139104664527037) (lf 891820483057057834) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 9445732885811436437596) (lf 13221798021)) (node (lf 25841409253391) (lf 954870335063883822) (lf 25841409253391) (lf 25841409253391)) (node (lf 6376005711) (lf 9371729702649489375262) (lf 6376005711) (lf 6376005711)) (node (lf 7315742763) (lf 6936714440123032567822) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516339626131) (lf 3244363) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515671) (lf 1008911878976176192) (lf 1515671) (lf 1515671)) (node (lf 12618104419007622332438) (lf 9372062987713613070400) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7584194641) (lf 7674737328758622568468) (lf 7584194641) (lf 7584194641))) (node (node (lf 103914654638229) (lf 3506559) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472861) (lf 1035951072684589152) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976811344076) (lf 81367283400724) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089207) (lf 8191291205416773091360) (lf 2089207) (lf 2089207))) (node (node (lf 87650737709102135901454371) (lf 139651064234110) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1459212463588810818) (lf 1116985077034582056) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 9445746397716005126304) (lf 114361222430768) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358985951) (lf 891816085010481200) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13490266247) (lf 3162395) (lf 13490266247) (lf 13490266247)) (node (lf 35737416622121) (lf 878304193998700596) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972559) (lf 9298167911833444024360) (lf 14966972559) (lf 14966972559)) (node (lf 13429788193594314408036) (lf 1152999578522746894) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5838725143) (lf 3539287) (lf 5838725143) (lf 5838725143)) (node (lf 8120639541) (lf 1008916277022687304) (lf 8120639541) (lf 8120639541)) (node (lf 16711868617) (lf 9150666034429723279432) (lf 16711868617) (lf 16711868617)) (node (lf 1007733) (lf 1071941381091835930) (lf 1007733) (lf 1007733))) (node (node (lf 86441664369572614550765582) (lf 954870333587488792) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 1135032463510175844) (lf 8523341871) (lf 8523341871)) (node (lf 105785658223678075989245982) (lf 98417028497440) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 16980599019) (lf 882795691481890852) (lf 16980599019) (lf 16980599019))) (node (node (lf 1026919682362613922) (lf 1026907585788018718) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466157489772093634) (lf 900822190525055034) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134706081079493) (lf 140754065293360) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023841345) (lf 999907975236206640) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 113811198828687) (lf 3506485) (lf 113811198828687) (lf 113811198828687)) (node (lf 417827) (lf 1116991672963498036) (lf 417827) (lf 417827)) (node (lf 1080987069898653896) (lf 9297996781644673400884) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856897071) (lf 8707854072781503954958) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893333) (lf 3539297) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 963886881576763476) (lf 16711622809) (lf 16711622809)) (node (lf 1117010369560772760) (lf 9372026976508780085344) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2056403) (lf 738678303040503840) (lf 2056403) (lf 2056403))) (node (node (lf 8191075032088930599054) (lf 1144021517937393688) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862567457) (lf 1135043458626453624) (lf 70922862567457) (lf 70922862567457)) (node (lf 53332690051105) (lf 1071955128343183392) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852675792889672121417788) (lf 9445669804630327558180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8486285992611741450374) (lf 837761898996252712) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1080973872201597000) (lf 14027399365) (lf 14027399365)) (node (lf 131407143526599) (lf 990906273405468723) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926084087873) (lf 1071986461069115440) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1204363) (lf 141303419248833) (lf 8781587036667273412678) (lf 1204363)) (node (lf 4094042149) (lf 1135014319756378152) (lf 4094042149) (lf 4094042149)) (node (lf 1794187) (lf 1144039660147687524) (lf 1794187) (lf 1794187)) (node (lf 8121000009) (lf 720654008523685902) (lf 8121000009) (lf 8121000009))) (node (node (lf 14161191059) (lf 3178821) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1116994971498381370) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 9371846814931498893376) (lf 14295916693) (lf 14295916693)) (node (lf 9372022478413690945710) (lf 81367082024980) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362575925) (lf 1035945575126450262) (lf 4362575925) (lf 4362575925)) (node (lf 12839492374438441861204) (lf 78068748517390) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114357) (lf 8191201133424225517600) (lf 16712114357) (lf 16712114357))) (node (node (lf 123705863954585) (lf 123158389817440) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231119008) (lf 1080950782457413662) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025113761) (lf 103358119960624) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445872513900345131196) (lf 936857579513495594) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 1008913530592428078) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302181903) (lf 9371954882630858309662) (lf 5302181903) (lf 5302181903)) (node (lf 16040960235) (lf 936826793187688462) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 3178833) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466519) (lf 1035933476740448320) (lf 1466519) (lf 1466519)) (node (lf 14430134423) (lf 9371909869724328706120) (lf 14430134423) (lf 14430134423)) (node (lf 8657969201) (lf 9445669795834234535956) (lf 8657969201) (lf 8657969201))) (node (node (lf 846764701413228692) (lf 711652313336627224) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1135012671898730652) (lf 1117015865977405536) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9298154428528259072156) (lf 720660606197432346) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8658034745) (lf 8191345248612301635616) (lf 8658034745) (lf 8658034745))) (node (node (lf 3557105701) (lf 878297595452440606) (lf 3557105701) (lf 3557105701)) (node (lf 7822338331541218279556) (lf 954858788983832622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 120958292295728) (lf 15772475619) (lf 15772475619)) (node (lf 141304358756543) (lf 1062952873400696880) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 92369178378372) (lf 3326235) (lf 92369178378372) (lf 92369178378372)) (node (lf 7583703087) (lf 954862086377865268) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192777) (lf 9150611973642008690728) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 8707745986390446866446) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671546515) (lf 3277149) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 1035937874786959432) (lf 3825541145) (lf 3825541145)) (node (lf 16711950549) (lf 9372081006510169096264) (lf 16711950549) (lf 16711950549)) (node (lf 679987) (lf 936833390257504282) (lf 679987) (lf 679987))) (node (node (lf 122606352326811) (lf 1008913529116033048) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575583) (lf 1117019160754192486) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862815) (lf 891800691847618592) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816731) (lf 999889283538354212) (lf 17114816731) (lf 17114816731))) (node (node (lf 1026919682362613892) (lf 1080950781316562974) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489704943750) (lf 1035930179346415674) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099008066820260036) (lf 936856486645727300) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70927023743073) (lf 990906273405468720) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 927837191354310794) (lf 3424567) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1466531) (lf 1144013270727770164) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 9371846808334429126708) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 8781713106670514438158) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805780629) (lf 3309933) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665770) (lf 1026937276360065108) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376104027) (lf 8855473108646722584676) (lf 6376104027) (lf 6376104027)) (node (lf 1728691) (lf 882793492458586144) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140077751713934) (lf 107213659275304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96718788228421268288241712) (lf 1144052856904466556) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010313297) (lf 98417296932900) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768221) (lf 108856349163562) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11342766245) (lf 900827139132686376) (lf 11342766245) (lf 11342766245)) (node (lf 745551) (lf 1026937273742819412) (lf 745551) (lf 745551)) (node (lf 1108012517094375590) (lf 1112518864292118608) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304359002305) (lf 8781532987974186729532) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 548883) (lf 141304358904001) (lf 9445795918614033694780) (lf 548883)) (node (lf 7181131819) (lf 1008898684836642856) (lf 7181131819) (lf 7181131819)) (node (lf 1679555) (lf 1008923974744932438) (lf 1679555) (lf 1679555)) (node (lf 6913040457) (lf 1071978769118249054) (lf 6913040457) (lf 6913040457))) (node (node (lf 3288604687) (lf 3391803) (lf 3288604687) (lf 3288604687)) (node (lf 93091568025198314593337380) (lf 954865384912748602) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 8265006138411358617658) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 720657307058569236) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1319065) (lf 3482023) (lf 1319065) (lf 1319065)) (node (lf 1126004373065261234) (lf 1117009265149542484) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853203) (lf 9372026979807314968678) (lf 14832853203) (lf 14832853203)) (node (lf 8121131093) (lf 1071944679626719264) (lf 8121131093) (lf 8121131093))) (node (node (lf 4362346527) (lf 102265051504698) (lf 4362346527) (lf 4362346527)) (node (lf 106115691421857) (lf 8855446045267516456984) (lf 106115691421857) (lf 106115691421857)) (node (lf 12987084341976450695200) (lf 108856349188138) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719085) (lf 130849266073642) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597603) (lf 9482770504547611443392) (lf 9445723872015111913552) (lf 1597603)) (node (lf 499749) (lf 837765197531136046) (lf 499749) (lf 499749)) (node (lf 15906513101) (lf 1135039057962696816) (lf 15906513101) (lf 15906513101)) (node (lf 7583899689) (lf 7674566188674247294990) (lf 7583899689) (lf 7583899689))) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 466967) (lf 1144021520219095098) (lf 466967) (lf 466967)) (node (lf 16443416773) (lf 9298167925027583557696) (lf 16443416773) (lf 16443416773)) (node (lf 62129856946225) (lf 936830091722620948) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8043618172539877081226) (lf 3441021) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187741) (lf 1135024763170685014) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103322218715) (lf 999897533097164814) (lf 139103322218715) (lf 139103322218715)) (node (lf 16443547829) (lf 8191237162221244547104) (lf 16443547829) (lf 16443547829))) (node (node (lf 123708011454617) (lf 131951865454704) (lf 123708011454617) (lf 123708011454617)) (node (lf 1614019) (lf 900812294920405032) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 107764152565808) (lf 141302345474257) (lf 141302345474257)) (node (lf 2089087) (lf 1071971067906097194) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3326229) (lf 10134610055) (lf 10134610055)) (node (lf 130853629116558) (lf 1116988374428614702) (lf 130853629116558) (lf 130853629116558)) (node (lf 14966989007) (lf 8264925063722461151272) (lf 14966989007) (lf 14966989007)) (node (lf 1941613) (lf 882783596853985294) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 3375445) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023591) (lf 1116999922857476160) (lf 2023591) (lf 2023591)) (node (lf 15101255893) (lf 8486529204579442917448) (lf 15101255893) (lf 15101255893)) (node (lf 141303419363537) (lf 6936696432321592819738) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302559) (lf 878300893584719896) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 1035953267949748324) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701855) (lf 84665818284058) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315284664) (lf 846766893926006820) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 125905424130211) (lf 900806796221415454) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 1135002774078980142) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693637) (lf 129749620252720) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099733975230) (lf 990899676335603760) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 109962438312068) (lf 3359023) (lf 109962438312068) (lf 109962438312068)) (node (lf 925745) (lf 1008913530995081268) (lf 925745) (lf 925745)) (node (lf 132505178579145) (lf 8265006131814288850990) (lf 132505178579145) (lf 132505178579145)) (node (lf 1135039063399416036) (lf 9445624756539425865742) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 1117002671837872200) (lf 12416622745) (lf 12416622745)) (node (lf 16711950537) (lf 9372026971011221946454) (lf 16711950537) (lf 16711950537)) (node (lf 2007251) (lf 9445579727140221845530) (lf 2007251) (lf 2007251))) (node (node (lf 122608365609119) (lf 1080947482781679640) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 1117024658312331376) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194654) (lf 990879885126164512) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889607261) (lf 8117414159328276348964) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 11342766243) (lf 1135014319085289502) (lf 11342766243) (lf 11342766243)) (node (lf 5436416069) (lf 1080969474155085888) (lf 5436416069) (lf 5436416069)) (node (lf 1099008066820014244) (lf 1153029268759904324) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 70926889590849) (lf 999920069864292400) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1204357) (lf 141304224751809) (lf 8707800059272789360708) (lf 1204357)) (node (lf 401451) (lf 1035920282600914984) (lf 401451) (lf 401451)) (node (lf 1695939) (lf 1080987066341130336) (lf 1695939) (lf 1695939)) (node (lf 7584145449) (lf 666610813397794830) (lf 7584145449) (lf 7584145449))) (node (node (lf 663585) (lf 3350935) (lf 663585) (lf 663585)) (node (lf 103916265447573) (lf 1008908580441292858) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 8855446063959214129210) (lf 51132995510293) (lf 51132995510293)) (node (lf 131407411994799) (lf 8117288049742616723476) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1270046982769172498) (lf 3252619) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1548349) (lf 1144030862913814612) (lf 1548349) (lf 1548349)) (node (lf 16846151899) (lf 9372081032898448162936) (lf 16846151899) (lf 16846151899)) (node (lf 8389566517) (lf 891800691847594016) (lf 8389566517) (lf 8389566517))) (node (node (lf 6509830169) (lf 109961632899144) (lf 6509830169) (lf 6509830169)) (node (lf 141300197728441) (lf 783713207050420254) (lf 141300197728441) (lf 141300197728441)) (node (lf 123710025212113) (lf 135803645329450) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224653501) (lf 990895278289027114) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1613957) (lf 3260675) (lf 8781713142954398154832) (lf 1613957)) (node (lf 26941189349391) (lf 900815592314437678) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472298815684) (lf 1144052854287220860) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13282196226605658472488) (lf 8781370833098833657870) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1243039680132456466) (lf 3293511) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1515699) (lf 954870336271843392) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 9298239982621621616704) (lf 1761367) (lf 1761367)) (node (lf 70926084202577) (lf 1071938082557001748) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 103914386186389) (lf 3383707) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 1026943869671735392) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218701) (lf 1153019920428040206) (lf 139103322218701) (lf 139103322218701)) (node (lf 974951) (lf 8117459193125526880288) (lf 974951) (lf 974951))) (node (node (lf 1008911880453079196) (lf 138548935221372) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613893) (lf 1026913084487008296) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 108859637678128) (lf 15101206689) (lf 15101206689)) (node (lf 115457138711704186634616894) (lf 1153051255569743914) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13356032135) (lf 3473689) (lf 13356032135) (lf 13356032135)) (node (lf 3288719401) (lf 1144009972192886830) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 8855337967672552390696) (lf 16040714439) (lf 16040714439)) (node (lf 7584194661) (lf 999877188910448654) (lf 7584194661) (lf 7584194661))) (node (node (lf 1237015) (lf 3408215) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 1144021520621748288) (lf 4362543157) (lf 4362543157)) (node (lf 15101255881) (lf 8855473093253559795784) (lf 15101255881) (lf 15101255881)) (node (lf 132507124990160) (lf 84665616908314) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 52228882915351) (lf 878307490654584856) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341791) (lf 1117018061242564708) (lf 4228341791) (lf 4228341791)) (node (lf 105784551419033653416149022) (lf 98417028448288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615675) (lf 1062939679261016100) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905424130181) (lf 963857191004717086) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 1116991674104348724) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497681093) (lf 130853897093168) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841401) (lf 1153029265336860720) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2080497671) (lf 3375413) (lf 2080497671) (lf 2080497671)) (node (lf 1466419) (lf 1035935128759353396) (lf 1466419) (lf 1466419)) (node (lf 1080978823360118984) (lf 9298239972726016966702) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1135039063399366860) (lf 8781587005880947834894) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1261038683667218452) (lf 3440993) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711688377) (lf 1144024264971190339) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227720) (lf 9298194964217533874272) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023635) (lf 8781587012478017601562) (lf 2023635) (lf 2023635))) (node (node (lf 122606218043535) (lf 1134990678310223896) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581121) (lf 1144046256076603504) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1112511164489383968) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 8117450188125295378468) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15503515811) (lf 878297596123529256) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 1008916278163537992) (lf 14027399367) (lf 14027399367)) (node (lf 6913024039) (lf 1112503470458011718) (lf 6913024039) (lf 6913024039)) (node (lf 70926621089889) (lf 1062971565098647600) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1204359) (lf 141303956250849) (lf 8117504250012521594950) (lf 1204359)) (node (lf 499755) (lf 1116985075893731368) (lf 499755) (lf 499755)) (node (lf 1794243) (lf 1035953269090599012) (lf 1794243) (lf 1794243)) (node (lf 8121098341) (lf 693632411162066958) (lf 8121098341) (lf 8121098341))) (node (node (lf 1812111379) (lf 3506497) (lf 1812111379) (lf 1812111379)) (node (lf 134702859460757) (lf 1035935129162006586) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308434414017740820) (lf 9372026955618059157562) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9372026984762366017742) (lf 7231862348601457147924) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10404369013426501148690) (lf 3449251) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4094124085) (lf 1026938372113596502) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 806232303759261710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980582645) (lf 1062937480237809696) (lf 16980582645) (lf 16980582645))) (node (node (lf 106113677910173) (lf 117658214293590) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231151800) (lf 1008893188419354654) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821471) (lf 135805524607018) (lf 17248821471) (lf 17248821471)) (node (lf 139104664395965) (lf 936856480001851434) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 61026049810447) (lf 963865987097739310) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449747535) (lf 8855337962174994251806) (lf 7449747535) (lf 7449747535)) (node (lf 7449960547) (lf 7674584203072756809742) (lf 7449960547) (lf 7449960547))) (node (node (lf 117110136283283) (lf 3260747) (lf 117110136283283) (lf 117110136283283)) (node (lf 2023609) (lf 1008913531800387648) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248573974) (lf 9372081002112122585152) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926084186193) (lf 8781541973183208931348) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 121506840682645) (lf 3539327) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100905971869) (lf 1080987065200279648) (lf 139100905971869) (lf 139100905971869)) (node (lf 8265136760400524181660) (lf 98416223191060) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023655) (lf 8707800039481580060704) (lf 2023655) (lf 2023655))) (node (node (lf 11208532131) (lf 756691608145297438) (lf 11208532131) (lf 11208532131)) (node (lf 1459221259681833026) (lf 1134999475544096808) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 6913040483) (lf 114357195898928) (lf 6913040483) (lf 6913040483)) (node (lf 141304358985919) (lf 936852081955274800) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11342651525) (lf 3195163) (lf 11342651525) (lf 11342651525)) (node (lf 3288719401) (lf 864790093830291508) (lf 3288719401) (lf 3288719401)) (node (lf 16040714383) (lf 9371954888128416448552) (lf 16040714383) (lf 16040714383)) (node (lf 132507057873125) (lf 8191201123528620867598) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10268893331) (lf 3178845) (lf 10268893331) (lf 10268893331)) (node (lf 4362543145) (lf 1008916280780783688) (lf 4362543145) (lf 4362543145)) (node (lf 14430052505) (lf 9298239987019668127816) (lf 14430052505) (lf 14430052505)) (node (lf 958547) (lf 846761396367917082) (lf 958547) (lf 958547))) (node (node (lf 88521357615255) (lf 963853892469833752) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341855) (lf 1144039659006836836) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862875) (lf 135800423841824) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599003) (lf 891802890870849572) (lf 16980599003) (lf 16980599003))) (node (node (lf 1026913085091496068) (lf 1026927928028200990) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7896134315035445444742) (lf 954865386053599290) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134706081079461) (lf 891816085010481203) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808625) (lf 1062958370958917680) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 783713206178758790) (lf 3522869) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 417811) (lf 1116999922052169780) (lf 417811) (lf 417811)) (node (lf 5839167571) (lf 8265006135112823734324) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574767) (lf 8781641049076476379150) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893333) (lf 3309929) (lf 10268893333) (lf 10268893333)) (node (lf 9150449853405299277976) (lf 1008922874092453972) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253129368) (lf 9298276029010826690656) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056371) (lf 7674584212968361459744) (lf 2056371) (lf 2056371))) (node (node (lf 8191210140627843104918) (lf 86871888715806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862534689) (lf 1144050654123114616) (lf 70922862534689) (lf 70922862534689)) (node (lf 70925010329681) (lf 1153019921635999776) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852565098911132447113276) (lf 8707854084876131860516) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1384489) (lf 864783496760524840) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1117002669220626504) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 990906279244038224) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304359002361) (lf 1153051255569743920) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1335435) (lf 9482770506747171700960) (lf 9445669823322025230406) (lf 1335435)) (node (lf 401445) (lf 1144006673658003496) (lf 401445) (lf 401445)) (node (lf 1925259) (lf 1080990364876013670) (lf 1925259) (lf 1925259)) (node (lf 8120999977) (lf 720654008926339086) (lf 8120999977) (lf 8120999977))) (node (node (lf 10403111059) (lf 3195205) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1116999922454822970) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785941) (lf 8855392024062220468288) (lf 121510330785941) (lf 121510330785941)) (node (lf 1974385) (lf 1062930883167993876) (lf 1974385) (lf 1974385))) (node (node (lf 6862900449933387776138) (lf 3219847) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311925) (lf 1080981567642140758) (lf 68723839311925) (lf 68723839311925)) (node (lf 1567305453124927572) (lf 98415820537870) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 16980549861) (lf 9445579730438756728864) (lf 16980549861) (lf 16980549861))) (node (node (lf 123708011454623) (lf 125354795688036) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620096901280) (lf 1116979579476443166) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 141302345490593) (lf 103366105989168) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345000124) (lf 1062958370958917674) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1171591) (lf 3178773) (lf 1171591) (lf 1171591)) (node (lf 131403384938639) (lf 1026916381881040942) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449862223) (lf 9371972897029367824414) (lf 7449862223) (lf 7449862223)) (node (lf 15906726115) (lf 1062927584633110542) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136316053) (lf 3211601) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 1035935129564659776) (lf 1564839) (lf 1564839)) (node (lf 14967038151) (lf 8486511190180933402696) (lf 14967038151) (lf 14967038151)) (node (lf 7583965233) (lf 8191345242015231868948) (lf 7583965233) (lf 7583965233))) (node (node (lf 990879889489084564) (lf 878288798956634136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1135011022429913244) (lf 1135030260728823904) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9298167940976408625308) (lf 806232304564568090) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 13872528070710259515448) (lf 8707854082677108604960) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6778331173) (lf 837756401438113822) (lf 6778331173) (lf 6778331173)) (node (lf 8412634141899923931268) (lf 1008901984512376878) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 135804450734128) (lf 15504007331) (lf 15504007331)) (node (lf 140204578824415) (lf 1071960072789655600) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 109961364422788) (lf 3440927) (lf 109961364422788) (lf 109961364422788)) (node (lf 4362477609) (lf 954870335466537012) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 8855473075661373751336) (lf 6510223433) (lf 6510223433)) (node (lf 132507057823949) (lf 8781532962685419290638) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14429642899) (lf 3293533) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 1035937878545055816) (lf 8120639529) (lf 8120639529)) (node (lf 15101239449) (lf 8855473099850629562452) (lf 15101239449) (lf 15101239449)) (node (lf 111830139851395718072385586) (lf 990876586591256602) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357582479) (lf 1026904287253135384) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 1117019164512288870) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612319) (lf 1112497970349654048) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816699) (lf 1062939679261065252) (lf 17114816699) (lf 17114816699))) (node (node (lf 1368103) (lf 1080971123556745246) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1080966175620202554) (lf 1646665) (lf 1646665)) (node (lf 1099008066820260004) (lf 1112503470323793988) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70927023743041) (lf 999913472794427440) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 7600842271574514024582) (lf 3473719) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466515) (lf 1144021519816441908) (lf 1466515) (lf 1466515)) (node (lf 14698602707) (lf 8855446060660679245876) (lf 14698602707) (lf 14698602707)) (node (lf 110621361578709332567638062) (lf 9445795893325266255886) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805780629) (lf 3211631) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 1035944471856726100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869851) (lf 9150621013826612281444) (lf 6241869851) (lf 6241869851)) (node (lf 9224480056518695862450) (lf 891800691847544864) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1318945) (lf 95667981738030) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 1080949682677350424) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332555735073) (lf 3422945322) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224768189) (lf 114354578391082) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12416524453) (lf 954855489308098600) (lf 12416524453) (lf 12416524453)) (node (lf 876623) (lf 1035944472997576788) (lf 876623) (lf 876623)) (node (lf 1108016365720617126) (lf 1153035865829670992) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141304358969585) (lf 9445615774628938547260) (lf 141304358969585) (lf 141304358969585)))))) (node (node (node (node (node (lf 1161964990027153414) (lf 141304358772929) (lf 7674737355146901635140) (lf 1161964990027153414)) (node (lf 10994736881380318601250) (lf 1008913530189774888) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1794253) (lf 1144031963566293078) (lf 1794253) (lf 1794253)) (node (lf 6913040425) (lf 1153043562411065438) (lf 6913040425) (lf 6913040425))) (node (node (lf 5436088335) (lf 3440955) (lf 5436088335) (lf 5436088335)) (node (lf 93091568025198314593337364) (lf 954870335869190202) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995625029) (lf 8855301948771138011194) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192058031) (lf 720657307461222420) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416458905) (lf 3359091) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 1117009268907638868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846135515) (lf 9298276037806919712880) (lf 16846135515) (lf 16846135515)) (node (lf 8121131061) (lf 1153009474127347744) (lf 8121131061) (lf 8121131061))) (node (node (lf 6509830175) (lf 107214867234874) (lf 6509830175) (lf 6509830175)) (node (lf 141300197744829) (lf 8855473066865280729112) (lf 141300197744829) (lf 141300197744829)) (node (lf 12987084341976450596896) (lf 135802974158890) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224719069) (lf 140746078683178) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 9482761497348356702400) (lf 8707863116264642429008) (lf 7158066364012550996100)) (node (lf 892965) (lf 878304193596047406) (lf 892965) (lf 892965)) (node (lf 14832738501) (lf 1144046257217454192) (lf 14832738501) (lf 14832738501)) (node (lf 8120770601) (lf 8117288046444081840142) (lf 8120770601) (lf 8120770601))) (node (node (lf 46732801155093) (lf 3162439) (lf 46732801155093) (lf 46732801155093)) (node (lf 417815) (lf 900825487919087680) (lf 417815) (lf 417815)) (node (lf 14295802005) (lf 9371954901322555981888) (lf 14295802005) (lf 14295802005)) (node (lf 8657969263) (lf 990873288056373268) (lf 8657969263) (lf 8657969263))) (node (node (lf 88521223397525) (lf 3506557) (lf 88521223397525) (lf 88521223397525)) (node (lf 139101174472891) (lf 1135024766928781398) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053766813) (lf 1112511163281424398) (lf 139103053766813) (lf 139103053766813)) (node (lf 16443416757) (lf 8707745996286051516448) (lf 16443416757) (lf 16443416757))) (node (node (lf 864779649745649816) (lf 131954482839664) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1630403) (lf 954855490448949288) (lf 1630403) (lf 1630403)) (node (lf 123709890896033) (lf 135802839924784) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023726687) (lf 1153035862406725674) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 11208351879) (lf 11208351879)) (node (lf 130854635823246) (lf 1116999921649516590) (lf 130854635823246) (lf 130854635823246)) (node (lf 16040730831) (lf 8265006128515753967656) (lf 16040730831) (lf 16040730831)) (node (lf 7315742821) (lf 891790796242944014) (lf 7315742821) (lf 7315742821))) (node (node (lf 7822230218758660702340) (lf 3391829) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023575) (lf 1135012668542779456) (lf 2023575) (lf 2023575)) (node (lf 14430150857) (lf 8855464086054305038408) (lf 14430150857) (lf 14430150857)) (node (lf 141303419347153) (lf 7674566195271317061658) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 18144022454287) (lf 837753102903230488) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592287) (lf 1035953271707844708) (lf 4362592287) (lf 4362592287)) (node (lf 69825364451359) (lf 98416625844250) (lf 69825364451359) (lf 69825364451359)) (node (lf 2056315) (lf 882795691481841700) (lf 2056315) (lf 2056315))) (node (node (lf 125906229436579) (lf 900827138461597726) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848834) (lf 837768497206870068) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693605) (lf 129754385449008) (lf 7315693605) (lf 7315693605)) (node (lf 9445881518900173848766) (lf 999906875724562480) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1171595) (lf 3408175) (lf 1171595) (lf 1171595)) (node (lf 4362477609) (lf 1026919680415924276) (lf 4362477609) (lf 4362477609)) (node (lf 132506252353737) (lf 8855301942174068244526) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080994218402152652) (lf 8117504219226196017166) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 1135017066589290568) (lf 16711622837) (lf 16711622837)) (node (lf 15101141145) (lf 8486529217773582450784) (lf 15101141145) (lf 15101141145)) (node (lf 2007219) (lf 7674737332057157451802) (lf 2007219) (lf 2007219))) (node (node (lf 87421577519247) (lf 1080971123154092056) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 1117024662070427760) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 990890335050367008) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889492573) (lf 8191201135623248773156) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11745435815) (lf 1144001176099864606) (lf 11745435815) (lf 11745435815)) (node (lf 114912455614661) (lf 1116998271174115392) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1153057307447263300) (lf 1892455) (lf 1892455)) (node (lf 70926889525345) (lf 1062970465587003440) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1335429) (lf 141304224686305) (lf 8781587035567761784900) (lf 1335429)) (node (lf 7315267627) (lf 1035935127954047016) (lf 7315267627) (lf 7315267627)) (node (lf 1794255) (lf 1117015863360159840) (lf 1794255) (lf 1794255)) (node (lf 8121016393) (lf 7674512145478718750734) (lf 8121016393) (lf 8121016393))) (node (node (lf 663601) (lf 3375425) (lf 663601) (lf 663601)) (node (lf 101716973625493) (lf 1008913531397734458) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 9298167921729048674362) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 8191075026037589147668) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1270064574955216914) (lf 3375481) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 35738222026805) (lf 1144030866671910996) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070875) (lf 135800021213210) (lf 14967070875) (lf 14967070875)) (node (lf 7852564565) (lf 936836688792387616) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293657) (lf 109964250284104) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197728417) (lf 837756402578964510) (lf 141300197728417) (lf 141300197728417)) (node (lf 141302345490653) (lf 120952453488682) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224522429) (lf 1062952873400696874) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 9445795929609149972560) (lf 11074183301)) (node (lf 61026184060971) (lf 900827139535339566) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695823) (lf 8486285987109820284958) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 9445453619753585475598) (lf 1925227) (lf 1925227))) (node (node (lf 1243039680132481045) (lf 3162443) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1564857) (lf 963875882702389312) (lf 1564857) (lf 1564857)) (node (lf 52232641372183) (lf 9372026958916594040896) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926084202545) (lf 1153002877057630228) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 121506572230805) (lf 3408255) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557138589) (lf 1026943873429831776) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103322218653) (lf 738671706172063764) (lf 139103322218653) (lf 139103322218653)) (node (lf 974935) (lf 9445624766435030515744) (lf 974935) (lf 974935))) (node (node (lf 1008911880453079192) (lf 138551552606332) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042054213) (lf 1035920283741765672) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821409) (lf 135802974158896) (lf 17248821409) (lf 17248821409)) (node (lf 115457101795695841518534718) (lf 1153052355081388074) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11342651527) (lf 3490073) (lf 11342651527) (lf 11342651527)) (node (lf 4362477615) (lf 1144021519413788718) (lf 4362477615) (lf 4362477615)) (node (lf 13893165199) (lf 9150485872852442087464) (lf 13893165199) (lf 13893165199)) (node (lf 8389533805) (lf 1062927584633159694) (lf 8389533805) (lf 8389533805))) (node (node (lf 2080579607) (lf 3424599) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 954873085252239432) (lf 3825639465) (lf 3825639465)) (node (lf 16711950551) (lf 9150620998433449492552) (lf 16711950551) (lf 16711950551)) (node (lf 140753663541456) (lf 936833390257455130) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 34636696870927) (lf 900827138058944536) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 1117018065000661092) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424664121374) (lf 135800423792672) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523833403) (lf 1153011673150603300) (lf 8523833403) (lf 8523833403))) (node (node (lf 125906229436549) (lf 1008893187278503966) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520135) (lf 1135006072613863476) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307497681061) (lf 135805658841136) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841393) (lf 936857579513495600) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 3154239495) (lf 3391797) (lf 3154239495) (lf 3154239495)) (node (lf 434227) (lf 1080962875944468532) (lf 434227) (lf 434227)) (node (lf 1080987069898670284) (lf 7084387492795500675124) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1957999) (lf 9445669792535699652622) (lf 1957999) (lf 1957999))) (node (node (lf 1261038684137005078) (lf 3490145) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12416524441) (lf 1144024269602144328) (lf 12416524441) (lf 12416524441)) (node (lf 1008923978503880856) (lf 9150666047623862812768) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023603) (lf 9445669799132769419290) (lf 2023603) (lf 2023603))) (node (node (lf 122608365592719) (lf 1135014318682636312) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221944865) (lf 1144046259834699888) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332690051153) (lf 1062947929088426016) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672658419772) (lf 7674737337554715590692) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15503581351) (lf 810740301231980584) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 1026930676673052744) (lf 14027399367) (lf 14027399367)) (node (lf 7449927751) (lf 999907980940656710) (lf 7449927751) (lf 7449927751)) (node (lf 70926621089857) (lf 1071978764487606320) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1335431) (lf 141303956250817) (lf 8191291226307494019142) (lf 1335431)) (node (lf 7315365931) (lf 1116999921246863400) (lf 7315365931) (lf 7315365931)) (node (lf 1925315) (lf 1117018062383415396) (lf 1925315) (lf 1925315)) (node (lf 7584129097) (lf 7674539167076483022862) (lf 7584129097) (lf 7584129097))) (node (node (lf 10134659219) (lf 3522881) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1080966174479351866) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804051) (lf 8486403099391829803072) (lf 14832804051) (lf 14832804051)) (node (lf 8855513644349823500462) (lf 8117306064141126238228) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 102815008792731) (lf 3506553) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860085) (lf 1026938375871692886) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 78068748468238) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 1071944679626768416) (lf 16712114405) (lf 16712114405))) (node (node (lf 123705863954589) (lf 117660831678550) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595545760) (lf 1026907586928869406) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321377) (lf 140749501890602) (lf 15101321377) (lf 15101321377)) (node (lf 139104127525053) (lf 1062957271447273514) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 963877534318641198) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6375989319) (lf 9371846796239801221150) (lf 6375989319) (lf 6375989319)) (node (lf 8255299691) (lf 78068547141646) (lf 8255299691) (lf 8255299691))) (node (node (lf 99516339658901) (lf 3293515) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 1026926277485690944) (lf 1564851) (lf 1564851)) (node (lf 14967038163) (lf 9298113886230101524552) (lf 14967038163) (lf 14967038163)) (node (lf 70926084186161) (lf 8117504222524730900500) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121508719763613) (lf 85772108652568) (lf 121508719763613) (lf 121508719763613)) (node (lf 864795044787683484) (lf 1080987068958376032) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9298167940976811344028) (lf 135799618535444) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023639) (lf 8781587015776552484896) (lf 2023639) (lf 2023639))) (node (node (lf 15235063971) (lf 878294296917508126) (lf 15235063971) (lf 15235063971)) (node (lf 1459221260487139394) (lf 1144006674798854184) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7181475939) (lf 135803645329456) (lf 7181475939) (lf 7181475939)) (node (lf 141304358887647) (lf 990895278289027120) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13490135173) (lf 3244315) (lf 13490135173) (lf 13490135173)) (node (lf 4362477615) (lf 878307492533633076) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092566125265038) (lf 8486529186987256873000) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 9445579720543152078862) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671562903) (lf 3195229) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 1026930675532202056) (lf 4362543129) (lf 4362543129)) (node (lf 16711868569) (lf 9372026963314640552008) (lf 16711868569) (lf 16711868569)) (node (lf 958515) (lf 882790193923751962) (lf 958515) (lf 958515))) (node (node (lf 88521357615247) (lf 963877532842246168) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575611) (lf 1144039662764933220) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195679) (lf 882803943993278496) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980598971) (lf 936838887815643172) (lf 16980598971) (lf 16980598971))) (node (node (lf 8412526037914533249156) (lf 1035914785042776094) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 1008908581582143546) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497435301) (lf 1112511166368432188) (lf 130307497435301) (lf 130307497435301)) (node (lf 70927023808609) (lf 1071965570347876400) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 927828394254614662) (lf 3359031) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482931) (lf 1135006071473012788) (lf 1482931) (lf 1482931)) (node (lf 14430150867) (lf 8855301945472603127860) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 9445723835731228196878) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805780631) (lf 3244397) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 1008922877850550356) (lf 1531963) (lf 1531963)) (node (lf 1117015867118911640) (lf 9372063005305799114848) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1859795) (lf 8707601881097975398432) (lf 1859795) (lf 1859795))) (node (node (lf 8191210140627843104910) (lf 107212988186654) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 70922862469153) (lf 1144050657881211000) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332689952801) (lf 98417296883748) (lf 53332689952801) (lf 53332689952801)) (node (lf 114852675792886373586534460) (lf 103358119936042) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3288670245) (lf 878307491728326696) (lf 3288670245) (lf 3288670245)) (node (lf 1646789) (lf 1135017067730141256) (lf 1646789) (lf 1646789)) (node (lf 1108016365720846534) (lf 1112511167710609488) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304359002353) (lf 1153052355081388080) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1597579) (lf 9482770506747171700928) (lf 8781650087062056714310) (lf 1597579)) (node (lf 499761) (lf 1144021519011135528) (lf 499761) (lf 499761)) (node (lf 8634058124478226382986) (lf 1117019161895043174) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 6778593321) (lf 6936696425724523053070) (lf 6778593321) (lf 6778593321))) (node (node (lf 14161207443) (lf 3227973) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1135009370007896122) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832804037) (lf 8855401031261475225664) (lf 14832804037) (lf 14832804037)) (node (lf 7584211053) (lf 846758097833033748) (lf 7584211053) (lf 7584211053))) (node (node (lf 8043492070650799079562) (lf 3375485) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8389140541) (lf 1080981571400237142) (lf 8389140541) (lf 8389140541)) (node (lf 1567320846489067610) (lf 135799215882254) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980549845) (lf 7305793446681575456800) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677893785) (lf 125357413072996) (lf 106113677893785) (lf 106113677893785)) (node (lf 1597507) (lf 1144001177240715294) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 103362079457328) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513899808129212) (lf 990906273405468714) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1237127) (lf 3227925) (lf 1237127) (lf 1237127)) (node (lf 131404458745999) (lf 1026927929101942830) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989263) (lf 8855473070163815612446) (lf 6375989263) (lf 6375989263)) (node (lf 16846266603) (lf 1071934784022069262) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136348821) (lf 3244369) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564823) (lf 1080969473014235200) (lf 1564823) (lf 1564823)) (node (lf 14967038103) (lf 8855446071655795523656) (lf 14967038103) (lf 14967038103)) (node (lf 70926083956785) (lf 6051252716781923729434) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 990895282853224602) (lf 756688309610414104) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1135012671898681500) (lf 1135030264486920288) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1826911) (lf 1112477079225761818) (lf 1826911) (lf 1826911)) (node (lf 17249018101) (lf 9445723845626832846880) (lf 17249018101) (lf 17249018101))) (node (node (lf 55528894308389) (lf 878304192522305566) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 1026916383021891630) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8634112179769926238370) (lf 122052099334192) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140203773386943) (lf 1153024867290284080) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 109962438164612) (lf 3457315) (lf 109962438164612) (lf 109962438164612)) (node (lf 401449) (lf 963869285632622644) (lf 401449) (lf 401449)) (node (lf 7583965257) (lf 9150620980841263448104) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091597) (lf 9445615749340171108366) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671546503) (lf 3342685) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 1080973871060746312) (lf 8120639513) (lf 8120639513)) (node (lf 16711852233) (lf 9372026969911710318676) (lf 16711852233) (lf 16711852233)) (node (lf 2023669) (lf 999883785980215322) (lf 2023669) (lf 2023669))) (node (node (lf 122606352326807) (lf 1026927927625547800) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325103) (lf 1135033563021803622) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579551) (lf 936836688792412192) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846250171) (lf 1071946878650023972) (lf 16846250171) (lf 16846250171))) (node (node (lf 3154452519) (lf 1116979578335592478) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453701) (lf 1116994972639232058) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062975421309026468) (lf 999906881429028932) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 70927023611969) (lf 1062963868517138480) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 270351) (lf 3506487) (lf 270351) (lf 270351)) (node (lf 1482805) (lf 864793392365174842) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9298167918430513791028) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332299202606) (lf 5903651739295679725588) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12416393365) (lf 3260783) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 1035944475614822484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8255168603) (lf 9150666049822886068324) (lf 8255168603) (lf 8255168603)) (node (lf 2007157) (lf 936836688792338464) (lf 2007157) (lf 2007157))) (node (node (lf 2214846489) (lf 107214061928494) (lf 2214846489) (lf 2214846489)) (node (lf 96718788228421268288176160) (lf 1116978479696379928) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70925010313249) (lf 12012879914) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067180253) (lf 120952453464106) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101166412513444) (lf 954870334661230632) (lf 101166412513444) (lf 101166412513444)) (node (lf 876635) (lf 1080980469271363668) (lf 876635) (lf 876635)) (node (lf 9076870067985174806694) (lf 1153057308252569680) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358969569) (lf 9445669817824467091516) (lf 141304358969569) (lf 141304358969569)))))) (node (node (node (node (node (lf 1106053) (lf 141304224751857) (lf 8117504248913009967172) (lf 1106053)) (node (lf 3288686629) (lf 1026913083346157608) (lf 3288686629) (lf 3288686629)) (node (lf 1925325) (lf 1026943870812586080) (lf 1925325) (lf 1925325)) (node (lf 8121098343) (lf 5903624714399380570126) (lf 8121098343) (lf 8121098343))) (node (node (lf 5436219407) (lf 3473723) (lf 5436219407) (lf 5436219407)) (node (lf 93091568007182266614972436) (lf 963872584167505978) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 46734814781461) (lf 9298023806540972556346) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735759) (lf 7231844334202947633172) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1515673) (lf 3391859) (lf 1515673) (lf 1515673)) (node (lf 1126003273486450842) (lf 1135023663659057236) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832853147) (lf 9372063014101892137072) (lf 14832853147) (lf 14832853147)) (node (lf 8389566565) (lf 846764694902800416) (lf 8389566565) (lf 8389566565))) (node (node (lf 53330676293663) (lf 105563586388032) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744801) (lf 9372026936926361485336) (lf 141300197744801) (lf 141300197744801)) (node (lf 12987084341976316379168) (lf 114354578415658) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304224719037) (lf 891816085010481194) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1220741) (lf 3162371) (lf 8781650092559614853200) (lf 1220741)) (node (lf 892989) (lf 864786795295408174) (lf 892989) (lf 892989)) (node (lf 15906480325) (lf 1135043456009207928) (lf 15906480325) (lf 15906480325)) (node (lf 13282196226605658701896) (lf 8191075022739054264334) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 1243022086067363858) (lf 3211591) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 516119) (lf 900827140743299136) (lf 516119) (lf 516119)) (node (lf 16443416725) (lf 8855473088855513284672) (lf 16443416725) (lf 16443416725)) (node (lf 7584211025) (lf 999880487445331988) (lf 7584211025) (lf 7584211025))) (node (node (lf 103914654638235) (lf 3539325) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399665309) (lf 1144031962425442390) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103322218709) (lf 1071934784022142990) (lf 139103322218709) (lf 139103322218709)) (node (lf 991351) (lf 8781532972581023940640) (lf 991351) (lf 991351))) (node (node (lf 1008894837821505688) (lf 136349911965816) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1728707) (lf 963862689703706664) (lf 1728707) (lf 1728707)) (node (lf 141302345474209) (lf 108856349188144) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634747998) (lf 999920069864292394) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 1135002772938129454) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448463) (lf 8412616109902717845544) (lf 14027448463) (lf 14027448463)) (node (lf 8389501035) (lf 936826793187737614) (lf 8389501035) (lf 8389501035))) (node (node (lf 7822230220957683957892) (lf 3490133) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361316282518) (lf 1135014321366990912) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868629) (lf 9150611991234194735176) (lf 16711868629) (lf 16711868629)) (node (lf 1153054011731837136) (lf 8191075029336124031002) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 52229017165851) (lf 878304192119652376) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523358271) (lf 1080989264223535204) (lf 8523358271) (lf 8523358271)) (node (lf 69825364418591) (lf 1112511164086730778) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523849851) (lf 936838887815594020) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517145063557) (lf 954849991749959710) (lf 99517145063557) (lf 99517145063557)) (node (lf 98530627489893313900199942) (lf 864790094971142196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 135805524607024) (lf 6778560549) (lf 6778560549)) (node (lf 9408965512754617893054) (lf 1062957271447273520) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1269899) (lf 3440943) (lf 1269899) (lf 1269899)) (node (lf 7583703081) (lf 1026927929504596020) (lf 7583703081) (lf 7583703081)) (node (lf 8855446076609906966728) (lf 9371846805035894243374) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1135039063399416012) (lf 8191291195521168441358) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1261025489527685140) (lf 3342687) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953526441) (lf 1135017070347386952) (lf 12953526441) (lf 12953526441)) (node (lf 16711950489) (lf 8855464099248444571744) (lf 16711950489) (lf 16711950489)) (node (lf 2056439) (lf 8117504225823265783834) (lf 2056439) (lf 2056439))) (node (node (lf 105014032031887) (lf 1116976279800709144) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 1135039056821846128) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918370892693662) (lf 1112510064977739808) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889361469) (lf 8707709969688055742500) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 11342766215) (lf 1144021518340046878) (lf 11342766215) (lf 11342766215)) (node (lf 13490512069) (lf 954873082634993736) (lf 13490512069) (lf 13490512069)) (node (lf 7449927779) (lf 936857579513495603) (lf 7449927779) (lf 7449927779)) (node (lf 70926889525313) (lf 1071977664975962160) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1597573) (lf 141304224686273) (lf 9445669822222513602628) (lf 1597573)) (node (lf 352293) (lf 1080956278874701864) (lf 352293) (lf 352293)) (node (lf 1925327) (lf 1135030261869674592) (lf 1925327) (lf 1925327)) (node (lf 8121016361) (lf 8707529813608332689422) (lf 8121016361) (lf 8121016361))) (node (node (lf 5436219425) (lf 3408193) (lf 5436219425) (lf 5436219425)) (node (lf 103915996881045) (lf 1026922978950807610) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 8855473085556978401338) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203773452463) (lf 8707583860102396117012) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1270064576834289691) (lf 3408249) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4362575931) (lf 1008923973604081750) (lf 4362575931) (lf 4362575931)) (node (lf 14698569883) (lf 16576307242) (lf 14698569883) (lf 14698569883)) (node (lf 7852564533) (lf 990879885126139936) (lf 7852564533) (lf 7852564533))) (node (node (lf 6510092321) (lf 116558702665812) (lf 6510092321) (lf 6510092321)) (node (lf 141300197695649) (lf 900806797362266142) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212065) (lf 135804584968234) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104664527069) (lf 1153024867290284074) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3326211) (lf 9445804936808404729936) (lf 13221666949)) (node (lf 61026184060943) (lf 954858787842981934) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465223) (lf 8855220868584682405918) (lf 5436465223) (lf 5436465223)) (node (lf 7449976939) (lf 738668407435853838) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 3195211) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515687) (lf 963877535526600768) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248672278) (lf 9298276011418640646208) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8657969261) (lf 9445579723841686962196) (lf 8657969261) (lf 8657969261))) (node (node (lf 121508719730843) (lf 3441023) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472885) (lf 1035951068926492768) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053717661) (lf 81367283351572) (lf 139103053717661) (lf 139103053717661)) (node (lf 2040055) (lf 8117504229121800667168) (lf 2040055) (lf 2040055))) (node (node (lf 1008911880453062808) (lf 139648446849150) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11953940565910847266882) (lf 1080956280015552552) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 141302345375905) (lf 114354578415664) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358985967) (lf 882808885621522480) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13490135175) (lf 3522841) (lf 13490135175) (lf 13490135175)) (node (lf 401455) (lf 837768496066019380) (lf 401455) (lf 401455)) (node (lf 16040845519) (lf 9371846801737359360040) (lf 16040845519) (lf 16040845519)) (node (lf 8389501029) (lf 1071934784022118414) (lf 8389501029) (lf 8389501029))) (node (node (lf 5838675991) (lf 3490135) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 963880284506996808) (lf 3825639449) (lf 3825639449)) (node (lf 15101255833) (lf 9371981927318366765128) (lf 15101255833) (lf 15101255833)) (node (lf 140753663525072) (lf 1062934181702877210) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 52228882915343) (lf 954846693215076376) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 1135032459752079460) (lf 4228243487) (lf 4228243487)) (node (lf 105785658228184424395685918) (lf 87964353167392) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114833147) (lf 846766893926055972) (lf 17114833147) (lf 17114833147))) (node (node (lf 810740302977712260) (lf 1008913529518686238) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023044231) (lf 864793393506025530) (lf 127008023044231) (lf 127008023044231)) (node (lf 125909316706469) (lf 140749501890608) (lf 125909316706469) (lf 125909316706469)) (node (lf 70927023841377) (lf 990900775847247920) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 3154370575) (lf 3424565) (lf 3154370575) (lf 3154370575)) (node (lf 483379) (lf 1080971125033140276) (lf 483379) (lf 483379)) (node (lf 1080987069898670280) (lf 8264979113515059462196) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 69826572574823) (lf 8191345238716696985614) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1261038684137005076) (lf 3514795) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 16711622825) (lf 963886877818667092) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253227672) (lf 9298240000213807661152) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056419) (lf 738678302637850656) (lf 2056419) (lf 2056419))) (node (node (lf 7010483411371519295630) (lf 1143997877564981272) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 70922862567473) (lf 1135043454868357240) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010329693) (lf 1112518861070893088) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658288700) (lf 8707800041680603316260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15503515783) (lf 878300894658461736) (lf 15503515783) (lf 15503515783)) (node (lf 1646791) (lf 1035937875927810120) (lf 1646791) (lf 1646791)) (node (lf 6912794663) (lf 1112511167039520838) (lf 6912794663) (lf 6912794663)) (node (lf 70926620958785) (lf 1153043558988234800) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1597575) (lf 141303956119745) (lf 8707800060372300988486) (lf 1597575)) (node (lf 892971) (lf 1134999474403246120) (lf 892971) (lf 892971)) (node (lf 1925339) (lf 1135032460892930148) (lf 1925339) (lf 1925339)) (node (lf 7584129065) (lf 6051252710184853962766) (lf 7584129065) (lf 7584129065))) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 1080971125435793466) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 8855337980866691924032) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762365821102) (lf 8191093040436098662420) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 120407194837147) (lf 3539321) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107771) (lf 1035945571368353878) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057749) (lf 98415820488718) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114389) (lf 1153009474127396896) (lf 16712114389) (lf 16712114389))) (node (node (lf 106113677910169) (lf 123155772432480) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231151776) (lf 1035914786183626782) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345490641) (lf 140754065293354) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345131228) (lf 1071964470836232234) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 1008901983371526190) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449731143) (lf 8855446048566051340318) (lf 7449731143) (lf 7449731143)) (node (lf 7449960491) (lf 882783596853936142) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108525703317) (lf 3342667) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466535) (lf 1026927930309902400) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 9371900862525073948744) (lf 14430134471) (lf 14430134471)) (node (lf 8657969233) (lf 8781587009179482718228) (lf 8657969233) (lf 8657969233))) (node (node (lf 121508719730837) (lf 107212853936152) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135012671898730676) (lf 1117015862219309152) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9298167940976811278492) (lf 999897533499818004) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2039929) (lf 9445669802431304302624) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 783713205909569566) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 900815593455288366) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 120952453488688) (lf 15504023779) (lf 15504023779)) (node (lf 141304358887615) (lf 999902477677985840) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13490266265) (lf 3277083) (lf 13490266265) (lf 13490266265)) (node (lf 62126769446959) (lf 900827139937992756) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 8855464068462118993960) (lf 1712209) (lf 1712209)) (node (lf 139104127639781) (lf 7674728318260832927758) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893319) (lf 3244381) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 1026930679290298440) (lf 8120705081) (lf 8120705081)) (node (lf 15101239497) (lf 9372062992111659581512) (lf 15101239497) (lf 15101239497)) (node (lf 1007699) (lf 891797393312710682) (lf 1007699) (lf 1007699))) (node (node (lf 105014166282395) (lf 1008889888743620632) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575599) (lf 1080990367493259366) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862871) (lf 1112496870838009888) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816747) (lf 990882084149395492) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026919682161262724) (lf 1035935127282958366) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 1026922980091658298) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705543946405) (lf 1112497972765573188) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023808577) (lf 1153030364848504880) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 927837190347636870) (lf 3408183) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1532083) (lf 1135014320561684532) (lf 1532083) (lf 1532083)) (node (lf 14698586323) (lf 9298023803242437673012) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332567834702) (lf 8707863079980758712334) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1253527) (lf 3260781) (lf 1253527) (lf 1253527)) (node (lf 33539064422427) (lf 1026937272601968724) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 9372081019704308629600) (lf 1794139) (lf 1794139)) (node (lf 1859763) (lf 87964151791648) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140627843072142) (lf 92369446854696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96716463925156082222497824) (lf 1144052853146370172) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 70925010329633) (lf 90163376422948) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768237) (lf 107756703318058) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10920724719606218145828) (lf 900812293779554344) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1712329) (lf 1144024266984898632) (lf 1712329) (lf 1712329)) (node (lf 1108016365720846502) (lf 1062963873282097232) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304359002337) (lf 7305793462074738245692) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1335443) (lf 9482770506747171569856) (lf 8191345275000580702288) (lf 1335443)) (node (lf 7315365937) (lf 810743599766863918) (lf 7315365937) (lf 7315365937)) (node (lf 14027432133) (lf 1135033560404557926) (lf 14027432133) (lf 14027432133)) (node (lf 8121098313) (lf 7231844330904412749838) (lf 8121098313) (lf 8121098313))) (node (node (lf 14161240211) (lf 3260741) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 1135014320964337722) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443482325) (lf 8855446067257749012544) (lf 16443482325) (lf 16443482325)) (node (lf 70926084202605) (lf 882786895388868628) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 8043618172539944263818) (lf 3391869) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8389107765) (lf 1117010364661170262) (lf 8389107765) (lf 8389107765)) (node (lf 1567320846287716436) (lf 936847138313863182) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980549813) (lf 7674728328156437577760) (lf 16980549813) (lf 16980549813))) (node (node (lf 123705863938201) (lf 126454307315814) (lf 123705863938201) (lf 123705863938201)) (node (lf 565315) (lf 783718704608559144) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 135802302988336) (lf 17248821469) (lf 17248821469)) (node (lf 9335178535360133824700) (lf 999913472794427434) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1368199) (lf 3277077) (lf 1368199) (lf 1368199)) (node (lf 104465350049934) (lf 1035935128356700206) (lf 104465350049934) (lf 104465350049934)) (node (lf 7449731087) (lf 9298239963929923944478) (lf 7449731087) (lf 7449731087)) (node (lf 16040943843) (lf 1152999578522697742) (lf 16040943843) (lf 16040943843))) (node (node (lf 6641530511650192507012) (lf 3260753) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023615) (lf 1080971125838446656) (lf 2023615) (lf 2023615)) (node (lf 14430036119) (lf 9298167929425630068808) (lf 14430036119) (lf 14430036119)) (node (lf 141303419363565) (lf 720660605593452570) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 990895282651873428) (lf 878297595049787416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 1144037459983581280) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 738675004706947098) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712114361) (lf 9445732852826087604256) (lf 16712114361) (lf 16712114361))) (node (node (lf 6778429477) (lf 864777999202385950) (lf 6778429477) (lf 6778429477)) (node (lf 8412670172895966150788) (lf 1080959578550435886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 122057803939888) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 891820483057057840) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 900812294652477572) (lf 3457321) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 532529) (lf 963877534721294388) (lf 532529) (lf 532529)) (node (lf 7584096337) (lf 9150666016837537234984) (lf 7584096337) (lf 7584096337)) (node (lf 139104127590605) (lf 7674737325460087685134) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429708439) (lf 3162463) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1080973874818842696) (lf 12953526453) (lf 12953526453)) (node (lf 14295834777) (lf 8855473100950141190230) (lf 14295834777) (lf 14295834777)) (node (lf 2056437) (lf 1062934181702926362) (lf 2056437) (lf 2056437))) (node (node (lf 105014166282383) (lf 1035911486507892760) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 1144040758518464614) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194702) (lf 936847139521822752) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9372081034554964132026) (lf 1153011673150652452) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6912548903) (lf 1116999920575774750) (lf 6912548903) (lf 6912548903)) (node (lf 4899528773) (lf 1135009371148746810) (lf 4899528773) (lf 4899528773)) (node (lf 1099004218327990436) (lf 1112518863486812228) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 70926889590897) (lf 1071971067906097200) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 401423) (lf 3522871) (lf 401423) (lf 401423)) (node (lf 33538930286613) (lf 878307492936286266) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 9150666023434607001652) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090855) (lf 693635709294297108) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1253525) (lf 3285391) (lf 1253525) (lf 1253525)) (node (lf 105016045559963) (lf 1080980468130512980) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087579) (lf 9150666050922397696102) (lf 6376087579) (lf 6376087579)) (node (lf 8389599349) (lf 999887084515049504) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342749209) (lf 98966516621364) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268019740704) (lf 8855220865286147522584) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010214945) (lf 16576282666) (lf 70925010214945) (lf 70925010214945)) (node (lf 139105067180221) (lf 122052099309610) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959808043) (lf 963862688562855976) (lf 3959808043) (lf 3959808043)) (node (lf 1486246157188972610) (lf 1117009266290393172) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7584145509) (lf 999920075568562268) (lf 7584145509) (lf 7584145509)) (node (lf 141304358969537) (lf 9445723861019995635772) (lf 141304358969537) (lf 141304358969537)))))))
set_option maxRecDepth 524288 in
private def p35387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a5c3ee8b0b0e2202944264e97883212ac208855f15e62cac59f89cd014a06f42a38e96962f2c5c599861716552c5e166826d031a1fc40768aff168e211c38880a5037a20c44368286961f006c0048aef0b6e0f9c5054aef8b6e17e252ec6830bf5284e490886c93db0ac4156806700ca05bc2ca8178938f1d6c3e1495385620ab4033806502f605fc0b789c6929f077c0ee8afb145e17ec877868f15fe1f6c5854941907221d415442a58e5e0044004894f0e860bc4866872f129e1d0c4a082a7054a0b9417882eb05920ab42598b1709ba13445778a5d155a254c5878711014a284c3f487f10fba06341868b2316362c9c142874f10da1f044188689111e27b258bc72f129e1d0c543c2f12179293e58387e9155128ce53a87e914a5253e0048011129e134426a805e93ff25bc3e7896a93f7006c00887c10f861a2434184bd218d253e38a87130dbe1cbc2598b13164643ac58787e90fca1f3c5568b1b164e0d6c30287c10d062c5a4a0c72f09660ab416482eb05e225044a784c709b22ab44a98a13161e0d0418687f10fd21f740c68b1b16462c9c076874f10921f044198689112227b64fd8a32929f12cc4a082f105d60b2415682ab0e5e019c4f6894f15de2aa42668af30fe21fa43ee818d15fe2c1c58580ed0e9e212418487c110662a0c344889106820c3451789fb84a20dda4a0c2e505e20bac16482ad05561cbc033894114a629742668a610fe21fa43ee818d14da29d453c80ed0e9e211418487c11072293c344868310ea09bc1a08a1f14d207744f8c72b055127b600482f105d6004438889ed0e562a1c05289f104da0b2415882ad00ce01945568a13061a0a144368831108e03a40bd817f02de272a4f6c2eb055e0ab4259806513f627fc5568a1313da077451982490d0a1a3c58d87db164d282e0e785de93f727ec1788a0a909b09b43ee818d154203a4186884d050a20d44384a8785e20bac156872f1292257c4a984cd142f255c85a87f10fba258c4b7874f0d061f024fdc1df13f627b44ff8a13855a0aac0338a8706121d6c3aa8b270fa22c8a505c011001227c458b49ff85e2004400489f093f70bc4175801100122ab44f8c4d100bd27b6388826d05920d0418682a910ea20e4435893d83720a0a259c06714261cbc8748a0f21d6280c50b89f3216e1f743898a1b0e861d3c15582ad05920bc417287c30f820c2449e89ed0a7a1a2434189f1031a09b44f48a0b06821cac0f084b313fe131c2ae89fb1366029406680e913ef0aa482d884489671cac06782a910fa20d44679049096627ec1e184dd13ed285e8758a0321d2283c39780670036004417587430dbe1b9437e87150e261c5c38c8a07142e27ec4f687cf04da286c1ad87c30f820c2429e86890d0627c450581f10e961cac2d982c7019612f44ff847320c64122877c1ed0d0a17ea876c84912262242874d0e9140643ae27390a2a1d31cbc3f887e513e6285c17590e78e261d0a872c35b0e9e438e86b87c2a1c3004400490df89ca017286ec3310279436e37982c6a1b31d3c37d50d7883210440338065003a006c00880090ac2034c0cb816ea1ab1c8c14e50d38206017a868c16f0ac1433e27390cd89c6017a865cac10fe22cda864c0e3058d431e0f882c69d670f0c75950c5906a2132861c55d02f1430659b841908222b0483f87e90e622dbc3a787bf0f820d9c2b050bf84ee1cc43ad86faa17b0044004805ea17706ec0dc8a64a17309d414c429d84ea0a7285bca1713e61fa450150b592ae25ac3f48948a167004400490b181fe017a852d0a5215f083c1128f80a15b089c7ba50ab869242a60ff90a78e960be613782f8a14b3d6c10b8f40a14700440048058a14324ac464509f8e9e1f02122c01107b6002402e424384860aec122509d8b42426e07d8133035d42660549097913e20fe47f883e8f43141c08e429784ea0a5a3cec7a10dbe1e7284ac2770eaa0c1a849c277060142461a1837f0bc70aa482d888c8bbb1ccc0f585bb0bed0e6e2ee86e10bc50e5e1cd82ad072d423e6528cf10fda33d2682cca91a0a1f44683508d8e421762845c80506b61f0a844c4bb07a523ce4508629105b20b4479508791ea2276485889ca10b0aec1c950838e5a12ca11cc23921030aa4433891310f10f561d283d4a0ff2dcc59b87dd158141f617382ed035921a64818868a0f707a42fd40d381aa034c2b08419004941e60328076a0ef019403a807700ba016c06f836305da411283ac8ff11b141ce31c841ca0e303e405f506f8a121bea836c6c10c721992835c5db0d8217da834c44708d5419e286841ca0cb0bb40fe50638db6232c830c921120d229648c88a4a0bf0054006805ca0bb0aa4435905b925621d282cc4230d82415e222846aa08f0d9c3a79046a0ab03d4163505392322142828c44700ed11c6203840f08d111be237840108e1413e15182a706f5413628b87090edd23b647788eca0970d0413781ff061e0be2824c473095d411e39885590fee1f0a822c73303d20b1a821c36106114106229807a8397070c0e58024a07f0d140c3837ea07b1cc4347903b83da17f281cd03919fe185c62e50398bfe181462f50378bfe180c668503583d217da673c2cb04da06fc18c828299cb40d4672860719cd40d6309860119d13386395872d19c131861a0834318c140ce165830d06f1) (ReplayFast.packedGroup 6 0x3dac5b790bb018a031c272813d066242a48658b62a15329c41668b030e2242ec051826d00ce006400480c7027a0c2c142886b1072218c7b58b6f06622b0412d832b15320d0406284d309ca4304336907f21522d640ef8689148607fc11b50bb80ce42de09d89a6a153019c00c8009018a031c27284d3027a0cc4860868320fd3dae5388b030e2209b403380190012269c09d813d0146031418584e509a60a1459b8b1f10e2145c2398835118e12426c7c2a5161e019c4d390b30275282e00d800914152c3e08190a2950f1c6c32c8a698bb21bbc3cb4875966e2b04865907f21821fa45b1868316de2d643a7871d0f2e19643028b4a853f0d9c5874245854a12cc03389a71ed6091409d813f06660cb45b78ac10fd22cdc0cf8a6912cd09167b582a5134e0914570887504ea12cc20c8409003600246c785a1026a14c438f829b053e0b7c865907f16c61d3c54387989b1f019c09c8d8f06160ccc193832d09ca132c2c48b6f15322b044b38b1f04b60b4c1a087d1019e2dcc85489dd02fe293a854c06700ca0d9c0ba50639062211c075505b966e1064208806705be0e541ad835916e615944ee854303023b1e78c8ec705ee3bfa7b5c2a51ed6269a821c71f0f353dae05a90a29d2b23441bb8e93906e22526eac10300b1363e20c840900ce04ec09c83330a61351e2db85d894d30b64033813b027e05ec0ca81a1061627745608345019a096c527c377146743b407649fb9226212243ac011001221d426d84d700bd27c61aa830090eb1c9413a82a509662cdc5198b1f0e6a131423a8ae110ea2b0483f87e916de1d3c37d86110c3a2d642db8b4a90eb12cc1528a33163e13244b382d90e6a293c5b18b370e4a09d416f8afb16de1f3c5b9835b13f61d6c54c8b0f13ba03340c080ed108a20e443a89f10f8a1a0c3448b5914861cac53449f18eb62a6458789dd069609bc3778735097612f43dd85f5058e2d640ed89f0961f019c03280df21852bee16f872504ea006c0048afa94670a945278b63166e09d420c841100ce12ac51982bf0dce1cc4184855f16e641fc54c87cf0a7e2dbc6c78d47065e0bdc6ea4a4f966e1c9413a87e50fb2432c5b78b7305be0cbc3a7829b09421e6a519c2a5166e1c9413a84b30036002451982df149e2dcc3e78b6f15f70cbc14c829b09422b963ce8a878cb2074a527ca4f214529a613782d905be09d40ee8349055221d443b8839106221144418a69072a0a6c0bd8a79814603a2534c34906160cbc8548b6e949f0d6c25584df21ae2b843e286830c222d62519c4ab166e09d4560907f21821fa43418b6f16b228cc4b384df0c222b82519c68914860d0c3418b5903be1d3c169872d166e019c067818d01da211441c887520860aa41378a9893ff0aa443a8839129f211407642a580220024152876389ba138402f42a5909a1d8c15284ab0e5e12cc20c841100ce01948758a6113fe1c543a182ad05620bac5298a330fe21f745368a790cb21d3c3cb87990f86253c86849ff909a2984255801d00321064240872f0836006c53289ff0e860aac15682eb14a628cc3f887dd14da29e43a786fb0f821a0c2de49ff8e5e1b7c3898a3314ea1f943e78a6d14f20d6c3e086830c0a29a24afc72f0e2a2bbc1578742909b1cbc38c82e50e851d8e0088009219e006c13e80090e5e21343a1871503aa1c5c38986fd0dbe12cc1528a4f0ec6257c5838af70fca1f3c57f8b0b06b61f04341860515f5257e25982a50e5e21343a186fd0e2a1c4c38b801b04fa00240ea8763149e102420c85310dbe0b34255801912be2d3c3e78b5306b61f0c86b80c512b642ec543495f8812106429884ab0e5e18744af84e915ca1f3c574835b21c5257e0de82cd04fa006400480c5150e25ac4ff835b0f821f944b186050d06257a543c26d0e5a033c05282871d2a21ac2b78839150d1d8e20484190a62007400483bf059a09f4136872d00322bcc5958b3b08e606f430e8ad109d203144ab80a5050e3a54749886b0ec617044824a4f859a09b45878a4f15e62cac59d81bd06360a0c4368831108e187456884e9216a033c05280ea949f2c3c16687e9149e2d3c0de8f6b216a13a430e8ae49ed709b406780a5031a0a1c74bca1701d12c5e4908846961f102420c8531003a00241df827d00322aa45588ab5158a06f428b8f6b075a2a9427480c5216a029474a49059072241436d4a87919241224a9d0a11089253e20c840912a5213615284ab003a006420c8a8709ba120427182f10e7e0bac15882ad055612cc166872f08361044204806700ca006c008884d07b22c3c4a790b512ae1fc43ee896312de1d3c37d87c30b7a158432c816f0f2e1e644a9c1350a65253e15782ad05560b34136872d00ce033c58b8af3129e254c52787dd01da2c2c422874f10720c2443a8a8306820aa258bc0cf04da1cb403384730e2202940758845108e20e441888c910da2314824828509220c2c186856f21262a2a587c72d15522ac44a484730e22029406780eb108a211c41c883111922314824856f0921213654384dd09c60bc439f82eb05620abc15682ab09660b3413e826d054a1cbc033801b00122c3c0ea83ef0bf21bbc184884d1552252455a8711014a033c0de80eb050e285e5098846909b0064004827d018a0b3425584190822019c0328a17019e2c5c52e855f02f2)) (q (ReplayFast.packedGroup 6 0x27745218ac102fe09541878f06a17b1fbc4df8a27030a07fc1278ef6a1472ac451b825f061e07fc7ba4afb9496091413a82e10e3e0a6c20c841115ca0e5c1c980fb057a0afc1ac856515f602f409990a321771bc43cd50a389ea13bc1f784c0a0b70914525827505c21c7c14c81c90536019c84a841b08321024332879d0f3212843a78533164e02d4099884d16662a6482d896694970914525907f8e5e3d9617790e69b1f1f0c88b8b5f86ca1a52599cb5f16662d8c3f78abc96bf432c5af87eb1561292e52582451b1e3d9459b90cb0fb20b9c5078b729ecb09145938b5f0fd6286c5584d8f848a2ccc5b187ef157a0b9c1c9835b164d2d7e3f687ef166514a638d8528949709145258b5f1436363c4cb89870fde269a6c7c067003200246c781391d0303fc0624d8f820642ec2774b5f9496091400d800915ca0b9c1cb839305762bec0ce84f503fa0fdc367865903ad2bee86689a695cb3a0483f4a4b848a019c00d80090e3a292c297879b0f3a04f4373874f15f62b9474082e7164e19640eb8b3f87260aec0fe4b27a17a1fac3ea8b6a95f72bec1224ae580ce425420c84110036002459b8a9914e22dcc83f87d903262d8c4ee85650cb2150c5a581d7037e0c4c7b24a4b8e3a09145258ae5134e1cc457d4ae5848a2b9483f8b0f8e5e2bee177874295cb091417389a715a31cbc3a14a4b940643341228a1b85ce283e1ad83929407265c3f7898693e7106420482750e3e0b8c14d879b016a232605d85328bb743ec4644245848a176c3f787d50fd62c3c88e90e121461064208806700ca27cc5078a0314361894307861b15d22d7c5a984d30e6616dc38d86590abe2c9c2ec817107ce27948778541149606140378e26941f283c5b5910b09a6363a501c2e906b60e624f9ce81157a27cc3a790e28bb7447487090a3048a006c0048a0321ae2b4459f87d316662b94307861b165e2cac2db871b0cb2073c2ed4ae5a1c20914851911d1406435c5688b3f0fa62ccc17484190812006c00482750e3e443457d832f016a0a642998ae495a3363c269862515a1435e12290e1140644747408ab10e9e1fb459987310c1e186c59790d7165543ae38f829c9d033a04875512189a611a288ec24521c2447488fc9970fc226aa88ec24521c20a945bb835b21460ba40ce8398a2370d8487a428584da019c43688c5050a12441858515027921ce07f813a906f20dc439511984da0a1288bc7310e9e1efa88ac24f144d2c2e58587d71551444e49088c4a1c34384851511180ce01940b880d50ab205bc4d783590fae261a887cf6b01d5437629681a121b9443613a832f05be1c7c14d50dd80ce4372885c6210c4a2b72746c0671d1a04fc4c34e8d814a3a32884c73315dd441e033801900120304062833302794406033813b220144162969103930e44063eb89aea1ff019c09d89869d1b261c1998a529cfb019c0328e071d1a053c73e50fd857a1d3c398841100221ef434185b108ca1b041ea87970dc61c7426084f0a1f724ac4864b6796ce1f8c3ef8abc96cf2d9c3f68ac490bf240c42f50f987320abc11f50f780ce01942ac8170a1eb019c879c2770eb60c22878c0cf019a272a876c17b01d92c8e06780cd16460a7c4f050eb95921fbc59f50e9912243964898910a1c71cc4307861b15722ad486bc6830b6e17dc15d87c096ef2ddc59f87cb16752dde3f087d516ed43468688b330fc22d9a868c7df0fd62cea866c9970faa26ba863c68f0491430e38d879aa17b2ccc3e98b3ea1770a7c0d650a9830226fa831c0ed1ed7431448a4e818faa1f5c5584a0b8d12090a4f8c06704ee27c249ec74f0f3121d613a82df053514a632c87988967284c48742a5854a2cec3f18ab0854b1f843f78ac4848b019c00d800909660a941228a7104da0b3443a85151ed624f45058529166e3a04250852f093a04e45b7830b0e161fa45608323039e2a640dc874b050621bc41989230ee6190c327839b16953a0659b896714e210642048067003600640048b03018a14c4052813906622b040e7818d03723a02294c96714e209b40338065003200242c4852d0a5205c45b78b03018a277438580a502720334185828510da20c4423817d01d1282e25982a5048a29c443a8f6b127a019c8318875215242ec152824514e22dbc38584b31ed624f4166826d0832102418581b9050621ac4388839106a232446390bd0a62127c26f8a0b15c142f628a806700ca162426d84e5099e05c45818ae1163e2774396847301a212c41ef848ea1771064204801d0012127429884e5077142a625982a5048a29c443a8f6b127a0b34136806700ca14b42978b3716061c44854830b06620cac560907f15320d040dc825b050621b4418888f06ee061c4ee90b381aa0d9c0b750a9854a019c7b584b3048a29c443a893d20c703fc09c493d859a09b4033817b0b4204d459b90a3032206744ee8ac10fd20d141328b6f0a5e42545818a990e220c341bb888f106221b449e4f6b854a269a0bac35902dd05c60b882bd02e9282e308861d16b22d2c2db8a0a90eb0a940338b0f216e21d48594d8f8e62439243ac0a31b1e2c3c25982a5048a29c4166826d00ce006400484df098a259c05f8b1f027a033c185887506622dbc385828520c621b243ac4d7098a21d26c7cb0f09660a941228a71059a019c00c80091b1e) (q (ReplayFast.packedGroup 6 0x2a1c4f94ab98012102400e83db07722a1c30c8b5294db1cc4341907a93e7183430c8b4293470a7c26b84db12c70044004805a906b0d8c866452783d217e214cc29f0836102403382571d2a2af414c84d90e3a136c29384d709862d8c4b18b1b05ba1f5c0678b6b0e9e411c3cd879713b20c2c0bf89a3066629b43328705106a165409d80a313e520d63a787310f862ae415a82bb16b10a6612b829f053214b44d1429984ae2bfc14f8e95157a019c7b28299027604fc0bd8195033e0c2c19989d912c629b416a80cd0e2202944f942999eca095c122829f1d2a2af420d84090032002441a819f026203143ce827505c21c7c14c81c90cc920d60518aff00ce04f4883830b0666139c27284cf14da2d8c56e8b1b05961c4488c87270fae11cc142887116d620c441a90471196231c4ec8ae507be124a7b2c25713453a5e00c800901f6030274ad0dd13452cce1ab90cc84af091412b829f21ba019459987310e9e0d6c88d9047211643342c8859512f6260c4b9806f03fe386473ec08b1c712cce1228257053e41fc86e89a70fa626ba41cc71b05ce09d419781c90531095e12b829f048a41fc56087d3159220e438d861315692b960688473096120e683f8ac11072187c552483989ae139441c85890b2a441c87f483989ae007400c8419099612043a78731083610243e18ab9056a1bec2db8b2f0a5a261a12bc29f048a106400e80190fda20e4398874f22363d9454c834115ca135c27284cb1606259c58f848105aa033c39684731b1e1f0c55c82bb06ce0d944ee8a4302fe2ccc12b86e10e3e17e453883c1061a3a542584d8f80ce16242ca9107216d2cce3988f650e9e106c20487c315720ad437d85b7165e14b44d34b2f8e9e19943cb4ae58e623d943a7841b08122b940f48b330b4216543e182b5165e1e5c3328b598822007400885b715de1bec25b83d2965f2b8438d8b2e96672b94570874f0e62104400e80190022002487b89dd166642241e987c3222e130c26784b7056a17c458189670df605fc38f8a71018a029473e4b3395de2cbe30a8b4a95cb2b843048b5895731d3c398841b0822363a501c7310aae1f0c15e84c090db0b2c5818067163e11cc673886d10e220c441a888f118e0ddc249817b014642da4f9ce97223120e63ed87ed048a41fc5b9429f848a0a7c41c907f166520e614f824505ce27cc38d8ad110722d8c5018b269073091417389f30e362b4414f8a03164e20e2501c41b0822019400e80110e621d3c1ad87c3213e433434a81e915de0fbc84449f393e60a7c122833105ce268c5018a5d8e5e439a501c9a70fd6184c595486796c620e65b987d9166d0a7e4f9829f065e0cc412282e71072006c00488670cb2075c0fe81e9133618044cf48678d8e1b3a431c91310b51b1e208840909770fdc234429f9072091483f89f315ca446c43183350d8e09144f9883920fe2b9414f82bb06ce218c25d9115055a1d3c597871b0cb21e5c2978ab9140613aa363c24513e620e4032907f15ca2bec88d90bd053e0aec1b38863097644543a784190822102488b8561066a2cbc38d86590d8e1e5c2978137224243ec4a48ab1144e26fc0c0886689771cc420c84110d06297488b84bb0ac1430608181a8853f091483f8ae50e9e1cc441c89f3083610642088409003a006c00c87c10f861a0c860829f0ac2057488a827505c243d41638481093207e48755115a0fe2b9488d874f222a0cd214fd0c1048a41fc572874f0e621f04341883913e60a7c0d59115826a438459750c1803600742048419083609144f9907f15ca1d3c39887c10d061f0c20890c10ac212d455c90f58e9e1cc413a871f21ea442e37d86590b792ae6122907f15ca1a0c336911b217a019457d874f107227cc2088409066a2cbc38d86590f2e1b3c297813722422ae487d9114a1eb1d3c39882750e3e0ccc37d87970b7a14cc24e81c907352ae619a8b2f0e361e5c297813721f62ae451381e121e943ee03287ef14c22bcc4ab89cd146e02940bf806f1c0d43d6137872714a6289c4a489bf05a201bc1a480cd04712cbe59787ef21af2ad43008ab8965f2cac3008b2ea183091483f8ae500ce019414f816f05620b0406a84f31407091441c89f3003600240fe83f70d9e19640eb88638666280a41cc24520fe27cc185806700ca2cdc86b8ae515821d3c57d8a4310c6446c85e90c113ba0d9c0b780d512ce063441c50c1848a41fc59b90d71582061c431806515ca2bec8608a42a1c7125437d50c180ca219e0ff806f1c31218e122907f00ca435c5728afb14861d3c4f9830b02f6438c1998329217a06ac41cc1ff158209341a18ae50e620a7c1b390c1163e1f0c33686830e5a14f45ac81e1046e218c4328867107220c4419888d110623341bb904b05461b5c25750e3848a41fc86b806515ca2bec52189f314e2438c0d5836721ea0cd2871cac1059605ec1a18ae50e9e0c2c09a832b217a09341bb888d111e20e4418888110da412c3688ce71696438638d86590f2d435e122907f13e60cc44d34eff83fe3bfa866c1e5047d432e0818398a1470044004905b8206016a57dc3650d12292e0f2824893e7292c426905b048a292c13a82e10e3e0a6c0339095083210240328afb0e9e286c4f9879b094214cc2778133053e42f450590a2a17b2a6453e87ef1515428e85190bd12ce) (ReplayFast.packedGroup 6 0x428c09d45c5803a102400483bf083214c4137911b053e1d2c4b18895112e249c2e28a2f15ee2bcc12a87e91f96170c3b645c5912a225c49385c514c21fa4826496386f60ddc3f48255146d17161b5806711222254489889710de249c88c8283014602942e290b50fd2040c09d89968b8b41343b685c5165521b644a8897124d20d649c911b00ca2bec14f883510da138c26589631532290c4b38b1f061e095416a80cf149d258e88d829f05ae20cc54e8a4712d62c8c1878255149d21b60328afb127220d44b148338fc620ca41ad11b00ca139427390a321ee20d44c387e3148e21b44f0498780ca290c43689dc906b20d44c38a429273019457d801d002210440bd80d321ee24e427284cf09ce0f4c536818313c2272c4db89c313aa277412a83c30fc63f5a069c17b00ce007400d80090022104403289cd02e215741b3816f01a627b60c4818f12ad27360c1818f139924e60c18189127126be07f805a9347244c4374993814a4462440c92b1101261e0328e2d1e0a08ac78b4935830e24e2488c17f031a2732424cb3b031a25aa41ac29f00ca38b47828f17106608ac523483385ae1c9c37f873b1222244c448831d06f50a7e1a0834314450a160798285214508c61188940850b268c00e801908320a7c26584810532091407985ab0b2a168400d80090d9a1b3c32c82850e621d3c34187c314a60ab415d883183ae07f2142c0f3053e20d40ca8299048a16ac36786590d9a132c27289a3050a16840bd907f003200241f78831018a04c438f8a270f361b9c3778527109224d416a8833061e2a643eb8aa09093435c56048318836104403380650036002409f830b06660cac0eb896f0d3207a40fe82c910662b044a489bf15522b243818e8d06a620c2419c93504be43c40768849106622441bb8347068a27924b7c1e5047e0ab40fe48358532091414f84cb09ca268c07982850b5616840bd8065034a27b482383ef106a25ba4bfc363047d25be83f86cf0cb21b3420d84110036002434c873303d2149c0fe86e10dde075c3cd8a270616261c49a82d504be260c1a08377112220cc42480ed019e264a49ac9670fae25ba431c0650e73382c0408ea2850b16ac2ca841b0822006c00490dd05ce3a5c88686cd0d9e19640eb81fd05760b0c0f281e907261a643bf908a81e703cc14c829f048a0a142c884650e722a9486e898a8e73019c0328171138641fc57087d703062ba457d886d14550a1607989a3048a0a6483f829f050a218c39c89af126a13940c18aa48e73019c03281710b6214b439c493580ce16244d79107028604ec39c42858832104486e82e707320a141ad83590b6215a4265898a90c7091414c80f3134641fc14f841108120074008800912fe16244d7886307722a945709089150e1f5c56a8ae914da180456c48638286162429e84190822019c03284e50996441c6c7856902761c9c57d898f130e24d44c9897b068a0334037904902a2218c46649af8b12019c4f984e5220e04ec4d749f3954a2b844e187d7208e2ba24d7c589220e363c4c38973208e44024bfc065053e019c0b885b10a5a25cc14f85b1053e14b4122829920fe01944c389a7220a2bec4bd886d80de095470d40f393460a6414f840900ce019400e800907b60ee407985a10b3a16242968171050a1ce44368e1f10e7020478f486d853e03cc29685a1048a0a642ce828520fe268c4d38009081200741ed83b9131e261c1d687d7133626bc32c874f22360e6c29481c906691ce64c3818312e50a161cb87950d9d03ce4d18009081200741ed83b9048a0a6483f829f150e03cc5818b4b075a0a145608739134e2c0c3868067027a04ec18583330656441c5388a99099e0d0412f886c8e7300241ed8011134e067c02d4285a0fe43744d340f38e720f6c4d1829f048a006400480f3099e0a1443990dd05ce0304851910d00ce01941cc897f06b20d5c1aa898f014a25cc4bd898303fe3a0c73f81451c1121ce14f80f3099e1cd44d18245053241fc0338873220e04ec4c391010e9e155c3e190fd222d21ce1ed90a2850b0a7c07984cf13460024204801d07b60ee414c828512921f5c4b78557222e1a0c4f94285a1ba24d2079c3db1346091414c907f0832104427882ed10e605ec079828515ba15a4881839906ae0d544c989af12e625ec4c1854703fe093c7bf4a538836007400d82750e3e442c3cb4a2780ce0ca484a4285848a0a7c4d1907f07b613c40bd911081e7091414f8299134641fc1ed84f110e605ec2088011003a0f4c033806521ba04f409d830b06660cac05180f3050a2bfc823816f16160cfc1b18703157220c63eb8a5314fa289c88c874d03fe21bc17c883311090a160bd83db0822004400e83d3155a060c06880670276028c09e83330e4e2aa4529870308e60a1441888cb2092151c55c4aad83062ab2439c3db1346091483f84f1053e019c58d819f10e52bfe1ed8411002200741e98aff137d2c6e12289a320fe0f6c27882ed053e10642088b1b03460e641ad835906ae0d542b48993135e25cc4bd89830a8e3bfa58dc3db0822004400e83d31346091414c800908120ee458d89f30e6607a4577861915692c6e1ed8411002200741e989a3048a0a6457fc7d715712b761ed8411002200741e9800908120ee456e4ab98012102400e83db07722ae456eca6d13e7)))) (q (q (ReplayFast.packedGroup 6 0x9e4012468782b6057c163456791ca23e22b1c567081a158a340c6870d0210724c1c73106c2271a3e1c7310f8525ee01583f50779259e3a387290f9a19cc3d4494984ea02d4171829a928b019c0a2c277028922de32190a490df2d9c5608b6f0fce2d8a431c5a10a6d20d62c785368b8b22dc1ff4301913622ea0a2c35f060103ce4a280f30012004400c8065028a06840d1805b00b217142d084d707ea3924060898f1c86122c43145c58e8606840cd85c48e8701945994145928a0514079841908121d0c41a853702060a9400480110032019402d83f509ba2134062886310de391c7248579132d21be0408fd91f82122c4c748358e860514079841b0812006c0048011033a0164587884d0e2a075c33490a48e87251441a8145054a21bc5bb90d122361d0c4a48a9d03fe291a4a4c945028a0a944378b7721a21d0c88d88350fc2259c545486f828a0a940798b6f166e1f3c3f28b7316c6446c3a18a99148621bc4a44945928a1b1a437c065032621bc4ee4949a23e269a4a2c5ab01e50bde0338065106a0bdc70980811db120d60328e3501023dea0a2c0f3071a27c441a8145153a0e1c004801100ca26ac0ce819313c201648668a4710df01bc424c1ff1c6920d6204841100ca39047ba80811f6616bc23686c5042e3ee20a2c0f3071a27c40a2819310690516079838d13e2051441ac317130517164b9806f12f505d6362846c828b0e3403381a1033a05141098eca828b27c420c8409082217140a282f7151605d454c88150ffe11b454a85651542117c2a18fda82eb27c42e286ff02e9171618b89ba82eb1c9c4f887c901a6051417b8945019a0b74831873a828b1064204841100ca38d40a780811efe3dec53a856481e703cc0a28819102e05d214fc23f03da1a4a0bac0d31aa6019470d80671d82102420880811e1a165c23581711e220fb40a789d913ba18843038613136621bc4ea414581e6051406980651c36002400882a5106a0204786817513c227943e687cb13b22774232825789ce016a0bac0d300ca386c0408f0d00ce3b040a785911e2105161ad880514c20e62079c0d300ca386c2048411010212ec78640d3881210440bd829f01a6051412b85c501e627840ba89cb1446289c23645c58b8a034c0bd833110920e5a2e2c14501a605ec2e28849106a25ca424c25701a61024208880f1091171614f89aa84af0514069829f02f6095c07989e11396165c41a4257828a034c0bd8811106a0e5c5298325136d051612b814501a60a7c0bd89490b8a28ac529494982f605d44a483310ff20e5a4a4c18516751716069829f02f6437452389cb146e165c1cb832303fe2a7212bc0d3053e05ec4d58185146e265c408839714a60c944bd81ff130503ce14f817b00ce01940b8825681a726fc20c806702f60194079817101a610442e2855f08122ac44e5818b08d2134c4a449bf80ce05ec03280f302e2106406984110b8a157c20489cb224227b2424c46d139517164e5817b01e6019c4f9429980ce01942e240f3853e05ec14c82a5109203cc5624849854a0a7c0c1817b01e6278214cc0d3083210444f48565028a27344df40d3939605ec42490f7053e034c3fb859704af05144f040d384ae05ec42490f7053e034c0c189e081a70a94069829884af2124069829f158a2af43fb8257054921260698a1f1395034e14f817b00ce019406987f510022b1459d8187109242cc4f040d38e86446c0bd80d321ee29f40c189b7946e29b44db4a7d854a0a7c53e40d3854a0a7c0698a7d850a2b1214fc9cb053e1b1a53ac80308d9255e0dc8f40926b019c032835901be05ba488c935156224444ab493594ea24d44a44a75831a42a2538c4f309da1fec517c717161d05d620c8067082201942b2855f097a05d2513c35b10060e6250fc409082211b214fc29f144e051214fca1f02f628bc14f89bf14a626dc51b8a6107320d54536c1ff13752986004801105d22966173805894a701941ab90f8946f019403e8e34945f287c14f87610836102403289cb0b2e05144df881913b2199c326807d1c990bee13782fa9457165c4e54a278b22272a511c06700ca0ac4156816e906b019c0328834853f0a7c50fc9cb00ce05ec4f9c0650b2205c214fc9e903061d8414f49e98b52272a495c88d125324ac49449cb80ca01f44e1c08b1c8d0516033806513863b740a28e4a9387019c03281470292384a14fc2a50fce1f444ec829f13c9261e27f814f021925ae15e839892cf07fc51b496383420e5a49cc0930219226e48d889a854b0a940328e5100fa24e2437c1e915de274241ac35907320ac40b745c586c608fc160816e853f0a7c122883500ca394443785c512733c5c2d5889581023f82437c06500fa394241ac29f0e86095413289e88b8b0a7c2e2474380ca282a2e2c24504be0a96032886e853f0dac88d806515f60a7c49c88350b8a258c1528833112a291a2e2c83500ca2bec88d873105de21343a1871712d6259c18782cb0b89259e20484190a6229d45308a5912ce287a4b5c409083214c454e8a2315062a2c4b3c2550a2e1fa47f4496380ca2dbc59b8a430fd2225612a886f9ca202043638fe08b8b24e441a911b00ca2bec14f87310832102403382ef109a1d0c37e87170e2a14c42e28a47160e29d412a83771122244c4379119014602944b589ab09d2) (ReplayFast.packedGroup 6 0x44ce1ae8246a2630b9c0fe512f83820092896c0bf0e4a0302895c16108a226fa894c45300ee1a1c4df51278942030a892c5a1034d448e2d38536878b10dc2f683c4a24318f488fc63b0df544062149100930f024c4c3511d839e074c2e9829aa22b005402c511192021bec31e841ca21718dc43e51078c322ec2882c87d11c1440e1d184270839440633286690f121b32835c43720d543fe25b8480935700bc4d550e7884e439a87ec4e1035d032600f81d28187032400580c2a1f7055403d50f98a1e1bea562c78f0efa240456286fa9cbf055472f50f791c2152a87ac44d20f143c61ef90dca07700ac81d4b63886e2d8a877c3f500b543ae3c186faa1cf175459d50dd8b8e0eca86bc02b020640ea868c48b0761433641288230e9e1f1a85ec3610eb61f1a85bc8b3108d42d62db85f6a15310042078664a13f01d402182c6a133215c1ff508b892e128c37d508989f6044283dc4f90a3541560809054a0d7171c1ef906aa0ef229444c506b876617b444c88a50791419e84c83b09f133ecc1058f88a0c318ac0dd8626a0a31c743cd5049884e00c42ea83f5077541067b28938a0770fa481bc04100b540d63da855ea0670b1c813c0d901ba009280ec1570242233c43150198e4212a2322c48b0c8e191480ac51f11b22dda7b2c85116ed3ca6009805a9e0b226427d88789dff113c8334e978082009274ac82f0b893a3608180609d07234c28d4e7f95c2016272fc1251551363e1bd8883111d339e1fa806099c32224499485d824a21722e7c5cf0bae1bea485c50d12152dde24583b496e7239433c4b6f805601041f4805c8007414c27d810d000621e25b5c4fb16cf024c0884b638bda0f22572c3c90cf22ab647288aa9553025c08e4a4781f22ab2521c44b07a527ce22989be93cb114c03c49b38206069a490c44d008e01ea42ec097018106c60d8885c923f1134023807491e70e7c479491b807641da48cc5b720d5244e2298aa89217113c4d94909889e27ca483c72d15c91126224908887630e7c1d843b5873e0ed21d7c39f075d0ece1cf83b285fb09bc17e44af8e5a12ba481c72d20911cee393873a89631cb425847ab8e521eaa3d3c7290f4d1eb639487ac8f531ca43d443c587420f121e4c3a1079123be3009036850709b4141428784da0a1a1e3c3a1078d237e1a09032919f09dc4f24897948e222e2178a429113225c444484f912e213a415c913105520be445882e90b3222c42c48439116210a43ec91b10f9231e47788ce916b23bc46341b1920606c2459c921120d22c6490891e910724844414829921620a2454c90b115121e648c8878904f246441348af9232237a36dc9090db50ffe45983fe915b22c41ff487d915e0ffa43dc8b507fd21e645683fe855321f4154485d90f60aa2415c879055106c642e81b0800b20ac002482f905e0012414c8290009209e413800496b3019c0328170967700ac1dd497b874625ea363c5ab0d8d259e1a889668a4f1ccc2934b378e62427a591c73321dd286e4018a1a963f1cc484547a180ce1e8258dc73320f5047e033811e8237019c08d412180ce0482091c06702450f661d283d887a30e941e8407380ca01ca58bc065208101ee032807a8f7f1cc43df430984ee0c22183c277060d1f1e39887c68f831cc43e0411d80ce0472240c3a709010ee61d183b88f8b1cc43e240a184f6028214dc275053517e639985f896171ccc81d45fd8e6617f22fac7330be91c3e3878ce6960f1ccc81a45f78e6617da2fdc7330bf50f5e1d283d687a70e941e945bd875216f21dfc3a3077d0ef61d183bc87770e8c1dd407580ca01d24dbc06520a1130639a84c080ef114c03b46ed8dda26da581c447137d2bfe403907e850b1f2414242458f920912579c72719c123fe241853291fb04040d748e38cf6153447e88ff11c52bbe02080f9004e2b761f7805a9203141456e48e591ca2402574c7a50cf52a5601584250746127454a4ae1807a00fc16348778bda189a031c01300b10186030800700c5076615486db20c221da0e8c1d9001a074203bc065008a08ec03b416582ca0b1a56ec5030df5291e5238435086e409a43fc2a9112e21fa4f4c82113d2208a429c91b10a52b6600f80c495930e8c20f83b89573107c55c4ac5874e1072560cab315961f5456148d991b223fc44f4abd8eb21f0a55cc3f108d12ac601d8aad804e0162554c7b7047a1a5a182c27706be0c12552c57d0a392a8613b8304860709dc1814a9d820606b254cc2e900b103f60fd80fd00b1241e48386da952b0fd41dc4a8b89063a02543c01503a52a0e00a81ce94fb02247994a758112388a46ac51b11aa22ea41ec90b107923ae87288ea90a3214448c8898919b244c46648358a0220d2536c4c7103d2986320863f0df501e6032807894a7075414682c6948f290c80c843b2029290e21984312039231658b88c4946f16643618a2b87ee11ba511c4210b4a11a250fc07f1cbd26ce2cd89b293e71ef42b249ed8f6a1a5a4f4c7130f3d27963aa830293c30ea437d49dd85d20e424ecc56f0a3927564c781ac939b022479449cb81f2016a46ac91b11a9271e2808564937f019401d807493771cd4398855e936f0adc37b85f691e723cc1d9485791fe215a4d9c7b50ac91dee3bd87870df526ae25280c091b7159c46d498f870e0e3c16348f984f6)) (q (ReplayFast.packedGroup 6 0x4a963ca8666941f0bac3ff8a0ea5470fac23751f586c647d2950c4a109d926be01389aea53f1ee40b185649f2b3f1c1058f94a53b0bb4163529b811a402a94cc029051207ec0e752978f261bea94ac155024e046c03c82ff04814a4e0238024a52312fc2f982c6a51f1bec53083a923354a3620a869888930e94224528b889a011c48f83d3028612ac2a552898b5611a2943c59908d14a1617182969e4b023c7925265808e230493288e507fa19da941c03516c54a0620a8024a317462c2304a8781fe0182003c007150d49fe00a85dd07a949f622083ed24f701041ea527980fa3c9293bc5b70be9477e22091dea4eb03942b581aca4e700ec4db52718136054c08e526f851e073a936c131071a0cf2935c1f90366073a934c09501e20312924c6372491499e2e985cd0df5238e03a9079028608a44715265889a230445c88e5115e15342a48143095601ec1ec82290bca19f2931c38d0d99498621990d1060246520fbc2d903ed21fe137834b10fd2a762d58a9ca4bf074c0e881b505221bea91dc59124754976210859d08cd195621484170caa14e292dc4410b3a477a2c5c58b08d114661d888d90a31159e45085670ca149662d4846ea4af130c2345255a0ba46ea929c41f07ca0ee2928c40508d1493e2809189885246228d2c2cf234903be068890281cf03bc15180e6a49b1d1c3d3513b85a21cea024c0492275492e2208443098149263d28676a48f0394277524587ee490e07f84f495b300b456c81d6a48311cc24845b386b648f20ecc5b303b148fe023844d07a548f61748394a477110c234523989660a1a1e3c439078d48de2238074a46b04dc06152338e061cea918c55906ce1f12917c72705ba0334415522d8b9e00c41df5227842608748568f809ecf489c8568f66a45704d419c50ad842e42b28a0c5412281485605d92149a4301fc0468d20a45304d43c68534a43b486c90e522784423d9a912c5c307c60eca911c6bf2341488639e8824a36b46d4076521f90a2043290ecdb10102346a90dc07f011a347a90cc7350e5e13ba90bc0db00494856392829ca427484c7ee80811c99484e046921180fe39a2907c227044a3d3a7b3cf671f72088c7ad4f67843a086c7b3520d893e2402905c8370db5482629f8902988f01fc72b46238c46311a903c837124d48163078c1aa2ff105c2068c5f8e661cc43494c4d805a02fa625c02d0186030413a917e8c47312c62686230c2a3162626cc4b18be187467e4c4b8c3e189430c8c56988f311c6258cc50c363342625c6170c42331a623cc4b189a184c623520389820f2c27a5201888a1b0c233454f828612ac2a751ff82d22c0a224c047089147f627d810ca3f713e4218887ca3f300d41e445358a6a101429d40dd81ba035402d43058eaa0c128fbc05b00ba079483251f580b601740f291588a4341d429051f3888e12ea8c9c121232604728f8c44708d147be3d2854c8f4304a43d043c7806a0f1a8f6c5ab08dd47ae28681590ac147a601583e91235479e5b580ab062a147a8f2c4fb1271478e1fb9058a3c3236428f51df87da11a28eec5ad071a06ba46ec85911b9476e1fb8060a3b30ec446c851aa3af0554581501da03a04728eac59d08d119ae42681ce8cc7198c203866aa3a71a140f685f6a3a307940fe51cf81da161442788f0a39b033c16780e9108a211c8508a13095e1b4c88c51cb819a060407647518ea21d4c20e51c986a21ea28e3c007002a075a8e2c23d02be01e23cbc74f0fee1e5a8e1c4210b4a11b28e0c74d05f546fe0d0832d072943d602390f4a37b1d1c3d451bb8e120b5418d8992a3731fd41b28689166d46de38180e9236b3dac39d51b38fa246c61a3837aa35f1a0c3e251ad868a0dea340c6810f8146ae20f8b3aa3530ccc4a451a78e3e25228d2c0a501d10c1608a8304989346946268c490c02311a8d2d1a50c36183c66151a5999a181466351a38fc60b5c39d90e906f5468631c8666a33f1d3c3e1519d8846119a4ecc4f913b1466e280844f083922a61d088a8a33315b4230519786ce1f1a8cac5790d5611828c4c59f2311458e8b18aa8a3270d7c46746d98db212ba8c8c1290a0e14ca8c7c495093e448281ac44f2069447e33586650ea2447a8c6c2251f190586228816100e9462e43c88b891532d8c31788a8a3131e24298518788a215828c2c08b1f11460e2868176a30318e434b517f812a0b1a8becb7310f52a863aa8aa0a2f703fc5585179804a02c40eb510b886e442a8bbc16b00e922b62288074915322a4456517587de246a8b7d16f0761246e2268041123545ce02083a507de11228b8c48b21a245be46c907aa2db1d942be8520a2d70b041205169915e234a8b3c82f11460eca8a4c093229145963ad83610f81458e1af8120a2c322c43b6515f87b62d8a287c5110a1e17462e585d10df5457683a83fea1ef214c87b43e787ce0ee28adc5890a61456608380f7058d455e2e99120a2ab10ec43c491b87a6246c1ea5153847608f41635151820e0a6a8a7c16b02da0b1a83dc57120f545360e28024a2970ab40b95149828e451e27f810ca28b167c298514388a601d20b3c043008a0b1a0b2c16702c9450623984af0922444c465513f86c21d6c18150b1804e42c289ec02900b544ee02582c6a273024c0545137896a120277fc63900ce3bfa89ac1e50481) (q (ReplayFast.packedGroup 6 0x4254547830f06262ad4532899b1016098484991a7169624bc57b895b21ca0a6616e923284c3019c0048b4f04920c2c84a829f151d09260048b4f048a1f2403283bf156a09841248b5322361fcc3fa8a8f16962d1c14c82d71122223487288810e761b443108607140e2d0c0f4904b14760d94863424980122d3c1308249151e0cac4cd4249877e2ad41a3824500122d3c130878b0f92019c03282990e9a2234440892923824ad43d4853d0cda0a9451d82f713a20d8c124817885ef00245a782450a86051c595899b0b5a2c9c77a42a58e9a0efc55a834704c20a64446888103fe0be2130c009169e09140339095151e09845a987f70fea0bda130c3bf156a019c0048b4f212a2a3c1a082450f9201943a68261168e116496482a488b309843a18b4684c3019c0048b4f212a2a3c3a683bf156a0d0412287c900ca1164130824d111a259c51d445980122d3c0339095151e09140328f75042e07fc7dc92ab14751046250829a877f10441228009169e0efc5478811101e0bda208c24500122d3c3c5832f25a90efe033832521290a7e1228009169e1fe45a9880f168e1f241df834d0e9a0e1c3d4829f0ce628ea130c945165600245a782450f92098214cc341128a2cac0048b4f048a1f24208826185320dec16b8b4b100e09845a3429985324b72208c009169e09143e488df25a22992152c06700122d3c84a8a8f048a1f241a08379128a0b4c16b82d5140e2d2c4ad8aff05490efe0048b4f048a1f2440887f9126a2cac5a989d105470d349574009848a1f241518009156a1ffc4018b4b168e1bfc20883bf1246439439d82dd05b6187c4ad8a0700ae2b52208c2a322360c5c54743bf854609140048ab50ffe2d2c37f8803168e446c547874b0f9219343b640098546446c547874b048a1f24188834112222cac004895b05aa06341bd91a31122223c5898b4a8013244459582a322362a3c1a0831100ce01940048b4b234605ec0c390b313a1002659582a30ec2091420c84090012004420887fb09c213542748b47077e2bdc29883d315aa119c28b8459200e2d661ef9012962727ec458904d15ee131c58989f1819e03b2488c2a322362a3c18882450f921ff448889451696224437f892ba1ca1cea152cb471656102420884e915aa119c22c8f8885470a9455a82a3147624ac18583111d2924ae5a982a5156a0d1c12287c913e224ac96080d306f90a660bd8187053127c61518a3b16a60a9455a83470e8e09143e48065128a22344b3c9291f661ea24a2c2450b2616b45ac89d112221f240c191ac85472d4c1528ab5048a0c7415185ad0b262d644e88911128a060c8d94945848a1f24448888d21ca24a44b38b4710262d2c37f873a92230b5c16a8b4b09ce256a151c245054a1d8440f8b2b156a2d4c3a387c912220a8c16a895b09c2135457b8b13209a4824850891c92230a9455a8255122124ae12282a50ec2207c5958b53156a0d1c446894512522bdc96284c70a7e2c4a488c245054a1d8440f8b2b16a62ad41a387470f92244457b894506f240fc495494596a60a9455a83470e8e09143e4888d111e24a445892c5209a150c495c30b062227444a28a8e92232cac5a98ab5068e09143e484190822131c2708b130abe244429f837f12561eaa14fc41b0822019414f8242854b1d847a14245883600240088411003201941528245050a2d3c4f88b530fa21f2c3e78ab516962cac59982e7109a139c27184d9099a28ec5328ad112b62b5457b80c516260f4c37080a50a4e2d0c34c86751d6527c6152828513e23d0e96080f293e3446c4f882a5050a2d3c55a87e31696213419b49f1854a0a145a782450836102403289f1151e4b945a98f8f156a1f9c3f18b4716962bec4268a3b0cd23d0a7c7d2e516a60a941428b4f048a106c2048a1b168e19843ef8f8f23194b961528285169e1f443e587cf156a2d2c595839709c6428a4f8c285169e446c4f88b530fa22ad274ace95151d28ce06682d5146646b2971c5ab08d94b8606780e89f1f21345a54f4d910221aa152c41b0812006c00492e125c63d340eb82a5043a08847c78fab25a219a2971c21b05494afe38292bea5c3082c15252d18666266a14cc29913a13bd69688ef4a5bf1c2c88c486d85ae1bfc188874b06f621b43b652dd84aa28ea96dc0811c814b26446892925921ea451d8fb38cda090a17bcb470e8610242088b2b08da117c17b8fb2a5b31c1414152d785be1c7c85c4ef5803600240eb8ef4a5ab006c00481d7258242928c6c065166628ec4f88a8f1e87299400d800903ae07fc189918d1e854b4e05a8138a5a308941078f009deb3bd410b8eeea59f089410b8f46a59b04d495b52cb8fde44ee382913aa59319cc3ed874d23913a560338e9485f71d2c17d52c786ca1f12962c7d125871d1c3d5474384b209a41338742a583093c12f825d0e8728ec55a8743140d4afe874913aa57b43148e552bb911a24a43d452b99162243a4cfc60f133d468e37f91a2926b019c03281710832104449a88110ff2157a95bc78d0a6d09261608248a56b1d343d552b38da612ba593c06706664aca433cb2710cd4ace296813ca5630b8439181c905394abe3a685430f554ab61ac8394a5571afc121491182f62d6448852a985ca0a6a953c2e50e3242e2849c725017a21d274ac35d2125080e10082031d29) (ReplayFast.packedGroup 6 0x14142418669076222648298827006601d40a18113043623fa41ac40f011a34c2207c26b1a2204d43ca842904e609bc2078447144616941ed85370a6a13dc28384831a860ec444c90530221103e688826b0f2a10a409a88351b7a09cc1378daf1052350c27f8b130226050c4df840d081e114c29b883b0b4e1b32589c431073e215442b8853113a0ffc470862d0cd216fc1d983db07ba116c9458da6905304d43ca84290a0e218a135cd771a2220a40468d4f1a62086c1058b0302be49cc1358d411f7a215441e8ec31a5a34bc687828f162637c41204d2d87ee34b26bbcd111052082c6c64d4f9a2220a404691d71a63082c6c3482984e609c41cf8db71a9e350c7de84fb10aa414c41e889d1052234c76180331a6205846de8d771b5e108c2d591f29aef03ec098856d0a362bbc2418da7018643c41478d769a9f05546a78daf088e108c03a8013008a4a5436092e29a9f055448f8da702120f747fe89bf081a46da688cd1101123fea688cd4f011636bc9398b03007634441358d7b1aee00a41fb91f49af7083c6bd51ef812e04ac016828f018d43e628890f89a5b34b48e2c03b1395470620291bf882e19a28dbcd431cbe34c26c0d1b7043a082c6c051b79b32084c6bd51b3801e008c0e751ad851207428d5c097024546a6200840f0cd142e639190b8a34f1b7c37785dea13f1a1c84f5195892a14e28c6c73501be0b1a8b3c337022a0cf28adc2df255944de2148795026a20d2574c43b15d1446e1f18b2a9337266c1d950c78bda1a94859c7a51a0542c638d85de877f445c1df4a3382fe28ca436c7e310d942b621d9248a1270b748db508988664652322c3fd0c8924663998918848b1c1c122505b8b364a7a825c30b244d40fe110920ea0070884856500185be46fa7d9c2ef23a10f9620f83e48d230d643484f8f804e49a274ac2d125b137c6014926a9bcf0d1c9624dd3887247e26e4c34d2569370e2d392289b430d348e04d8388a647126aec509226d242e0ac890a9ab30cb48494d49865e4b5a693c2e32429343638f91a88a771c54587406b9b92349a002c0050102343403e807f00d60e7c13982711b6e353c6d787951a9204d42d280350a7614dc4138483081a226423483db076134fe20786669a1b108c2148df091ff09ac69f8d0d24cd20ee21492a480d720ec6a4883b085201ac1d5839f04e609c401a8081104e01fc03e88991a86353c6d08daf0a0e04a41d885a511fd352603f807d0102353c6d38f431b5d20ee002883a9a730f7c1d94b5387be2d8a430c3010765217606a8176840b1674237410b81023e22035c00500fe36dc1cf827304e201ac42a8829006a21746e982131b0501ae1cf827304de09c4085811100d601bc1fe882910c2081403f8d7a90bb020442e8f431f12084c6c3485d80fa01fc6a748418a0e04a429b483b80fe36da33cc357048d01b63ca8b52800b001444f883f1d8601b403f8d3080db3e3c002889920a63ef41cf827304e2209c019803500fa020403683f71bcd01b601389cb1aba34e46ac8067012e0e94220927f0049001603f807d1a9200148018d4f10ba272c241804107620f7c6d3400580fe34c403e807f1f663e3c6e4843f21a22ddc761800507b6210441d8033006a01ac03688e5115e353c6d384411d2a0f4c2f284ab0cf2370c211891108d236f42b5854b89f2152a33cc62f0c9619e26a4c07f1a92350c03f8fbd10aa20f47618d309a9301f403f8f8f1b9210fc1cf9003200234e427d8fbd10ae0ffc31b8d48a0070fdc7d95001873e09cc13889cb006620a442a8fbd1a853ffe2b791ee9f1f3ecc1fb8f8e9ffb434484b8ec29f1f3ecc03f90591ffa01f48008f8f00823ffa7c7d0591b4e3e3c6e1500180663ffe6a789cb1a613ff6761883f113e2ddc2e18dc29ff7082c6a44fb380fe3eca42ec02701f221727dec27304de42226f3c08107de379a7d9c0811b5d36861ef8da096bf2d7c3494dc980fe37227c7c3a104e609c42e183df22cd3d0e22083ed14453c6e2db8b069deb0fbc8584ee3805a49ba002c27304e20e7c761883f00093b0e139826d091602aa759c3e916753abe1f991aa9d2b110493d4e55884216748f84ce18a02456a5a9c507025e14e2595c4330d4e43c44cdc30108c10bfe09382ff02ae046a4b3c1590a1a049c08e495b96563ff44b3895b1ff5259e4cd89671e352d3e210925a93372cac7fe83f71336395401d8b2b1ffa058480091d71dc613fc5818143088e272c5118eaf1ffe122c49c904120a6170c46990030a36108c2b591f09397009c4e54b4b960649cc5a3c36304812d0e01d905a965702347de4b278bda23ca589c0f9156207ec8944af788820f4a56ac03d249613ca55ac43b22f92a3e05780248a47148c20e451d89f21472532c905123a1dba4f0c3a713c10f9622083e508d528ee1d084f9086a21e2503c5590f850f9e01583e693a3110c236495b92b639544cdc07f1f79256e4b3895b1e35259e0448fbc92b7107c01d8b0300560fcc8f8819900b5251627c9154926b0f845b1491188864a1a3a1c03b160647d49394691832e48f2346c34d0e9a0be467087a88ac3025c08d4459897a15821dfc7c513060d6c19c42f78d1a1a4420e42a59d86053c78c429f8e961dba130c54101dd092639280bb22a1091618f81bf0505002603382450f9200245a782490616))))) (q (q (q (ReplayFast.packedGroup 6 0x4d1e1fb9300a68b0cf48b3813aa6870fdc72a53418d6e4c520d2c155034942ee37190baa67f16846784d6f8aba208a6b6cd6d1ade0b1a99ec59f0f12208299dc0d502e54a5e3ca9302a1b71e3498147818f024a5a2d2c57b0b49407e2be901e9f331b9c86d4d4f9a9e3e227b6c3e307be3db41078f98a083171c820433582620a3c19a533997e22fbc3038bf28937126c04c80c09deb010477a5183a306048299bcba517f6183c5ff5335806a41aa93ad0d1113e41d441f848b10a2024c96a814324ea02a2999c2231f112bde02083ed15ed19561d983b10b7e120c32a4e89810201f4744533180820fb44e5532f961e13d2233c44108cd4cb642780e8a6571d9c4ec5329882e14e2092c097024a02fa993cfa9041e3dca992c795085219a2991c7950ca94c861ad8696a5ef09ec97b531f87ee11aa554c12b15514c7613a8279039d2a1e1fb8a86a6370fdc91d4a5394a6386273ec07d1cf9294e0408efc808700b48f980150086294a98cc59108dd119e1f584669f0309d47c04ec387c63b0a98bc0291ba9069609381a4a62b15cc2305313887a21e2988c84d03a93a361ed8e8c815b227c41f80ac801b0054006805aa61f13fc84c898687af01041eb4f059e0a434234fc62f0d3e1942986c1331edd4c261479308a6171034202846aa6134a1c77152918e5e1cc441140498896209441087410f6e01241e9929107a94c1e2d7846e8353465c0d453058816100c23650e3893e438a552c76515494c0e283812f0a6d4c0601387429b5f0a3c6d752ff81163bc228ec5710a3922de01d92ab2251151645b854525fb3f7497dc2171ef54ad62e192b49a73170c69c52b58d3a0f7c5935227871a049c0d44fa1812a489a7b7c5a1094214d2467c355064a233a698c1290a0e34c27a5c0fb09424ad247fc43511fd151697d854507de4ba46fcc2211e95151611088b7202e4bec8959025086a37e46fb810300760e7c97e86cb20563dbc2f686a900524aac02c8b1b03f21a1c0398c3d045240ac2a28fa0a5fb37e46fb803b22524aac7a552fb916e02241108f32a5f30ea40da8024a5ef09d406244fd8c6a13f443c52f583da17ea94fc507024522de1f188b6a44b0a241794f3f81fe3cfa8dbc0ff094213d27c0c2df058d22de978808d1f0246dc1f792e9116d46de0468f81116e3e0404692f1020600ec01492ab00b207cc0fc92f50d961ac42fd9225236e37346d685ed0b8623ca912cdcb1b024b046d451b7820600ec95592f50d6200a402c81f903e644ac8db868700e6170c91288f3113a22f4230856b253e089c7d885ed1f754bd69799129042e35fa979c2171af93e0604692f125e60fbc9748f80a5e702349798f819eb6083c7c052f3811a3f4c978912b1fd610c46e28dc7020600ec1cf80292556016489486cb03f22c6c7f885ed0d4e1a1c0398c3d04523fc42a28f80a5e30234976808b25df085c77b52ed81163c4a7a5c21b04163d2a820c4fb20812ad627f8ab49b1b011c22683d521ea07b46c652eb87b64ba60148b42a5cf10ec47f458f8b1e140448452e5807601ca971c4a7052a031296ed2d511ba479296cc56d25af434446c92d589f64b46245851a93ab16b44ea52c9851a030a962cfcf0bda3f9a6c1c0771b06114c13a82df213d4b062f68b56a2fb18dc8be487d90fa23ea314c5ed0c514ad609980c0a33310c48cc52af8ff22cda955c029020209c2145c13107120a2c0d784d701854a961ab8392a53f06b41c18240a52b1cbc279528f8c5e2512943c01f189949be317843710f149ae40c8396a4d3167c29b525b86b61f126aec4991ab93cfe2508f3ea4931de43c2928ea46b434424585218a42227a183c75d060d48a629884c71035489e04b81729abb02646ae521590fe23422dec1b50b79483e25a9034875f16fc1d7520da2b201625b9c4370bda170c351862f076623cc450824b16e53dbe8158f6f202e0eac1cd86cb03ea171c35485ed19f22c6c62b516b857a45aa77dc5ed1df547e604d8024a3e709d413c81d4a3af139426f8530a36f10bc2188fd0a357170c5a44545848218dc1b2917d0a8a340a8bbc02701e202540605155857605ca8a6c1fb03f20b1a126c25b049a310a888c0d5058d40c693b8cca9ffb0a3c7c7416b86ba090207ec029007605ac07e4ffb8aba207a7dec01f039d3cfe147923481fb03f41634ee9874a360401491749a7f113469f427388a205a413981229d870f7c6f44b17847a05b458b411388a200ec0894dbd8f6a164c2b24db789fe42648a44daf812e04ac6264da7891641ea6c6c91f168e43d23c9cd870a661e4c4804d878a6e483429a4d8180ca00ec01488f89af707348a640c9801603226bbc27504f2075a6a7c21304463d1a09ec141235604f26a1c04322ed350620284170ccd34fe3998735008e0f62698c155023d195621486630caa19a2428d0d110a24792697c0f9156134b63ca86629a3315b42bc8f3e9a2b10a48884d118852198420b85309a1f100469f4b1388661a9c23048ff89fe21e241ac4f90c6e4552414c4fb09f23ba2087c4ff028e043a413c27b04ee04822d2c5750afe40c2207c451022705a403a40058226001468c820b1a2909ce009807484e307ec02c426b843a3e22089cd8104e609bc138839f04d610a43ca8d11026a103c4148835088e288c2d283db0a6e14d420b84f70a06) (ReplayFast.packedGroup 6 0x11b6211846c9f0b4f247c2912b1ca24e8444a51df87ee24427c2d3c91fde13e4245839f23be43448ec88990ada3f847c28835042e3fd482c8ff2a3bf040c1f183df1fc23f5c2d591df0082108c02d8ff3005208947af53c99e2e4f247f4848b27a63fbc9e7916ea7a74f247f48f17279e022c03e8fe11ca22c0c8ff814310a23b829e4cf1701164f229e8c3f70b154f3e9e78fef22e64f429e7d3cf27a30f7c7eb53cfa79a3f8478b83db1b9e37449e78fe91b4e01f446b8e51113a011c5bb89b7123e47d401485c71ebd4f3e9e68b4f1fc14f360458f16a797127c67053c980fa3f849a18e50a78f256c9e2c2131f094f0e030805d007e45629d0c91108464e829e0d12b277f02047284ad580562b2424b85ab02064a2403090ef0a762b529d0cff30477085c7c24165847605929cfc1e5273d1dc63b886d10ee910461728410a09b09d417082c687030d2c853437d8fe6445a150c38105420df2684c7fb2759223e448888f13f622c4073904d01460c2c14d4c6d863e0c5c6364c71861e0c7418c8c709a0b4dd46828d0919594e7602083e9005640ec02e84c91e360f5a9c4cb131f75412e01583e90082017a47ec5ad11f93ede8258fb687cb00ac1f253758f464e829b5c7d72739448e2149122a5c70c549b5517584364e1a236c44508d909e613c9174a1630e8c85848ff874223fa68cc02d25c515ee2bd8d1890db0d04436510b8742442a48dc2791235458e1759388812f025c8b1403180624dd2143c711050d4dee1a6937a8b1710842c55265a6e24d428f4d37123d1163e0b1858e9abf4dcc6af4df79a6637da471c43b11c5497e21d9264a3e747cc92f48a9886e22a28bcc02d22f14ef63ab841ca40316a490052a18b3a4a829ddc4cf0ad14ee61f789aea71f150472948fd871e23f2937c3a124dd11261f584489f73107c9c74fb7a0063e367c6820b1f71394e7db8e53272f02347c45391a72e49ca1f2c3f31d5e11041f286c327214ede1ba895aa76b0fdc78cc6c50b524672729cfb701123c649cb92731ca54e5644c8b53914a2d4a017c02f27294a2620f92889ca701fc72953b389860f429d8c4c115fe13ca1d8c3dd076143be01590ee9e53002c7944feb80fe397273bcfeb00fe39da9d7c4ab113222941e353ad8d120d943e053ab8016004c02e4f73843608847b953a986ae0d8c0d653a79a1234149d1cd0927454e869d38d051a124e829d3c7d30fb61f3465753a586c6091a9d1c7e71a1534263f687d71a114e863e987cb195534263f18d08a73f0d8c8c6539d8f961f54651539985ce4a929cbc10307ee16ac030846f27320ac417784f509e611d49258a2308d2107c9cb912b0076272c26083d509521b848e9539787ee040c03081e5272e08fa9cdc3df10a14e6608183f700c207949cb91d125d208fa9cbc35706c62a729cac3f1094a2b22944c3f1251104b6250859d0a0e04b4299468b8d1607b42dc51238f12448a934c78924d1427626084ee9edf427409991271a923dba9c9d1a70cc14e4602083d51e3601729c7c3f3122149260a191e4a453103c0b48273008a05ac03c458b8886162a25ac58d0a0240d43da84b5249248a29c6c1690ac911b6360846ca717249c3b645bb83d616ec2fc5389902a2b42143c2cf014a0a1a9c2d385043a086c7b053859f5e088c7a84bcf8baa3aba5e3cc2518421f546054bc5979e2f141878bc6979f0c641898bcea7074e0c9c28ca10fb633d29c3c223041e3dd29c2c7d90fe232c29c1c7ed0fd61f4c652537f805a0a3c0eb40d781aa035c03a4c4384ba093c621537da0f20d8c03a537b8e9a0be29abc02903a60b848a68ae123f14bde214878924453b0e65e8c330a8633526dec44f1b79036e23e80db014136e6223846c9a67115c90e8d331aea351601d82b7056a3604120840b20f134ce046937300764d5c6a2912b1b7e13fc6e2937f26fa115c22989bf1afa050c1098d751b3600a49bd82791d8636e42b6885123b234cc24192f6a703011c22683d4a24f04cc07d9126a6ff4dc422b921ca6fb02346d15071804e41c24f6c44f13d94a4e109821d1af909e6032827904f60e94949519b8c7210a48cd52f781f24bda2f1c0cf0bc54dee13b82750f2a04d419d535784ee09ec9ab4d759aea35e41078d7c9aeb086c1058d74a6e301949b84d91841636429b9c08d26e54de613b827504d229bc1868a96a6ef17640eb537584f209d42ea81d6a6e7022c6a84e9784f209ec1d28e9684e71434139537180764d62413c12f104d4dbe01380ff25ed4db602089aea6d71c2c14f48278a0e209a9b4c429223e1e3c3315367a6ce14da2dcc5b90bed4d9e2618538a053408c2b89028a3f72c6c93b85dd03a546663aa879aa133103429c410f89fe4264087518fa3f622ec8cc51878a1a05a48c34d118b3e1e242148d11231e198294bc429252d4d963ca8ce0a6c735048c45349828e452427f93488d3f1d9434f451d906a234c28e5361a2424c929afc2171df14d76416862aa6b700ac1fa8b42a1ef0fd459d493989fe43dc49c5359874600ac47c535782aa01d42068122a6ab0fdc3a148e790b2239a9a9c02b07ea4d3a9a8c02b07e61d0a314c3e10c514d3e8ac805aa69b089410b8f44a69723ec44d83b2a02f0f8c1ef90169a8711446a150b18752100c20a8667216219929a4c85311c21532593c5c7164d)) (q (ReplayFast.packedGroup 6 0x367c6cd848d005207ec0fc8c5b1f120fdc48d814301ba1a1c8a68e4102ae10f4769854b260e0f9436286c31f623e347dd83a1114e18bc7d7930f005e3a722a5c43d11ae3c1c4ad8cbf1f623d0c020933108823ed474e83d30ade12ac2a5491b98b63e241fb848d0052394c46b8f071606390448d8cbf15ba3ec265fc95b11ae3c1c4558f8d1b063eec2228a231f6a1e742b7876511ae3c1c2d59289197e0f7c7d74d8391ae3c1c45388e71f5d246e62d8f8907ee12340fc81f311ae3c1c6cf8d9b260e1b143618f8d1f760f947d892b51f5e040c877803d13a90f961fb88d71e0e4c1c3628f8d07ca246c7d74c5b891a07e40fd88d71e0e367c6cd84570102390401d88b70d0e3eec48f80730d4e3ec42fd85ed0206316c675d16b13a9316e729895b0d9a4b1c8594add8082040c56e4a6589f215b46c148d7a30a373c46b8fb51caa316a46bc8d718b522ae4558a6491af33ac6e78e5301163e246cf8d9b26a21d0c9808faf00523a747a7848b1b4e235c44e85c70769373e04583f71f11367634482409b33190420e4ceb9b3233ac7d74d9981163e246cf8d9b1b32022c7c48d9f1b360f6c3a180290919366658191ff268e050c76988511d3933ae0458f891b3e4992595c76513b1299682c8fba87630f0421884571b3e366c1d8895b0ae61adc9a0808b11763c1c44d935b1f5e43c48688f4f1f6a00a445b91fb0b423eec36684878bda33a21d8c4571b3e366c1d885750ada3c1c7da810326b63ebc2a292f70f12117c7dd85ed090e12368ba8f4e890f00ec01492ab00b207cc0fc88f30d0e16fc8d489be87631f241d083c10862115c6ce8d9901163c1c9ad85ad1f5e15146e792f70a2a1e247dd9389165617b445d88b91e9e226c27e802923f60ec41d98ceb090e12342e08a649b9f0204720912b1ca63ed427c856d1b064d6c7d74d8387ba31ae24591d898b701f472048ab91563ebc1fb88a691570fcc45586c511ce316a455c46f00fa16ac78348a7806a0f7c5b188a7113634e47c6807d01023c1c7c484231222394c45591ec98b701f478348ab8d361b144ad92830bda22ac47290ad1ee92d3e211931a9237394c48d8b4f1f69246e48d8c5b1e0d246e27c839f07da4cc474e82251e9e00a448d8c6b1c82226421e864510f131ae2e18d3916ee3ec49988e9c98b70fdc6cf8d9b00fa40fc72080290e8528de44c8d3881af114c01d807700b601749be80d72539078e0f1802491eb1d5c3df46518d8a119a216c4a524850fee1cf883487f30fdc47a83f90b1639221fcc42d11ea16441fb91731c8a10dc7278c5b1c9a0fec1fc8c6b0ca2386c62d8e4d08d211bc20f86c31c8608ec69c88d9154919467dc8a371c8611bc11d869b0eca19448438d3898d710b447a859107ee45cc72284371c9e316c6c18e4c91eb0fdc725843b1c9e373c72188f50b56167470d8e4918d6382c6d388d7113a41645bb85c31c9931ae72584351c8a23de02083f7135d23d672584351c8a373c721843b1c9e10b41fb8c5b1c9a360c635869b0d8608ec47a8b4f1c9123d621a8e4500820fec1fc87650ca223d447b889d20ea2ddc5528e0b1396386a6e7c4351c8a01041fb842d07a600ac20f925724a5360e2df85c31d5e390a635c4352546391262dc6c12339315e8408234987f01942299072986331f41868ca2985f0b749704c2d98d601bc61f49398c1631621ffc233186230b43378c2e854b0a941ff8c570c02316a1ffc61b0c1e33e2152c6210c0e184c62a4295854a387211dc2951fde08ec7f0808b27823c5a11dc23b1ca20ffc7568dcf1ba24d1a11dc2951fde01f478b823b1fe6108c8ef485782ba058c8a6429587fe3ab442b8f17052a2bbc7eb48579b06394449c88569b070a547eb83ff1d5a009c13c43e7884e0f9a56ac155137d24e614a8fd707d60ffc9b68eac852b24e414a8fe1078214f41ff8ead004e03e41fb8a870b563ca44e5803d15aa031442684f495ab126425384c1161e13ca49cc2951fc20ffc7568dcf1ba23c5c03e93471ca10a5614a93be895b0d641c9429588ae0ffc7568dcf1ba2009c256856b0aea15b478b8fe926b634bc8938f4b261a426c7b78fcb052a026441c8d830a8a448488044ad87fe3ab407f80271b9e374425693cd168644a445b828b22ea3d7a256d3cd1fea0ffc75680ff004e115c1e0817b168634bc3668b1b0d4e17b46748b850996138c26b8cdf19fe336c2569092912b053c49c43ff87fe3f2c7c2935b1ca22254473c3f315aa3aba2a5d1e511ce152a833c3f124753e1678b83ff1f96373c6e8807d1ca2022c9a88fe09dc3024c83343ff87fe4f2242bc0851fc10ffe7c28fe907fe3b8409488571ca20554081912490af464444a43ffa3223f849df91911fc20f8c8958fef09fe46447f084311f0a3fa42a28093073e49c40a1914710aa215c44e83ff076618b42df9325278d49c601d85a1020601cc0d681a706ae04d44ad83932556088c7af5191a4e246447f78f8527a23fa2938cf851fd23d0c9e45191a742414c29e8f851fd24d0c7289191130e3b828c8cf851fd216741fb84210a0e4f240948103232211bc29b927100c212549d853a191323e147f493c91e863f5c9e2895b026a4e8469c8ff2a7431e541ef86549f0b4e847f793cf1f094e869e48f852256394404093a0a79f122c27c83db23b215b49d0c3f71fc1) (q (ReplayFast.packedGroup 6 0x303c29a8bc7133e2e7c5d58bb317122e94309851700de2ebc40184d31832158c737411b85c62f5c08d8b93188e31641ac8f4f19ce092417189c700120f2c20084090806101c1db83e500f619fc1e786971ca214d46078f6f178e267c5cf8bb317122e9460c851700de39ba1e7c2e30bee177437080b905350ede171824911ae339c62c82bf0236311c5c989c700120f2c2048403080a101c1e783b7009e31221dbc2e30492235c6738c59057e046c6238b93138e00241e584090806101420383cf1e9e1c8c85c89a709ca14d41db88ee934f2e8c65f8bb70496042a1e7c27507b60ec4231872307ca44242db83ce80130b8c0fe8053009a015c0e481c11316002430c89a9134e0092004c99d001200924c5c98b131a00921e5c9c702362e4c62c8359057e3d3c1248275199a394429a83cb0762303c624804f00e62f1c4cf8b9f17662e245d287e10a2e01bc0c28e75131e38924cfc61b182e2ef45ca8bf90a2e01bc4cf4bc797fe309c5e088651762145c4cfc2531c9119fe33f8c03182919fe33f8bab0c022eb233fc60f0c36304a1e5c11b1726271c1248ccd188e316415f8ce711ae0b8c5e383cb0cfe013c171872321720734124827507ca4be4209841509a633fa33fc9a7133e25da1e6c40b25190f2e3918275221216dc85a83a5079a0f2c33f83e5083233fa5e3c2e30e460a6c85c81cd138e046c5c982490772118c6a390b524462f1a666c11b1726311c62c82bf1e9e09241718ccd0e4623bc85c4ccd82362e4c3118b9d05c633344e38ce709ca206c5e348ef99ce09d40e48b9d221216dc47785f69b0719cc8e44c5b834620441cb4c19976a150c5c44bd78e32316a5e3c0fb072d2e6e3818709184d2e4e0ce92d297230b6c91949c781fe44324a4c3b11891118e6c1846290cb2e6c0378bc087630ec430e9106876330543128baa823731641ac88d70492046c2038417023e06746868397228a2e4208dcc5906b23d3c67388d70492046c2008405023e048c0ce8d0d129202d4009809f072e1c64391928500f625ec0a0859f231210844e3881b0d3603240f9805709d621942f283b1114e484c10f85c311e60f8c97d46158a4e18221d8cf890216023c70e411b8762046a2b0c5710ada3c321d8c19d072e0ec42cf8b908763343412483b11721021e7988f11010e389a288c5f918090ec62838530823731641ac82bf1e9e339c46b824905c609d42b0811b023e4a1414d910d0026027c2068511245a1bf4391807b0c2a2f1c7288469114e19a436792130d961f2433685c317ae306460b8b930762042a728c1a324d531266248bec981f3034603861b17512f1e46b8c5906b20b8c2b0829b0e46015c78346159e9e235c62c8359023e103408d801305c6158414d87230e321b84124809f0a220afc13a9285245a443467386970cc218540d18387178e256c5c98e511e0e303c1d68057197d18561cb881b09ca133c1e985fd0c1318543044f85880242627bacf0f1e5e021c7124e1d82163e240438e1c9edf100420285649ebf256c72985731f1131661718c589e9f0b8c1ab8c59872231647c04f4b847e450c1204f17832e0d640b94c4785c602bc6234d9f832e367a6e7cdcf0fbe1f2c6124f078ac2046c06492849da706cc0e94ead8806104c2994e9d902a213272ac407265139465e98317180103be2a380ee9c832fdc3e58bf29ba31cbc398881a9b9f308c61387d31855303e4ad822720212f1e5e38c0f0fca1f346084c0f984e1fac6074be797ce2fd428b8bea879f0f3c67f4cbf97ea0c5c5e84b9d997e2e726cfc35902dd366e3078ba89b07360c30686251759360e5d1860f17dd2f665e8860d17b133fe2408cfd8ebe1bea67dc3a319f319642ec4ce78e620d6c7c04ccd85361b841f785f8998f0e942fc4cbf997e330e3109204997f2ebc3038bac98bb0d5c39981ed1f012e765d88c210c1630720b7cb9d02dd316e07f829a88c72fcc5d8861118390ede32d83b708c610aa62cc6dd01f60a6a477c44b0d2e105c87f8a608c2b23bc30a8ccd0c26332a5c8c0b5028124e62df8b91127121ce03e887298ab050494f813898932e8c30d8bf2980b30146244c4785361b8c0504c05980a180c30e861918b93016602860d0c223162602cc550c4a33ea304cc050c1233e430f8cfa8c1318343048cfc980b331c66186071989185630a861919fd300e60e860517612e768c1811a9727305c18b8bd69723186c3098a10927328545b2861716990a96152903919fa24e467d48d785c60d5446b8390951f199c2ec48d781f6235a51bca37151e300c2a38c10951f150c2a08c04946f2e4c5c8853f1739246e022923691af0b8c1aa829b0dbe0c0a453c8a71157023462348a79f82020472147698ed2122c600486589a60f5426043e59af642e205cc0b9151d078e0f381e287631d2c1a691bd0d1a24b41069160846f0d2412781ff046e0be4441886482eb108c0ba410b91ae3c1c1d8912b1c820f947dc810a87cb0ec48b98fb111ae3c1c2ca8103225639047d783e51f120fdc221931b08de22ac03084051f1a123425583df11ae3c1c1d8912b1c820f1c4528a36891b29c42af43e591ae3c1c1d8912b25b50ec646b8f071ca60f942468e411a5e3a74081806107b60fdc1f78f8907623ec22a5c10319cd12361f288d71e0e040c03083f702150f9672988d71e0e) (ReplayFast.packedGroup 6 0x41141a6874d0f5219bc60f4bad923a24a4440827505c6046c1858321065a02ec3e48385103220145ec8bdb176a2f9c1a691bd18ba19bc5d64bdb923a24a413a82e302360c8419680bb0f920e1440c880517b24114272861f183a30a41a6866f2379187e30f933897b32f6c5ee8621174241142728bd897f331745ce4be7976a2f9c5cf4bed83fe0d2417c4be783fe4dea529c2db0e75235e46b821b04163d2246bcf57041e3df205dc0ff017518561ad87c28c132fec28b8c1e81770134274811b05c602ec86a40ad815a3a9a2e7c35b0ffe0e62056cb77091602b20f3c75f0b9d02ee0e692b10e5e09d49e183851099014e1108a52809b014c27080531a4e0ef405d8725009a079c7c086eb0952040c75783f98c2a354c0468d6083cf046c02983f9065a079c1c1838517e6136c26f86090476188c2be88d68c13022431143f98236014c693804d077a0fe47c0838317e60f921fccdbb0112040c6b343bd80520fe214fc8190d9d015695c829e80a70ef45f6805502360cb402982e30346079c13a8be7007601745f985dd0c112fce1ac835725c92f9e3118ba380fa02247268949842e38d2311c62300fe38a410b8e188c474bbc7894609a08a18221f2c3e50c463c3a1f2c07d011239221decbed00aa079c08d832d065e2e8c1f28be712922fcc1d683bd17dd2fce30c8bfe97df3e545f5c221177b085c7bb494982360cb402a8bed00a7014c4a44ba380aa01340f38ba3036e08949934ba3809a079c08d827517de2e8c0448beb04423cec5de838322992fbe7b98f5697db1c64397805502360b8c13a884d070a03fc14e914d17790156274805497d7088470040558206046c196805509ca01340f3832f00ae25ec1fb8beb07ca2fb42a280891ee92fae12e86e917d62fb60448f2097d7170c5ebc54524250156272804d03ce046c196832f020601545d283e5215e015c4bd83ef17ae074c2dd867e97af3d6c2e18f50974b3c3c1fb88ea97473f94529c2171ef91ba65d98ba90a2e2e92311c07f1c491856044808b1b6916e620d92808a2310642098024879f39f4529424997ba07fc5e0404d82360f3c0d184db065e0cb47c281e706420b8c026800b0026007c05784e7099e13942cf859d07a6092424e811f01421b8c37a829d03a61b3c30a449d86b20e62124c5070a060282026c3cf099e046c197832d079e136c2dc8249093a100c026449d82360cbc1e784db065a09242dc85390826013639786e90dba0b0c39982e301fe139414e83d7009a1442124c3cf034609241ad82e3100a0e62124c11b079e068c0f382e304921c6414884e50b3e16741cc86cf057607f4311424982360cbc19683cf09b6395419082e304ea127412480ff05392e4e6fc90a48b7310242dc42498dde0ea437a802923e6092402685b9883214e224ec90119fd0f3e08d832d065e14d46938029079e0fe60fc8ed2879f040c08d832d065e14d469380bb092a137c1e784190826141c050804d17790f3e08d832d065e14d405d84df092a12742648ce71a4e079c19082750a6e100420484030842157c1e78121023e007c1ac817726ae15146d28ddb011e355a1e7c0a1177a09262018409009b00a4026912e83cf09d4171811b065e0cb40f38ce7079e47048d486631726206426d932307f209241ac85dc87f30b8c08d832f0cc62e4c2ee835923520d5c03c832d0642470408f84e70ad609d40f38ce7079e3abc360842308ca19a4316863b0b7249f45d1828f0b3a4c6c1fc807f0112389470f8e111c42381c1ef92d687f30fe4709807d1d810fe65eb807d1c86382c72583f9073e36da5ebcf091c363c44742839f175710f49874ba385c607f42884b9381fe0b8c08d81e704ea0cbc1968ce7079e2e4c1ac91a906ae2e8c31c86991756015c02a83ef0b7617e40e986e105392eae08d832f0cc63a74190832d03ce470408f89a7133e2eac0148bbd009a070401280db014211e42754bbd8052001c02e4bab85c607f44a44ba382360cbc8d482e304ea0cb40f38ce7079e2e545c983850d9a198a5cac42309752e4e1968ce7065e47048d486631f0226ec5c9817700760e6483c86bf04812e4e39a83990d8a28dc6e08d6b011e37d25acc72f0e6619fa1e7d1a90346065c1c19055137e0f3c5ac8dc100fe34925acc735146d09269dd85b083cf079c1248d27036600a40e9424982360cbc33182e30576092435f90ca938f3ad40468ea4934f102420d86688493046c197866305c60aec12486c52195092608d832d05760b8c161827515c20cbc3318e9d0bba079c8d483210d9a269c9d58c0518ba41e46cf8248934f046c1978663065a0b8c74e81e700aa3b4c07f83ef053a1b842fa867e933f100c20a866891df022c04680811c3523ae044808b1fb117de0228074879f46a47b791bf0ac9079e02981e703f2349a0f3c11b065e46a40f281e720f2015c1e782bb03d2079c1de811b065e46a41ea86631d3a0cb499182e30bba17dc36288a711ae23ac5f98bef0c022fb2475c45b16b1235e6068c070c322faa2fbc2e321950f3e08d832d05c60cbc33182bb0bba07a474e83ce8bbb068c40c8398879f0f3c1f2cc1717f2145c60343cf879e0f9428b8c0d0c0230221f2cbff0c022fea1e7cc1f0c02309a08dc2e302360aec0818390879704246d043b78a860d4c96143b191d6160a124c3b11892)))) (q (q (ReplayFast.packedGroup 6 0x4ee25dad1f500e92ece2a288ee976313ec8ec4ba184da0d1482e8ba08a573dac89d45238a56148a2edc70301de176c39d4baf85d62b42459c70308e622ca5d4c36320652e9e1b1911097431c2c18d8282942f0a1c50b91a4973f062c22d91ce8daf06341a387dd01d21eac49488448da31b4436b8490973b0ccc8214b9b865a456a2a3c54706a603bc9618b91918e24c25c5c7192551051608a814497131c64172829c81c3038490b4aa1865e202c1c94a53816a0cb438c9150946f03340c091a481d7033c0754953819e11cc05284b112a603aa195c32b15411dbe384911910e220dc45a892709221b5c3b749e991ea445c33345c58c6e10dc2e249d18062265e1fb931892ef16644e842b9883e00c415c46ed8f6a27a21ffc4dd09ae209215cc3f120d1034e3d29348815b02b43768d7900621bdc37982b7056a0ae401489771aa2034c74b89970886111c2228dbf02ee346c6e587c7048e17f40a483ff1af9265e4cb8031263d265e3768d7912ee35442018d8100fa346a4bbc5ab006228aa056cdb11a66190c0564869a6ea4e9c65946ed836e35d2056c0ad243918260cd807480630adc15a88690c8634cc018820b1b121b04120927300fe345a018c8690c8634cc6d886c10dda35d40188da30d3600a493e931d1aee36a430481f30b7e0f7c479486990d24bcc6e2486984423642374c2b7056a0aac15c80891ad91a360448d728c13372c2f68da88bef09d413d90708abb02246af45358952480a1c2d21b011a02ea124cab7158607c63008aba839b0f7c93a411b87ee4752079c60d169902ee2a293711bb102b62a293711b4501c6222928880ab15741b380df0f861bc4260404f869e03344a0400982060022026c03f00b9002600480bb009a046c1968321065e092452981c9009e015403880f304ba25da02ac1c9051e1f24391830b0042104c5c58997132226a44d6898512f22e6c5c8851700a901c60278a53009a07340e48009017601c405684df00b902b639a84eb07ee0fe2038c11b009a294c147804f038a073401280910b7e039413e868d07b60fd41fb80711712229c0539097076501c608d832d065e00241718a53051e01340e281cd009e009434683ef09a609241c28f810176072403b927703e202b40388535230e028423f855f10062e7229ac4df09a60fdc29a85f70dd22ea45d38ba5171a14fc1318bb510062eba2fbc5350bee09745d245f790d22e7c30440ad82360cbc190832d009a0024124838514a60a3c027868d1f0201dc26f853507ee134c1fa81c90b7e039413e88ad0bee103408f80a10de21f1c51b8b8d0dd209740568fc4973f1ba499b88690a2e183c6134b8d91d63ce2346c04d14a6013c0e681c900b9158678885611e1d013e171811b14a601340e48249070a02ec1968275009e2b843998462893b44843af424985c6046c529804d039a1a34004832d0642092426484df093a01749d58d9f007e339c2b18a3707320d5c5c68e4b00fa3c425c6c25d049e2e7a5c5c3a70746100c29b84a8932f26644cb8d7a8b7307340e2872304ea35ec2dc85110c3d09261718bad05c6127408d8a53009a0734346800901760cb4190832f04920fdc02e93ab007e367c6738b8b18862e346064b8b8a6a2f1c5c5824f171b2f6c11d449d97e60e62124c32d06420cbc1e78b8d093a09225c6cbd503fe2eea124c2490a6a2e340ff8b8b97862ee45d08b8a971b2f7c5e98b8d17431f8428b81851e792e265c48e891c0d2e26744808b1c19294e02682e301fe4352443c1ff079d21a66048d9b181907c613a8f8115c207c2432cbad144e1b2436784450d31187e3af89e08013013430f8008899f0aec1cc42378746100c33385e0846b395441d40af8e9a08da004c00903460b8c5d6811b065a02bc5cf823509ca2eda11ac11b065a02ec3128bc0815f02ec08d832d06420cbc185824f015e309c5ee8bb1069207fc85581dd110e21a411a806910ca367c005801321bd02be08d832f06420cb405d84db099e294c272830b17b202bc312890d17ea2f4444090aa94a7133c08d832f065a00241278bb3176a1f2c11d44cf82360cbc19682e306420024127830b19ce133c52981db09ca2f9c5d98ba117120d240ff90ab00de221c434823497cf1c9c16d8625049e2f445c78be904de0d240ff806f01a2315a5edcbd917661f2c5da4bd997b218945fa4bd98c4a39025d6c3570731294e0d1849c8d1b013430fc0ff256102be16d84e50e761c0c37f862519690026402881902360e143e480bb065a0c84197830b05c609d45ec861f1842308c61286ff0e962eb44868009177e07fc3468675183641145298bae8013046c19688190176187c610804d18ba330c5d792b103ca02bc0044bad869a1c9c137888112522fb46d08dc90f522efc084853d0cda3c5c1208b9903b607940a58baf05b6250230fcbad04ea0b8c08d830b065e0c8419680bb09b61f241c28819100a2f645f38c2718562fe44868bdb17664114272861e97f31d341a6888112522fb43d48bc30cde317460f4be78e9619343b68b9b0dfe2ffa5d6c27505c6046c1858321065a02ec1c2881917b2248c48e90e511022eb40f98bdb0e9618845f68bf917812f6e08d87c909b602ec196832f184e2e446004bad923a24a413a82e302360cbc190832d01761f241c28819100a2f645d68bb31856) (ReplayFast.packedGroup 6 0x213463c8c57068a05fc62c8cb70e2e13642638b0f198232e4627854118ba336418d87e9146531761678c5d0372096c1bb889113462334959828298bb0c2c1868bf7191214bc8cc4c59909a31e41678711234a211c50983191325315e06680d11702135465c4617909a31e4397835705d62ebc37286e10e2e1c5465b8617189e07941cc82c703fa41540bd80cb036e285c5c046179992185c3028cd523a6333a178c2f109ce297466087e919b105160a28c3491270ccc5ee4327819e285a182c11506be0caa0a9c25506860dfa06eccc10f9205ec5c082cf01ba335c89d8915122e431474991cb01da30d45fb81931932413c1858cb481bb0c149d4806103ca1cbc1778c57035a054c01880dd058d054e0d681af19322e0416787c902f63354410832704d232e405680cf058e03b40a990c50656224c46f8c8898af1cbc1c6880b102a312466c831519122fdc13b8c5715c23d2a193c36b04d206b4056918c860b1f240bd8b8100c2319c62c8c5d193206bc16a825506860dfc44890e513f60c1463c913b19ae03b407380cf014a32e42638cb6860b1f2464c82d504aa0d0c1bf888d110222444fd830505c2336440f871901ce028c14d830b064e32fe8558c88860b0ccc182810b061e322262ec19317ed316663387c902f62e0461a81a7035a317497280cd00de31e462c8d59102a32dc66b829905ba418a65ac19319320c3418d8c89060a336262ecc670f9205ec5c082cf186a06b497280cd00de316440a8cd720c644ea62cccc119aa11bc12c845f1c8d315e1858144924706744ee48898f920c2c40a880b19aa3364385864d1112319c5fb832319121d2c3b6892313460a0c0db81b91f66313a444c70b061619345fb8323191242ac3a588892715312666a8cc108de117c7c44c478e5a0aa446390828d034ef4340416782ce01ea615c2cf25bd309e3958c2687630ec439d4c2783c2013a5f5c73303da0b1a5cac69303da1a5a5a5c42707712a762dd85f907520092538c0d51e2d26be03f891180fa3c22473c07f1e2522a603f8f0a8dc749cc0f28b4a845708ac1178f968d8f1b1c03f80891c3d1b1e784807d1c85123603e8f1488e301f477b41e7820616ac1fb8c2900c2079c83e846f006211c46158ae100b600a45c9810307ee01842d581e720fa11bc0d68c29006211c46158ae100b600a40fe82c121de069c2118b950d8a2444517839309820cc437186f50bbe46a2238c5ab07ee040c03081e720fa49f456e81e9184d079e473848d07ee040c2d5806108de28bc279880714e2303c276803108e2308c7948c290d8e0e8c0158eaf21de125c0f18ae103fa2a740f3448d87ee040c03085ab11ce303c2378a2f01ba1b142468fb681bb0b0461380dc891b040c2d583f700c211bc4738c231152110c24648a98b560fdc237810300c2239c51786c515ee13cc40a81af026a049c09886c3181e4e440bc82bb03fa00a4454805a91cf239c08185ab07ee037c371924b172a30a4030846f00622e4c06f8029229a2b740b184c091cf16ac1fb846f11ce1b144d78fb6959300ac5644a23884245124d7ca23020616ac47383f708de26bc40a81af098e1d0436286c301be01849c88127026204d40bc82bb03fa00a402d8add159222a601981432722310c6238beb042e014c1108f831ef213e41ef88a8988f3e54623820b1d523f9476f939b1fa5311e7d48f9b1d9e073474d4c439cee085c1108f7e9447040c2d588e707ee11bc36280df0062308c0308c290886416c8a68b92935f0fdc47385ab08de1b1406f80311846040c0308c2909ea11d492592891446310c25484c1135e416c570914d188e23f2473c0df0b560fdc2378031020601847948c290d8e239c58784f508ea492c5ca8c43144611a426084a90806058c013914d03c6413405f8c4782623d9a621cf4315de12a2615c5ab18460aec15a82bf057a06b44ea835b145e30ac3718475265d30ae260924b0ac928be2768a2f09e52a761aa835f153930a639a9294984f00a40fe4c23881a494260fc78b051e49b25d3c1e5174d30762828538983333b467787e3193d305e2d392b68be30fbc2f8927a964f23ec574411b8842046a0fac1f5164d1e4e6c38793092a1e021e8c7350e660f4260accf519ee1f8c6524c138fc2145c9714c0f85da0bbc27946578cae197c20e4c09855a0ac40ca811502e508d63ca8234980f0e444ee8a5898071aa49604c01882a100c3334bfb801e005c02e4bf997ce267a5fac5ed147d2fb63a18e1a97d31ddc3c189e097cf1dfc3c889e097bf1b043334bdd8e3e0a6a3a4c09309f6122c8688899113e414c41f907523cd16d638387490b6a1b6a5edc50125992f6627c931297ab15b427c918a97a71ffc3e049c39386386a5e8cf6516d51d0e110874304163c025dcc2e717591d0e5dc85bf0416086c77785d51df2023477e8bd11e061aa41058d4d04363bbc6a5825d00fe3864014874307b60fb477d88f297a3082c04691e31df92ee6105821b1772023477e4bb99dde17cc03f8e19077a2ee401d8447178f4df41204bc3978630a43ee8c0c97871f5c3f78c10978303740bb4bb9811a01fc77e92731c310f5676083d517712eee9be81728be7108c83643d59d823afc1038ebd17763b1469e8d3b00524d52025c04b0be60f5246ac8d508c12eee0468ec0977301fc7084bb78082)) (q (ReplayFast.packedGroup 6 0xc5c5144d67843a355e1d183a51f9217b47df4cc9999228626a8c3a3074a3fdc2f68ff89a9b0e8c1d28f910bda3e5a6a3c6250fc22b6c5988d3d89ca016269dc3a90746008c007866b0e2a177a692c4e900b1346e3008ae29a2f0e941d485f50746375c6f085ed0d4a2d5a67fc023001e213429d81ce99ef07fc33a8f9699eb2d945ab8ce78c1e284266cc84d199e335c177873f08060ea41d183a72366177c88f4cd7882a100c52e8ad10e2a1982667c2ab0dca2b42666c41508060ea400e840b158a1d3c8614cc399862d72664c9f50fc62852661cb5b0fc62aea660cb710c1e286265fcaa715c61f8c5734c6798ce2da45b287e3157d32de65b8b39167a1f7c59a4cb9935a26943ef89a8996f32dc5b487eb16e132de3f287e116c932d653187dd14f532662be8ab298f331e43ed87ed16e932263e98a4c98f32b2c3e98ac298cf319c56387df1585319e3f687e716e1313e3f68b3897ef2fdc3ef87e7135206845614bf7935a2dc40d087ed158d28de858874f24cd1dbe51b83a5189e1dbc5fb83f70476003c63c8c67191236546cb935517be38fc1218fad045e0f7c5164c89841608ea63ccbf70746003c6f18de526aa3faa633c23b041608847d54bdf882a100c5f38bde83034b5489c818123c93176007801700b53166303860b1429315e3108a0c989f2fac7964c4983d217f25fbcbf71807023411d4bf7946e3cdc5f5c08904752f3652a831514fd2f2e5a48a090c422d325d3c30f0626295251bca37047523fe31b88fe97030f7c3a44aeb8a7a1302572c29905ba033c8314a5380fe39b251bc1e7146e023403f8dfd1bf639b445b8fa5040e3dc251bc08d0d9a0e941d485f52036300c817421f88a201942858d98842b087c10a8f7a9467429c7a68c2a92d7033c16e910f0e75249e158896a924b1acc3558ff0923b2f2c5e487df179923160148adc918709ec04f92668a3313e42b78518911310c498a483788624d023f9c6b704751e665ca91090d251dd628492668ee7142c93347719f9208ac72d476f92b6087411d46d1857617e45af4617886e2b92176c2ed174d16d63a787130fe61e622b1c53f1252428496182a724111436297905089ab0d640c98390898f0294615449385ce289a248c32f101e0b7c952448f8eaa1e7a21ac7150bb10dee77e82171e650c5e52487e314890b8e37f91a30e760a9c83142cd83f600a4030905f05c6073a140c067007a47e2122c50d08a24e32075c47301d6231424941c7831603b20a2c6ff0fc21cea06ec04f175e037440a8817189205141228c78828b05145c082cf111103761bd880b19b20c2c06e82eb07220d5418b8c8881bb03740d08bf681bb05140e38c79009e03745d741c7838e4a9c122c32d17ed071e0a28061028a071c0e482750e5e016c1de803d131e21320a2c145033a2fda0a2c14518f2294c5fb414589ce33041228281189e0b3421a880b1112336438587c9059a13542708cb9196e11cc28b84910ede230c18a8bf7214232241308144886b10d41408c4f059a09142738cc105d613841ca84d5196e0c2c65c8711223221c445a924117ee145c1988cd8886b0a0462782cd09ce33041ab835906aa319c61a8c8903ba138426a8c57196e32e4130872d24290a06140837b809e2eba140c2451016336418f870b0f92013c1788cd509ce330426a84e1197232dc2398517092222d4492864d0ee90916270804f048a09fe4058bae848b32dc5fb871109ce336412282cd04fe313c02782f105023122178c815161d0a0666c8cb71982145c175832319121d2c1408cc90c9e1dcc48e88812156319c1ab8399102a3354237866308be098c7ee428199b232dc6608517009e458c29d8cd508de117c32682631fba4d8c7ec424597ee013c27382451992458c17882811892222429d81b9189d0bc6027916319aa139c66087e5196e145c388831f050620dc49392e319120c8c6244245996e1c440278baf0f92205440b888919aa33043248517048a0c7c3b89207050509161408c48830f033c8d2404f8e3231e438b8cb70e26336439e8187048a326418f804e848b1c6463c818717020b3c38b8cb7014a1cf4136871519921c4c66c84c7063646ec4358871106e428445a8435099a330428b87e90edd061e39e871918f21c5c65b871319b2139c26a8cc11972123c61a826111a23a4c1228c9905960d1418d82f1030e0dea122c717196e1c6463c848f186a1c4c66c873d09ce330428b84d519721bf462b914117ee09844658883142615042b187151992185c633824504fe16d4729448f8e7a1cfc2478c9906b2065c1cc448f8e2e32dc247871918f21c543878cc8891f035426a8cb908e61c4c66c84e71982145c39f871519921bf4372872f10d621c441b8881116a249c2478bf714661b446338beb174e333c3028c4e94671cf438c8c790e2633641ac835f1932322417892e28da31cf438a8cc90e3231e43898cd90da2326418d82f10b861dc2368c691061616d61918cbe809f185c633871918f209b438a8cc919b21c245c080a5059e44644358871106e428486288b5124e013c21a84cd1982145c368864f0ee510d65c0870909062bac65c84ed0e5a11cc0678903096249042b585b5086a13e4483d1050a99013e850871918f20b3c13686e1184e28dc6678cc1099a32e43968907009e0f040ed85f8898f) (q (ReplayFast.packedGroup 6 0x2cda62bc76f0dc61f8c3e8923116e91dc63b78ac715861f2c3f08acb24622aca115c77118ae08ac1198f7698af38dc1168e42980328a41348a4097f328441738abe8dc71f8c3f48b388da325a43f1894a8c171d7c9338bf881d70d9489a404f87520e9430586d1009e03ac32c8c570dc6300430d861919af2b6c29389f898af0ea41d18023001e0e945ad8b4d0bea149c3428a1503a629140dd824b1ea1300636880eb0cb200c4305841508060ea4011800f003a102c371861b18021cc43a78ac517ce410c0eb8c56999b1a0c2fa4c5787464e12600c65900621dbc51b87d70faa1cfc6008a0d1662315c23283cd0d99315e1738023001e12440eb91d098030ea41d287330bf22f9c5e9c2af210928de1d483a516c2149c50e473f87520e9455d852713e91b8e32c80310ede0ea41d28b450e6617d42fc868317ce0abc15d8b5507261f5c55b40eb8da20e941d4860b009e03ac37185f50d0617e40f9876f146e2dc45ba87d10e7e2b0a51bc3a50752182c368804f01d61b8c2fa85f905760abc341873303e600c43b7800f0c4a35dc39f8a3709ca39fa51bd36b182a2de43f48aca8e7f0aec157800f002e37541cc46e383e61dbc007801716b6351c5ae40eb809e1b44305876f0746005c20580eb16b6330c5ae8a0d0f961f841738b611662289c0cd80750b56229a075c3a9074a03ac2fa41bd87520e945a28527141103ae1d483a50a4e1a0c50a8a190f962872027c6d10ede0ea41d280eb0bea149c2fc91d30d06257c15782bb14ba2b4402781bd0732003c1d483a50a4e094600b8dd4837b2b1c4fa8ab7159618743e78aa709c62aca027c84d001e008c0ea876f07461b8c0278b51149209447a881bd14ed013e3b787e90fa22d045aa84e30c3a013a371ca190fa22872075c84d0e5e1b44018860b0746008c0078a6b01d6196483f871317ce074c506827f0372362455d40eb909a182c535876f16ba1c2c3718b610f9e2cc427384d9099a258457e80eb16311b8e3058b5d0da20e8c00b840b0dc62aec5d7835b0dbe2f4c68490790d82229a371c84d14d61c2c3b783a3001e008416587e906362cc427384d912c2031457e8993014a21c474f90c506ea061c2668b188da3182c3b7841507520e8c20583a519ee1b8c35c86a51b463f243688cd7055e0bac39f85f913c21a4c55d874f0fce2d72368c3a30ede1b8c35c8da319ee182c1d483a50da2319c63c8be7199a2f7c2938939146e2ada5efcb5b0c262d12368c3a30ede1b8c35c86a51f921b4435b8fc119ee182c1d483a517be0abc17385f918ae2d6a368c4150752102c1d286d097bf0e8c6d18bde8dc71dbc67b860b0752003c00b83a516ae149c2fc82b7055e0aec66b8939146e2afc1cc839317ce32dc0d180588c171b8c66c860b1ada1dbc3718cf719b2182c62c85e5082a0e8c2058c010d721adc3038da31aae3f045618b5f05ce2f7e5ef839298031dbc3718cf719b2182c62c864307462d245b28abf0c1a2b7c6008ce71a660fdc6ec4cf7882a102c62f8d1699cf1c6c20a83a308160e945f389e1199a4e643aa879916da290467b8a9698b331646738b648c17335c6b982eb157e182c4fa4cd98dc635e43978cd89af31b8c51b8d6d8c0217fc5b24a3786d61dbc6b68a369ae70bbc66b4a3787460e9c5b28c67169a1ae463c8da31b4a28da6b6c36b0c861dbc1d183a70e6e1fb43f787d718ce2d2459a8b6d0e621d3c8589267056a34cc6ec85910f853546398874f13c11b8e6b98d79133e41fc6a88d670dc6008c00781d705c200c41d18d6d0d9a097c6ca4d6d8d82097c6ab4d679586180455b4d519ae635e44cf86e30046003c0eb85e5065e25bc6b38d509a9b4e5c085496fa732286c1e646e39af235cc6c38d990d82355c1d18d4d0dc625bc6b68a3d0c0229126cccd791ae6361c018876f0746005c20586cd1b3618046cf8ac3114e41e434491d116ea0acc3e88d9916e1367e1d18d9e9b371b343b783a3169a366c55b8d9f85ce07f403b88a69b3700c41d187e30fae2d445aa87311b332f9c9c24d97882a102c68dc49305ce2eb434c40f39a3603cc56b4d1b8c06346a6c3cd791ae61dbc17781fd1b0e1b040f383f71aae133c6cb8375156e180c5534d9787460e9478e85ed1e4d361e17791d11b0d3646566860315f103ae16780ea9af335cc01883a30046003c4cf81d31af228243008a150e5e213452e8be713de0bac0df89f51b130c647b04d79874618143078b4d109a297453382eb03722adc12d8f509ae71dbc1d18017081619646b98d3b1af2286450a87cb0fc2183450e8a0513f211946c486cc9afb1a2483c4d7980620e8c0078017081609746d28d570d82229c83c8077047a4832075c0a501d535ce6bc8d730d8214ec32c83a3002e102c6be803107461a246c881fb1b2b36947e088a7011644a47844d918ede0e8c00b840b1b222dc45ba88ab04be1f3c03a8ac31672066c5dc4d918ede0e8c00b840b03f636445bc88ab04be1f5403a8ac7167a066c5d64d918ede0e8c00b840b0f961f8c3f08b41159622ac3048bac9af30e8c6bc93849b131a246be4d7987460ea42ef8723234e35cc36086590bca35e43448d878746005c2058d7da0f2229a6bcc415002e102c34c896f03ca474411e82e7066e0c248b38f4a9aef2b8c57387cb15d935ce6ab820b1a9935b61168770862f) (ReplayFast.packedGroup 6 0x1e8c3b787cf06d62cb426c86d109ce0ddc53384e309b22be44ae82cf15ae133458a86e3037a17061e1895286d71d1c3b787cf0e52013c38385c109d2138c26e895909a2213457a8b1106d6298a2e0c76f0f9e0b4c00780170b82375c57a84e10e2e0bc6178805e8dc7003c00b81f300bd17063a3876f0f9e1ca402783ad0b822b4a368c72f082a104c007802109ce1c644f0875f06aa0c8480080c11715170602783ad0e0e139c42684cd129a295c567836b88e609b42e385c124160a1a169c7a3016a013c3b78e1d09b22aac0c6c37709c62adc1d68aa6816b013c3b7836b016a1e8c3e88e1d19b2138c26c837715ce2c241d68b50816b0dac0c680b505a61b445fd41dd98ce077c0ee8cc30d0a0c5a368cb710ede32fc1d483a50a4e0dce3068cc285a702d40c68b7105ae1c9c3b786e306d6319c5bc8ccd09ca132c26b8cc312da2c9458480cf08e606240768845214212c4481853d0bde260c54f826f068225020c6c377016a013c3b78b51031a0b4c700418d816a2d44027818d167a0b4e2718ae7075a1364584418d816a2de46668b5d0e56213453b826d0596076457384dd16120b4c58784d109d21b7c592896d1a12033c0c68a49234a0d0c0f089f685a72d443028a1883b32d4402783db075a2c2438b8b0f1ad902d63b787e9016a1b440ec8cf71c024eb436f8b0f1055076636880b5009e13641bb837309c61a145f784cd06ca1a249d692310f8a1b7c3a2875b0a7a139c58781d905f60d143f189fd15fa254457882d315091f8e1d68a09168a257458a8a9105a70b4c0ef80cf078609bc62341d993f22b3456b894d159e2a0456d82d303be1c24067872d08e609bc1a081d886e70ddc3b787e7009e39041b946d1816a013c36887e309b2281c62b84e318c30ddc5f74c578ede1f9c027923109c60ddc62b8adf13f22b5c341860515b5315e720868318ae0eb4308ca090c222d1262bcd9115f9281e027853b09c62fbc50386df161d2fbe5768b55075a2c323f1c76f0fd2013c1d483a519ee28e402a834316221cb43f1853b109a2c3c2938b2d14c61c5c598826d05962bd40f083ad15a613a44ac80cf24a91f8e3b78e01105633da368c0b50ede1fa43688cf71c0228e44e787e3105720ac5d0c377165920ae5028ccd0c0a2cc23f1c3430ede1fa402783a9074a14ec4268b0f0a4e2cb45318717166209b41658af50e5607841d68ad309d21f8c4ac46d1816a0dac02783a9074a138c18e8377133e1364368884d0a4e139c415864f1f1a0cdc5d083ad202e2c342c88982974328b44e28adb14ae253439581e1059606fc0668ba090572be451e89d3168a299c4ae83430e56078413682cb0fc746ec066905c8da32fbc05a43778a7634ea1b9c4e315bd0bee4e983ad139105fe00b840b00f628b46d489c482a30ea41d28cd6816b1dbc3f1836b002e102c4d48c6719b20bec4ef80b515361d6c9d6807b06d60c5c66c83610eb644fc18481271b5102d617d876f19b21b8c1b58c670fc60c440a886d1033e05fc1b982d30596332453980b525622d344cf8dc50c9e0c5c0ff8f0082ff1dbc630826f13be05fc62b425b80ea090a0bfc76f19b21b8c9638557164203441b583a5075240f4661817f068a319c6e28cc903be096c415889103060dda62bc6e3033e277c1b580170816315a630c6e3033e277c66c836b18ce005c205868918af0c5c03d8da882a309bc1b5876f0fc61b8c66c817f05f6277c1a28c6705aa03340a8882b10b61a0c3448cc303c20c5a42dc1db0ede0ea41d285fd198607840ef831701d633220bfc76f18ce0ea41d2872b0e5a330c59086830bfa155c15d87c482a31dbc3f182fb13be03340bf82d506220d1466c836b18ce216c448837718ae1a2496382430a7a054262bc36b04aa0c5a17dc76f19b21b8c1b58c670fc60e941b3819518ae36242ac8055235e1a2454d8b2119862bcc18b8c6104de0c440f08e5112d20b54067882b110a0bec0848db102e139463b7836b18ce1b8c66c855906ce03546d88176940f0d9c5034e4196920eb45804e3f87460e9c39284a89c3b33dc5658ac70f9e2aca708c93d15961f6455f4e019c022da43f88b3c9c031f9c3f48b349bcb1c7c6a84ac19bca2b0266cccd90fc61f5c5bc4df98e621d3c01889e09bc71ad40564435a6220ea41d18434927b378c3f887db168114b63b7852d06661c7c49e8de4989f37d46278b349beb1fc43f78b649bcb37945a087d7167137963f787dd16e9378e5b687dd166937862718dd789ce31726e5c61b13e933fe011800f19fe075a5f7c00f002e433a027c04f07462fba6e2c3650d1244d26dfc0d50ab205da6d8c017081601d483c8689246136a60c1806f17d9368e5b28b6d0f962da26cfc00f002e01626cdc415081636661ab93209b2b033450b4d898ab2260a666c3a9074a333254cca990725361e38d89389af33f1c1138fae9adb2864573861d16a12f2e5a4864f16d124e649c8bca85230ea41d18023001e0e6c2ec8291039d33d61d483a5055e0b9c2fc8cf49a8f351c6b68b410f962cf26b6c7d50fc22de26a3cb7116ea1f3c59c4609802e102c3044d178e3a12a2342c3a9074a1a1458541bb837206ec5334cf799ee2de43ee8b3c99ef1fa43e88b408dc71b8c5b887ef1679339e50287f10fba28448dc8a1c82a301a40a84cd996ea1f445b84b3786ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119426585b1155e145427284d712962aac0528993248222d443841dd816a1dbc56187e115660dac52a82d10e1609b403d8acb0a7a155c2ac8aaf138203441548a7f0e960c541b9894b03ba32fc1a78903062d0d3e05a8ac305a2232c5098993062f135c55541dd816a2b0c13682d1055229fc06887270ede0c5c468887f03ba183439f431781a2013c1ef90828553034405a8ac30e4e1dbc633807b15960ea41d3875b217e45949d68683062e330c1a781e10552231c3008903156e1c845554373816a01ec565876f15861f845598557155e15644e080d10a7a0dac52a82d10e4e319c13684db1556240c46588d1116621fc66685eb19850dae42680b50ede319c03d8acb06d61c8c6668d6719850dae398827513c2319c5618ccd1986359c1d191a70392183c6644199999a0dca08ec199109a02d40cc811d064205ec0ef432186ee2adc02784e115560eb42748aa683bf29541bb8ab7009e252c0ef8aab075a2a9c2688aaf0b8e0c9a0efc377156e1c5c26e8b0f154e18744fa411d833201ec0ef81a106420dac08e86f30b2a2c7a1b5c07b136104761c1830b0342008426c81a30826066c08e82eb0e5e005c26680e3058e076c8798985109a2604137899112ea24dc4ca834b059e0334263872d20b90c860d08a0f1361077e0cc807b08260e9c20583a503be0af415a835b06b20d5430f838316822a8c4f385650e32130453d8b29062a4e3a0efc19905d6077c1c942d38826100c09a853683bf06641bb899f05a60cb40ef42d383320ddc4cf82d3109a0cea169c32103bf33fc5c9415d8826102c0ae845883b32db43f28b4083331dbc0ec87e100f602d40ef8acb156606642ca898284731c9c16e80ed108a428436c894083331dbc0ec87e1016a077c559807b1596319c393817b074a29fc13782390ee201540cc86890d062abc4a583171986033c16e834903c227fa11cc0b503be29fc3b781d90fc22acc0bd89c10472067c4a580cd05ba1c9c4a780cd069609bc03d80b515961dbc633894110b61a243418317184e330a11cc0b51311077e3b781d90fc2005c205836b03be351c65b89990326273c03a8a0b151a28e4037824f1091077e393807b0ede066c0d081a312ea26c465c8985126e0d2c16981df04de0b74066866d0d0625f44d0806f03c2093c11c436b80f6104c010836b0336068408e82c913610dae3b78d4713320c8c89f432186aa0b7c190839285a7496c2cc86cc83bf0d6c30481a3001e005c344824703ca01620ecc07b016a2b0c5ba835b03b20b7c1c9832d1351076605a8ac300f62dd41ad876f001e005c1b58cb703b20c2c50d8a9883b31dbc05a8ac300f62dd4539836b196e1c2c007801703b2077c4b482cf1856264c14180a3160a06dc4d482d314360162169c41508060e8c1d3813509522e4c390866883bf02d40ef8ac285930d6c87941d9816a2b0c0ec896903bf06744d441d980f62dd41d281d9019a033c4ef80551641076643890c514e60b3c876407b816a1dbc3d181d91a8e0b4c6d1807b0f962b0c2dc836b0ede1f2c0ef8397064626a20efc76f0f962a6c4938a73062a0d34385826d0e8e1ca41d383a50da229141ab8685175a2d6c15782c905ce0ba43058241142a25a4435866d03be24a43d689410a7a033c2608b208da31dbc3e58a9b14e60c541a6870b0e8e104c1d48021074a42ac0ff88851106268c496860b07320d644ef81230da2149c6cb8b5b0cea3c0c3d681471da11b465398023001e28540e7824b12ad182e16482e7050606e450a45b983b202d43b7807b0f962b0c3d18d470b720cb44b145b98ede1f2c4d4436b834226a203dc76f03b21e8c6a380b5158e01ec0b7c1a1135901ee3b781d90f460b4c6d18d470b72119405a8ac706d60b7c00b840b175a29240b7900117360d5403d8887153d05be368876f03b21e8c1698da3016a2b1c1b582df175a351c2dc84650c16104c20180170816008429c85b1099615a41ac92ad064241e40b746d1816a249c56345b98c162c2405a8ac706d60b7c3b781d90f460b4c6d180311a8e013c1d483a3003a005c0108d77075a2d44391861f20021b440d18009072a0b142ef83210b711b46007801700420304958805e8c171e8c3b781d90c16351a30fc41508260afc1aa861e86d707643b787a31a8e0dac584860b89ae177600780170b83136c02d436b86d629dc05a8ac70ede07643d182d31b46351c30585c10bb9182e1b58b5d03b233022eec0b5158e1dbc0ec87a305a6368c0188d47082a104c1d382e703fa06dc2ee886507320e5c15f83550c1517760bd819b0346278c6ca896c8b83105420582af057617040f283990d3216ac36645c185760abc00780170bba01621b5c1d916e21dbc3d18d470752003c00b83a50a4e28643128d3d15cd0b4e3e987cd16e107663d1876f05a607641b584d90dc61b443838a77009e0e9426684e309ce2c94573896d075a0b3c5a8895f0b822d72368c4d904ea1b42383c76f0f9a07641b584d90dc6013c1d28a6f099a138c2738b1d15be259472082cf12be17045ab46e396121f34580436b86d61f343e78b3486d72da43ec8b3c83b31e8c3b784130806003c205802106d6076427484e309ba25b42688b3d109a2c242988b250abe29dc062853f019e029416789031d7623442be932c83b30ddc1b581d915cd0dae1bb803105a6) (ReplayFast.packedGroup 6 0x102c8e886990d96190c3b6876b0616145c14b8b0514e6131416789f116410d7617386e303160d72371c0dd0f920ea41d186e3125e439489d8601128625740e487230bbd1b8e3a380dd0f920d2c49d8599127e1a149cf866d12aa180e29f87a68b3319d48e4435d8e8e03743e483a7074a0b740a2890d122a24a486281c713e2032c15387ab237a14f43368675098228d40f28678868703743e481f3074e0e941a188151032200c5ba8b41146e0d742cc805712e20b740a28915218a23b40e389f101962ca426284c1161a14f428b85828b331834576435d83e628dc0c5835d12e10d0e06e83a9074a149c0f983430b321fec400870900ae180c39f8ac30c1a2a9a301c18f16622ce43068ad28b3307cc5658a37031e06245a0897110262dd41aec60d00ae2bb21a1c59907520e94293803103e60d0c5658a370dc607941ae80570c061c54383c70717d91c560f280dd0b5a25fc0d6470781023c32301c25f15950d76007801715da016c20a841307520e9c301860d16aa2dd438a872f0df645641ae875e8dc707cc51b8415001e005c2058a4d0d3209543718aed00b6355c1f187068dc7293406e87c900ae25c416a871702a62dd444884d113f627c4594434381ba1f243fd880115f61b8c02b83431586252c55986ff05ba1cec48a90c513e2472c557864b13810d0e06e87c90e2e2ce4522896904aa0d0c16a837f112227ec4f891cb1642192c4ef471781ba1f2416b86ff0e76245c7498153127e0b8e18e82e28dc72bec06e88010ff60ea41d28527001e005c02d80dd0f921b8c38b8b5b157628fc59882d702a643a40a247178e2e183456147178c1a2ce4522845b04aa1c1e0818f0c8dc703743e48aa7145a2b8c12a834305ae1bfc1bf892b1121166606e8031002e102c83c81e50dc61c1c38b85990816005c03a907903e6003c1d28a3715da47dc02d81fb05da4e7c5948b430786356a38bc1f30e2e2b2c51b8aed031e2d04409860d16e91c5e205801700ea41e4018873110020bb438447078dc6102c00b907903ca166438347098e1206240c58ab28e13252c0c789588e0f015c06e87c9159625c40c482d50e0e204c2658b7516521b6637f86d88e0f2b2c205801720f2015c4b882d5031207cc51b872b03ca4df406e80310826100c1d483a7074a207c5a0872f05de137439e84d1213e0b1c2988b0d0df62ca406587090a2e11cc3a281c71ac63cac42285e912091b8e205801720f201d406e87c9006207cc17388151032200c9cf8b41146e2dd459486ff0c1a2bb402b897105ba062c36cc0cf23691b460f2816a8d7b2f1c12142f98e960d0418882f88d0b07949d246519c860f74723464b816a0e9c1d280df0982164c7fd4629978e41e205ac0b501ba2b1a312c0dd00f62de230fc41508060ea41d18715151d187622f8b308c232f2c326864b16a116be2d793048c17003c00b8d2500b9181600785f1802e437c6cf45eb8ce22d822e7c31b062229422e2c649205516e62d493048b330d946ce458d86b6187a2b1c56b1c21155e4008db089fb1f3c2b144cd8d7a2492263c135182d11661728aa0885b16345ed4411874217121c2c38501590ede1fa842c86ef108c32843738e4a10421b5c31d18d9077e3ed81de869f00c49bc415d8b2a05721a5c7cf076d0bc622585f085d70bac2e742a9883e419a13fc71304fd0a7e1f98ac88097112c025428b86b64aba06ec76101b90126948804881fb05b407e427d8a064652021c0450085077e34d93a283bb1a9c31441d9887613f20ccc0fb051504761d483a50a4d03760cc876f01ba07646a3811d196e07741748a2683bb066408e876f01ba076465b827d1a8d07660ec84e50332047403d82a9072e077419189b083bb01ec08e819903be0aa40ee81d908ca0e5c185804f15460d2c4d8832d14f60a7c1ab8bad05e20abc2a2823e853f25c452681ff1466135c0528b0c83bf07740cc811d001e005c0ef81d903ba11940cc807b13ce0d6414f82f180f6066408e839905ce287415780dd16ea105420183a50cd244243078b60855307740cc811d04fb003c00b81df892601620eec1df0ede1f7c0cc807b01ba07741ad811d19ea0e620efc1990ede01ec06e81dd06b604741cc82af05ce0ea41d28c590bf22d6a0ecc0dd03b2077c5b28ae3009e1054201840b074a11ac333864d202d077e0ec876f0fbe2b7c3b787df033201ec06e81dd06b6047405a83990c4a2fe20eecb750fbe2db20ecc0dd0332047403d876f07520e945fd84930a4e2dd46bb860d16c1037606e84e303b106ee0dd8a09037e27ba0eccdd701bb04740cc82eb0ede01ec06e85cf03b103760cc811d00f61dbc2098403001e102c01081dd03be09f41548b4101ba13a426e897109a214c458680c5014a157c28b8e8b0aee3aea154c00f002e124c02e800f002e34920efc19905d60474513807b109a29ea0eec3db033204741bb807b009e077424183ad17de124c666861083bb0f6c0cc811d06ee01ec02781dd09c22fbc57c8493199a27f43028afc83bb066408e807b03ba0f6c1bb82eb009e1c5c5138bee83bb0f6c0cc800f002e0bc20ccc0b503320774559832112960dac0c581de83bb066405a818d89b22aac0c6804e833302d4561876f023a01ec565836b14aa1c2c63382d10fc22acc0ee898314fe0c541548199197d0c5e0a783d48553)) (q (ReplayFast.packedGroup 6 0xd2411c432d90060b74067872b07460e9c30a925b13061b7c3448a9f095229241378349014607844fb8c2e8533138c26e84e90ff62cf4584896d016a21345d7818b143629dc36f830b014a185429e91cc80f703cc06b8b25010600c41d483a716f201ec3e4832d158e0d1c14c8b710e5e138c26e84e90e7a2cf4584896d0df614fc067874512062e443d54299958e2de403d87c90e6e0b5c40f84d709ca2c244b68299019e0624831432d81e62de403d80d7164a020c40c8815167a2dc4196835f80ae25b2196c53f00f61f240c582dd13e205460678845109e428448b84af0da60b8a06bc08301e6134c26884cb098a25b45b88b3d1612062c16e80d714ee0b840a88d470ede0a6440f8915218a472c4f189ad065a13520a8c0f30106134c4b684d116e20b742628b0909962cf40a887c910060a643258915257a278a0a8c0f30106134426584d312da13145848b3d0316035c53b83a5016a01542498a1b065a069a06bcb710e060b7459e80a501ce211c4278a13122e446491992cb0616351c50d8ac6810703cc57383a9074a149c5ae80310806102c0a8846901ae0f0c5928735010505460798ae707520e942938b5d001e005c02d84e70c1a2dc2079c0dd01e616a40a8435d956628e46d489ce86970b4491c913a81bf0e9c1d280df09810d0e5ba853f16710b8e16e873a852f0b7416a8ac285071c2c37f8a7282a303cc201840b097503ce06e83a9074a149c018841508260e9c20583430f4603cc0a8805705060a5c0bd85ad103e06b40d782ef09ba1cf426886fb0abe1d7c1af811506a6032c16081fd036e1d1c06e87c905c625545888aaf15e20b541a38a1714be223c12f837e85c70d2c1718de7125e27ec466890312a20b544f84353802e102c7cc817903ca41e2171c0dd0f922acc555851709fa23a42c14297874a054402b80f3068603741d48527052e204c26584d705c60d741a98aae86bb1d1c06e87c907520e9429383470312060c4b0896912760b5c37f873b121a24a42cc91bd127e19b40f28b4686a703743e481f30e7e2b0c4a58aab0dfe25ac05180a514aa4ac46b342e381ba1f2417183531586252c5728aaa86a70d4c06e87c9160a254416b86d886a70d1c1a9883312d10d4e239834701ba1f2416a80cf13e2211442789292142245c8de84b1053217b45ad42e381ba1f244aa8b21155e0b54171429785060e940a8805701e60d0c3d180dd0752149c01884150826100c1d3840b103e1c2426e873d09a214c437d855f0ebe0a5c1a58b1115e2158428b808d1e5d0d2e384874701ba1f2429f8ab3166225641a382d513e221144948599237a28e433686d0852f3cc4143c08d1e210a0e07983430f460374397881f0b5a0fe20a8c0f306861e8c06e83a9074a149c007801702a21cbc40f805b07f2067c143425b976a41e20a8c03107520e94293834301e607cc00b840b0506054414b866d0cea28b462e82ed04b50a5e007801700b60d0c079803107520e942938283154e0d1c06e87c9237a1e8c20a80170816097c14b90790d320a9e72780811fbd0a5e4998e9301ba1f2401882ed138a060c18e82a085070e8c007801700b6035c1ef83e101063f040818abb1e3e060c12a89d705da28fa06bc00f002e0e9402d80d707c6040c4e68fcc81af0e8c1d290051f7e023c0818f1c8107003c00b805b07460f7c1f085ed1f82403408180d71e3e020c72b40f38506003c00b805b0062102c0798b3300ea065c1fc82ec81e70a0c007801706861e8c02d80dd102a0ea41d28527006207cc20a840b0d321b2c14b906502060fe407991590ba6163214bc3a9074a149c205801720f20a0c06e8819102a07cc2098403074607e445380f30bbe1c842988f6d11ae2b4c28b8acc81e703cc0de8adb0c322d6a143c9a9134218344c64283874a015c06e8819102a0b9c1a183a90a4e00c400b840b050e41e403a937d03ca47449cf81b709de0a0c1538b5b052e2582153c2e701ba205440c8057002e102c143937d006241e403a939f23a206dc277828306861f241538969164214fc067834b1252428492685ed21050d2e0c5884511d2071c0738583059e028c28a8e3f14e50a9e17380dd102a206402b801708160a1c9be803120f201d49cf91d1036e13bc141834303ca1f2414b89550a7e0a9c486913b0c02250c0e4895c854f03743e489291b9249344a3866d02d50a5e06e87c905ba05144868915125243140e382a7237a19b4120428381ba1f2459c895916221bfc16e873b121e245450990c513e205ec1c88999061635641418a62850f0e8c1d2805701ba206440a82e706861d1c3e483a90a4e00c41438b311672256437f82dd0e7624344948599147207941ab82470cda1afc8de83530c02273c596939f211a13ba143c3a500ae037440a83430e8e1f241d48527074e0a1c5ad896103160b740a2890d122a24a486281c713e2032c1538b1915d61eaa143c05701ba205417383430e8e1f24018835d050e0d2c2cc89df148a1a149cf866d0c062c82143c05701ba20544b4818b05ce0d0c3a387a3125e27ec07380a3050e0a5c37e870b053a29ca143c92f13f6039c0518415080606dc1438a7325622d34334864f24250a1e49789fb125a284c14382cf160a27c42628b20852f0e9402b80dd102a25a449789fb01ce028c49688b105ce1f241d48527082a) (q (ReplayFast.packedGroup 6 0x4741538b5682a70b245ab411d852e2f7a041c06b00f61054201840b16d2020c62f823104d22b1c1ab82d3023a054c98284cb100a068c5dc86f312ee2c7a0a9c07b16d20e941d4806b05a640f45ae8083046209a4563815305ce102c20a8c5f0ffe0bac6b9876f199e44a416e411d80d601ec5b4823104d22b1c1ab840b082a020c62f81e5080611ac08e42dd8d6a484a08ec00f002e102c02d82dd243a01d4044811c85bb003c00b934e85a701ac03d840b082a020c0f283a9074a0b4a118c08300f601ac0f284150752102c1d2823105a717e43494231874a0ea4035903d16ba0d94056807b081610540418c5f16d2079411880b517720b9c137d09f047d08c605683a9074e1ebc37d873d02a508ae1d48cc68347079400b8021016a2ee417381a3033643220bbc545201504760cb8d5e810701ac1d483a516162d7403d8b690106187c0a9408380d60ea41d28b0b16ba01ec1158b6880d701ec20a840b01061a5c06b806b0c3e09bc20a807b080601ac30f86610816020c34b80d7023a03cc0bb8b6d16c2293416e8b5482ef01ec041840b082a1a5c06b806b0c3e047407984030cc20e8c0bb823116ae2d2433a8fc90b863fc2118c07b08161054041869701ae01ac30f84030cc2047407981770c4a19cc7f886b10b723f7a0bbca41147e28f433782d2823b105420186610c4a102c34b801720f2205c982811d02ee290451c8a3f147a19bc22f85c482ef4c14205801720f205dc5ab86750461047620584150d2e2db45a0811d149901ae041862500f601ac40e42dd8ce20b4e3248ff085932d94153c60116910a5e2ff8607169909be5b48b5d045717fc5a8406b80f6102c20a80830d2e035c0358b6916ba054e3038b7080d7020c03d806b103502160378e4e80d71f2420584150d2e035c14b840b082a1a5c06b801720f202145ab8b6516da07843a3867506a21664035892f02a6068c0cd8965245e276a0a9c40b002e41e4127814f891a393a042c0d704b2053c33886071c9e01bc04289de829f09645b086731c9e01bc4eb808583361232041c08306b602d404287fd0ad61ee43db83610042104c1b381230816005c83c807b01e6053c0a98a291482292452289b9144a060c358886c82a70e9444580d70042104c09183a3073a08ac0a9806f1c96393c71a8e451c2618dc1ee814709fe462c33886a116ba2aec5ad886d1525054e06b89db13ae181c4ef414f81e6102c00b90790b723b647ef8e471fb6053c11789b8810b1cc404182b507520e9c1ad80b50f661bec03d9220810701ec20a83a908160e9414c808301ba021440287ff054e01ec06b8153260a102c00b90790462023404083a504dd0a9e06b807b260a102c00b9079054e08bc11842a780f60a5e5208a450c0e28fa137c5ed1c8908be1178e47045a38e2117c22f05b908c61188fdf047301fc73542318102023472741778816005c83c8259023a2cc433882a682df0204727411d84b2117c7ef82dd1c8d035e1d483a51891021604180dd0816005c83c807b01e6035c0b78085023a16e4383411d815a0374398807b07520e9c11c8abf01ba07cc08e8e4b0b72391c2ba8ab30ffa1cfc3038ac2823b03743e4806f1382037c0bb8171155e032c06a81090e5a1c244a587fd052e2b0c4c486ff05c604544868a7f110209bc3a5834904620bf2042c16f00f603cc06b808301ba16e4205801720f20e94164811d05a639140428fcc85a70e8c328808507be3f0208ec2c90312102c00b9079082a0b4c723811d0d2a3f7c16ec2331ef50b4e205801720f21054042811d0d2a393c169805715be19c456d42d392ca19c44b042c98816005c83c841507520e945f68ef704663c5414cc5270d2908e63d886fb0b2648820b7c07b01e6035c205801720f20e9451482391e16060c0c782c902dd08e6514807b01e6035c04182990472060c0c782c99372156451c42998816005c83c816f04730e8c7848a4101ba16e478683dd08be28b451c80570ffa1c5c522416f8312060c49f885d137103ce600825504b22afa06bc08301ba16b403d840b002e41e404180dd0b5e035c20a83a5023a1a54079815d81023912079c07b01ba209408e8153082a100c30f866101e5054e30e8b5681e717b46ab8ff10d6246aa06bc41508160e947e68e47023a1a547ef8f7b04662fd2041c40b002e41e403d8b691492020c05a80d701e616bc5248b6904b21054205811d0d2a2d743388fde81e7117c2d68b3c81af2b1c05a87c900f62da412c83a51b52278c06b85b91e1a117422f8ae7167a132c3fe855900ae2c945b8817712da033c30982c102a62d448848b5c81af06240c7896d1b7e2cf2041ca4900f62da412c840b002e41e40418805260a2cf422f8e4700de278c06b80eb80fa3c3206bc1931359020e1738a4900f62da412c840b082a100c3b7839901062dc408e853b0d2a2d7433087c5099a19c44bb8fde81071dbc5b4873717ee32da03dc0f301060d7c079808301ae2c9403d829916e20ea41d2852716ba033c0ae80b5158e1f240a98a490d12033c0a980eb1491054e0c482dd0e56078412a81532122224436a90e505c5057603d80f3092605bc03d8a1b092605ec1ad82e701e6020c06b8b2505322dc406780e50e620ea41d2852716ba00c400b840b09de0b4c196853d23d605740b082c9058e2bec54f81db1492) (ReplayFast.packedGroup 6 0xea41d282310be902be34d82d2810f02140f9860a810b021c3e48261032e02146cd82e700d6104c00b802107260e641988325024202bc0f28b331e9605840ad83530c2a08c2057c40b082a0ea41d28298810b1f24035828b01ae0214057825903c2102c00b822920f201ac1278e4f029e3e0c467806f03fe26f40c9898484b3322452041e183c217ac5b641e18ce619d45ab4085810a02be1ab9134810b01ac04283250616035c145825916ca2d6c5ba8a45153619bc0f080ae84b341fc035408581ae01ac14582e7002e102c952839320f20d6483f8b6516b62dd452289df0cde0964042426f8426042a0cbc06b04c22bfc1d483a50a4e00c404387c90906005c1378d5105c625bc6cb83cd070607945998f4b02c2182406f819709dd0b8e035808704c209bc17387c90906008c007832d05de0b8c19782c310610cb632c86c885c7021c130826f0f92120c17182ef806201ac6a88aff05ce1f242098023001e0e9c2058021074a0e4c17782bd06b2075c00488750182258c2b2909c85fb093c51c42db802e272a137c06b0f92008c00786dd0e361c7c16d826f05c6075c177c7c905d70b9c59f42e3806201ac5f386c884df0ea41d2852700620b9c205896f1b2e0f341c181e504dd0b6e035871f0e361b740188023001e286c5f3828383ae2e4a130c08700d6098450e828b0c0a0a0c5028a110fd6182c50a42838e9e1cc41d483a700621a0c37d8a0d0e361c4c504860114290986035808704c2181450242618faa09fc50a425385d6150c4da4115965a2ce453187010695021e035876f101e204440587f9001e005c04383871baa0e941d482310bea4c143b780b582a601ac1d483a30e3617642ef80b517d2035406ecd211a3a02046da40d5802e102c89a9078816b351490e4087874a0ea4035880f0ff208c42fa8811260a202c1d183a705a6054c173871b0bb2177c3bb878b07f2499c15a839080d7104c201800f002e01ac06e805d00b202d43e4808709ca137c8a284e9020603dc26980d51402281450a89fd0a2e0bbc50289f5031e097c78740d580d6003c00b805d00b213a426f84e5016a037406a881f199a0454582860f15f9045606e806b001e005c02c805d09ca13a405a80d5103e333408184df0826100c8a28087022a0b8c28b81090c1e2aea08ac0d500d6003c00b80590206017427484df016a104c201914509ca021c59c8ac30a2e0426132825281ab01ac007801700b2017426980f7020e040c27484e5010e02d43e480dd1006002414182fd01aa104c205855f05b61cec486890f110222c4084826114be13f453d41098826102c2af8b111682151c4e7835914e20e44084830b1b422a3408a899884c3304c1308a89132a0d54191892284c3428413084fd13ce2a8c4d8811514e10bf6035800f002e016402e84e509a602d406e880301ee0024083810309d2137c04387c915ea2bc45828b0d14b614fc89d890d12524b0c6e4833f150a0e44191899085df200c0048a1d13de13f4486913a85c70374035800f002e016402e84e509d202d440f8ccd0c1e2cc2129c18f1e1d0356035800f002e016402e84e50826102c269855f020613a426f80b5080645141fb808716722c8428b83431719021e035800f002e016402e84e500d6003c00b805902062cf40438ac7031e01ac50c8265016a003c00b805900ba104c20183a31e12137c8a280ff16123c3c2458e84810f01ac50c80b50f92003c00b805901ba20541748b7105de094c1c8830b010e03540048a772276243c50981b91d29021e17780b501ba200c59e8b7905c601ac007801700ba104c20580750aca278c0c283f7010d094e59e80b501ba200c5bc82e300d62864209801708160d5c9be8359149215944f1825305f301bc72542ef80d6003c00b8059033a26b205ac06b001e005c02c80dd016a18941748103144d0bae29e853f01be2802171c53d0a8614fc4f180df16490b267e685ed1fbd0a4672285ed1c9d08de5eb8fc6823b3d447648f5725ae3a4206ec11d00d624e403580dd082a100c333829081bb047416480dd046e26b2164c11d00d60b24169811d07520e942fc82bb00d6003c00b805d1baa2774272882485bb29145618da913bd0b4e62c8a0d16ae18845ad42c980d6367a11bc76f016a258c65b4231882a003c00e8017081600841d28b95153a1a4a0d1c1a31422099455f41a384ce09a44fa411d80d6182a041c0830a4e0472041c3a9074a2d9403dc527034501ae11b823100d6020c03d86110c3e18440db82c90c9a0c7c53742c98c8603743e483a9074642343268a6f16ca2c041688e95096648ca153c01708161af214bc3411b1e0be211bc07b00d6190c1d1839b0c2108c6035807b082a0ea430881c90e4608da035c07b082a100c33382d3059201ac170833d00f6020c06e82d300d60bbc40e882505c20b24118801708160cdc14b8559181101ae03581e5054e07f2164c2c91f1a0b4c04180dd00f60bbc170881d227e0b72164c23100d6079416442dd8b9e2f32169c2a700d6079489842a7846201ac0f2807b082a100c33382a705ce0b261d182c924250a9e201807b082a199c118808301ba01ac0f282d3242607ec15342d38e5e1cc440e42c98a8a377c153cdf70746005c20580750a8a1a1c7e38f2520150a5e03a92128463020c06e807b0b71054e08e81528347)))) (q (q (ReplayFast.packedGroup 6 0x26c416a8347033a1dec5f486fb091e1d14090898507aa08ac0e3853d1b9224c449988ed1d261614046837e838f0f54042898905aa0e8c1d3801708160e9406f84c100ea25d406582950a86071c36b422b85aa26c420983a30816157c4ca80cf0a7e1b5c72981c79e462e7c3a48f38833b104c2058735137635ac29f8994829f26643b78085010e06bc384806b029e071c389819c838f1f740f081c700d5078601893051abd071e6a889b0829f02144c44087810a01ac043814f0f0e1c4c3b78999131206763f789a8829f021c0a7819d0ede013c0dd84e109d22bd456983ad174106ee0428ab300d62b0459c8d510fda00c459a419d80d60ea41d183a70f1604f43bd87330e5e2cc459c86010bb22cb20a7c085029e26220bec08500d61dbc0be8ac1158635443f5819780622afa0bec0850641053e03584030816063c0a7876f009e1f740be84e109d211a40c58d5118c1062e0818d5e82fb02140358df51bf22b020b0c72f0e622b020a7c08700d6100c1d483a3074e102c3c5813d0ef6053c23485d900ae2d620a7c10307f104f601893050709048e042806b131226644d48981132a1fbc89d81230edd021e043802100d6104c8c941238fea24544d888ed0a7e1612084caaf0a7e2b2a063c2531439021e081808700ae0f6c04283a3131226644bc8265031e04240858f0907aa1d2405ec0ff1d09021e04284030046003c00b840b004211a408189891332262c1fc818f08b6357c786825500fe25f45da8bec810b031c0438017001e021403580bd18b6016c26b8990817b02f40918359010e26ca091c0c7017a0ad415f806b072e03365f48fb6818f02f415a82bf001e021c042806b07520e8c1d38021065e1e044c8871d095203fc05f40bd80d6031c066812307320aac05e4123819a031c03583a9074e203c408878b260a0fe43bd921d26e602ea066c0c7020601ac197800f010e02141d183a7004202fc4c8871d09521e545c9806b010a021c007832f0046264438e83a3004202fc1d384a90f2a0ea49bb40c7801e005c6038087010a264406680c681e30b0c12040cd80d6003c0438017004203e405f80591a920b7c22c883903f20e4c115880f02a5031e035871d001e021c20983a907460e9c00b83a50952040c02c805b05ce13742938393101e448c8468152817b0cbc15982e717ce46cc5c940b78e263542043c0b7010e01ac1988085001e005c1cb87c91022202c57a8b391ab21c7405e80b514c6028c4ac913b122a4314073817d139e296426a40b780d6021c06383310a5e104c066813d06b202dc007801714b20e42066c06b010e031c198871d074e0ea413b875506aa1bec1598390818f021c0358331072e021405b8951031615ac043806b101e4c145808d5f08be35845f4837a816f15ac043806b0662021468680b514b602dc58680f10f92203c405930516022c1422f913b019a243449480c681e32c342b5841308160084348923d0aca27241aa81850a86048c7638a84816f1fe42d940b5816e02d2066c7a30ad6104c20589c90aca06142a18f30818f0c145428dc90a7a14fc06f8af0816b1c7405e408780d6064c0ce81a102f60cc40428087016a2cd457a8959139e356438e852f017a033453180a3059e03a4427891701e21e6c3a780c7168103c63e4880b22762ce2063c08515ea1dbc3e98b3909ba0b6a05ac0870342067403580c7016a1dbc3ec87d504fe2d9205ac017260a1e8c03583a9001e0e94405838700b2149c11880b4818f021403580c704ea356438f8d511619031e0358193033a05ec04280c70f921fe44058a7b01e214ac5ba40c780d60cc404280c714b6053c53d40c780d6021419880c716022db40a7c74f0a19031e3b78193033a05ec0358331010a117c3f580c7109e03c43a7850d12a2272406682cf038d03c658689e712e21c7405e80cd059e29e2063c17b010a01ac47880c704fe2dd2063c3310e9e0d6c8cf850d0a7a2c142c087130a2a1e6a043c06b101e1dbc0d08331010a021c38e871b0e262bd457c8b050faa2c3450d861b13f9021e035880f0ede00c40d080851aa2021c05e8af5161a1f5458280c195fe182a05ec3a3074e14bc2544087806201ac6a8880f0816005c0c98075033a068419880850046003c099879d0cb2021c0eb805900d6203c17540878826102c2b280bd09222bd44e48b0d1462150c12782f8810b02140f9800f002e021c03580c11a1a0162060c06b010e4434241800f004203040788008810f065c0438085090601ac0b08ead03760784063880f009e122c0f98023001e2604052893705d22eb44be825103e6008c0078325130a073c0a781ff1e91031e0078483004205840638087010a07cc0358023001e073c0a7825d1d2109460e7814f1ec6084c7a441e1801e02140f982508377058404389a482c3021c042806b0376058440781e114de01ac4078087014a25940ce8197260a202c198808503e605043c48385015d05860dd806b066200840b082e9033a1a441ca835518a905860b0808483c31f24407880b14de2d94388814f069506ee00780211515065e007808503e617c20b0c1f31b3d053e0f98023001e073c1d483a303761c6c2f08659037229ba057c3a9074e0b4c49c873301ae1c6c86c4087810e0214133869b015a07cc03580af1b0e3542057c087010a1a6c0f980af01af) (ReplayFast.packedGroup 6 0x302043c0a50f92021a052c01d00ae02149828abf014a378c6fb4087810a015c0358aff032d007602b8055010a01ac20a84030752007420587890f1e1dbc08a81611586333c562405780aa0214035841308060ea41d3805702c2021c185836f015a02d4299871d1aa21bec560875506e62f1205ac01d0752105402a808500ae0584205840300d6021c1b780ad158a029418587c90046003c05a80bd0a5a2b043a7852903ad02f60358023001e2bfc21a40b5803a0ea420a8055010a015c0b0840b080601ac043836f015a2b1418587c9016a05f42da80bc816b4a9c296408780ae02140b0805500d60ea41d3808706ea02b43c0810a810f021c02b808502c2015403583a9074e02d43c080a50216015c042806b033a095457f8ac1237228e43f78a44816b015401880ad03c24c1409a9396810f021405a808700620784982818b035d021e03580550826100c299871d010a015c00780171aa202945608aff0ec5015e02a806b07520e9c3b787850ef2053c0438d510df6015c29780b50e5e1cd428a8999135226044d8899505ae1c1429f83b0816b063c4cc408780aa01ac3c4813c80af0154756876f0376053c035841308161cd416282bf0e5e1cc44dd805714c62bd45a08b1116720b2c89d85db121a273c440830503222a340b9830d0795015e3b787310e6a06ec0a780550a2a01ac0c780cd05ae02d448a891711da3a4c2c1858708b6031c5948acf068e015c04340c7831e14fc2a08aed13ce015c1828a1d018e09941bf40cd8826102c4dd87310e5e0afc39a802116ea2c84066853f060a0cac3d08d6a837706ec091c123243106ee042870900d601543bc87850f1a0ea41d3840b0df600c405681e123860d3c6a64123810a1c240a7805500d61de41d4852f035e078487187350e5e4a44091808d1aa5053e03580550ef21e143c683a9074e09d437d82b317ba053c2509218829f104c2018d0d119105063a6834d0f460a8c3d58141138104860f282a6819b29cc0668a9a81bf2c1457e860115f103361658b75061a46c444689291b920a8c29e834301be277a060c527049102de1d483a51b061ea4510866d0cde2c2c53540a5810a01ac09080b701810156042806b014a1dbc02a9291019a2afc0a78be904c602b20a7c0a50ede021402a9291019a053c98281bb1565053e03583a9074e1e2c0a740cd810a02943b78055252201ac1d483a704be02b43bd80cc81ab0c6453940b5816a44ec39d870314b5031e1a383411545021e1bf8265018d0156052876f00d60ea41d181bf19f202943b7808700d6008c007805506661e2c1414055806202943b7805500d6003c00b8fb717d21afc36282bf01ba03546ea41bf80d6008c007871b0e3e1e1c3c181d71ecd0296043808500d6008c00787c9014a2b043a78b9d018200c48dc90e11aa2075c0be8ab714aa28a45c981bf049e1e441378f4082fb01ac0428ac1018246e40188d51038e1fbc539825f02f9071e03582fd14c605f65c983190f22042a060cc4f15662b0c3f58abe814b1f24042806b082a100c38980a515fe14ec5978120814b01ac052819d018102960358713015a354405240c1810a09744fa40a580d61c4c04281610f92003c00b80a5156605f402c40a58f9224f40e380a5254e042c05ec319196902960568be717250156042806b00aa029405e80311aa2030456041c795fe008c007866a833b09541328ce713d5065e00780170642016205ec08500d64c1405e8d510243158c49e8ab2817b02b49b98d5f1be60dd464c40a5814a021403583a9074e1dbc090878b017a4a440a7c13d0ef502f60358031100e02f40a741218ede029403581970062201c05e812081bf037c590419780aa02943b78197010a01ac9829291033a2fa40dd819d00d6063c09041bb810a0e8c55f845f04c63e2410a8236833b15740564197810a01ac1d483a715662ce43978807166a09a4056810b0df61d541878a8c814b015403581150ede02940f08121029f0ea41d3877b0e86354a0a0c53d01be0422090c7431aa6042c5f482271e25045639b808500d62b040dd8d510fd61fbc0cb40a580d6021c0428709016a34343e480a5031e2aac52a81850e060b4489d89c1121e0c145098a7f022a05040518ba722310456035830b0f163a540db8b92814b01ac04287091a1a2acc53181832276273c48b83051d262a3412f88de80ab021c042806b0dfa1c6c389871f00aa02f405287c90f0e05040518121031e2cb453181bf0229048655b8a55037e0d2a05ec0851586063c59c40a580d602143b7804f00aa1c7c38d871d0046003c0528ab306e20dd408587910505029604287ef0afa2aac55b83ad154e02245d2405580d61c4c0528121010a1dbc560804f0e3a005c20583a5029e2acc57a87ed166a46e483c8a3906ba095402a8f0f091602f4277414f8ede01ac38d8085002e102c3f587ef157e2adc8dc907914522fb403789c1166e1a0c0f84121810a1dbc560806b0806005c2058ac3167237d48dc9079148a0b7412a83671e1e467c2bc931b1e190296043806b0e3e003c010871d0f0e3a040a04087810a01ac1d1800f0042021c38481af029e1f2409086fd0e3a1c6c389871f225a1e0c49b8991133a26a44c080a51d0e3a3c2e4834a8243266404280870e1206bc0f0806b1aa2053c3e4841307520e9c0108989126e)) (q (ReplayFast.packedGroup 6 0x83c33492671de1029e06b83dd011a23bc78a85ed0d4e03cc77885c721ba41ac88d88f31142226444f80010ad607cc41688a5107e189c1e28737095645ec74281b90156029c241924681e7023478a845701d20fe447780d701de1a9c2f683dd005247ec78a93731dee18dc014879508520e8422b8f3f1d0a03cc366859f26060f5407e8f1109fe2ad420881ff10b22d9a07ec00f0f2a10a4032850108a2338420e849f092a194c9b040f3885200ec6658d0f1a824df483c91d7226a0162077c3dd11de00ec046845707f24dcc78781091d0a009c07f805901de3c5403b84531dee01d49be820f1de20a3c6d7914d01fa0f547c7856109062ec2077cf0f02123a141ee86a701de03cc778410987ba00ec8688a6511323c448298113115a49241ea40f3805200ec21783a126e60a3c07f8df100b23bdc0fd863717aa3c448a788ac81df3c3c1ee803b08ae4374835911b113200042b09053022622b41ea814323f903a6046810b04263bda06fc2330c6e185a06bc08d1e11035627c88d4819f0f7496b40cda29e059a063c77721d5030639282e1053902f60f49108816f2bdc93e8eaf053e3c6c264904a816b3f142a28e4a815f0b840e490b8814b0294057808d00fe3c7c2a28e22815f02947868bb31e11029603e808b0112391c2a28fc0810f003c0f581ef004902160078abd277a1f0a041c74115c101ee20f83f1240101ae020844b07de0f4a02bc38d1049015615982bf0725013e95381311711008e1ef8eb120262f44772402185560ad41cc401d85660afc1cc401789f22514741400f8106015c01880550ede00740358021001e138c26b8b050fae2c3482391b90aae35444e48a310e3636a42ca91170d06037a007c01d001e005c12b80210106015c02a876f003a01ac0118b050fae2c3482391b90aae02944e48a31016a13c2011c5dd0039008600e806b004216ac03d801d00ae1194241808300aa013c035802317de411c8dc855702fe0eb417d8da91479008e02a804f003a015c23280830ede003c00b87d704ae008a010c48301060154027876f003a021404384e7015e00845f787d700472b8c1d68b4c80430214035801d010e020c02b8023001e005c0109047237202dc0bf819f131502de00e80570aae01ac8dc9047090601540278087015e020c1d682fb147a02d60818da8815f01ac03dc71b00f5029602a801d00d60e9c1d2874f1405021e62e80858106007427184cb09ca021416a82d712d10216041805700aa1dbc00e806b010a021c38d80a5169a257458a826d03121f5c0c38b55108a411c8dc89d3147a33346138b44810f020c02b80550ede01ac1d483a3010e1f5c67c8b4c814b1c6c38f8a66810f015c018806b1aa201ec5aa40858106015c01880550ede01ac1d4800f002e0e9438680590a4e021c04287d70c022d846f28a6a810b01ac539808505c2028c5ee83331351021e02a804f0b8e020c05286011642021c4b440a581062c644b0808783120c9a042c08300ae00c402a801d00d629cc59089690e3e06240678d5101d22dd442288472142444c48180ef248214f44ef85150b6206544d4408380ae021402a801d031a01ac1d483a301061c6c67c40839586359c55b861b0e7d01ee02b806b075233ea02bc08501062afc035805701062d9403d80550ede1f5c5b68d5104be02b203dc3a9074a1b9438d807b015d020e02b80550ede021403583a9074a1ae463c80ad1aa202bc38d808280af378400e405580d60074406880900ae015438f85e507520e8c62c81530392177a02ac08700ae007403587f7101a01543038b6c80ab01ac00e880d00aa02140d1840b082a1fdc02b85e50d2604840794055816a029402a8347010e0b5c00e806b101a1f2405b8a97017a4afc1bf40bd8306269418289da816f021c3038056814b021c02b801d00d6203405240b580aa0d1c04380570bca00740358809101a1f243a680bd14de02d405b40bd87520e8c18688df1122054c4d1871b0bbe06dc74a40b592663a4c46f80a58c0e29ba043c05700aa007403587f7101220343e48b6516ea09a43378347010e29cc0528a9b0e9a4aec46f40a580aa00740358809010e1fdc5ba8057101a2d943378269081610542f286930eaa09dc53982cb068e1f241d483a701aa0de444889a30e1e2d3438d8dcd0df5021e00e806b0fee20245ba8057101a2d94337805504d21f241d483a704ea1c7c0438a9b0eaa0ca437d82bf0605021e1a3874d0f5224cc74980a505aa021a02bc01d00d61fdc404880d00ae035c5ad40a586fe0624043c9a91a1a25a202bc01d00d61fdc406805701ae2d5a02bc055003a01ac3fb880d07520e8c309862101ae06f4506871b0bb2177c13481c90f1629ac18c810a80ab00740358809101a021455f8ac30c0e188439f401d810a01ac02b80870ede007440380a5158500760358055010e1dbc3bc8785003a02141d483a7252204f437d40a5810a015c043876f029e295438282d100d601543bc87851566145420983a9074e102c1d280310fea1bec56587350e6626ec5578109157637bc091873b0786243448a8aa7125223b426f81410b063ab453f8185060a2702043c08500ae015403583a9074e1f240b080a500621e040438ac115861d3c2948ab71b96015c04287c900d60294018808715820ea402a8161074e1e043a78529074a) (q (ReplayFast.packedGroup 6 0xf4402586bf0b5a263c06380488363004c047417f802605720b2c20f04363de20aec08f02230fa481d8b6f00964192047c08f143e3f32047c08d02b9004e088808f00ee114c03280130c7200a40b0803b07f241e403a937d22b201640fd8189036a070c0b28429158a19a20b2c1110052023c01d816100260fe403b845326fa096c1e0817f22b2016483c807500ca07ec0c481c1229e05948a683db028604340d881eb81121d0a0d8cf0d1f823f6476c8fdb10a245bc75184831f1d044608880130362022417041b19de63c341038efc82ff004c047845300764df41fc937100ee4d4a047c01307820444047412981de04a20a6c02b07ea125c5a5408f81d6023a094ce3300fa3bca088c01307820436045801681a3230c0944013821a09640098161116e36d41058d8a8027043431c80130852037490e80d104b20a0c0868013243a0374214863901a209640bf8f8881a34c943ca81350b9a174c4808862802709640098e470123082c71c401385320434453921d01ba09641d0803500fe3f641ef81eb1f120c0411d8013055603e413b82571b5e3dec048889911463b64417905309f60804088401384b201fc1ef8db3006a10e4002810d036e0e8424590d11132227c4519053114a20fc1e38dd3095617a42f783251fb6004c76c84fb10a2024c7708b6b01a2053441780ab059e080c0d84013821a00a400943258ade0c8627c8c6a860309640868299114e07ac7c4807f07be3f6460f838d05560bbe93a8ed9024e0b1608191dc83d709640bfc07f0609004e0bf896703d6004c04d82f884b30a6408686431a660b14229912b116e0f84399873104b20bbc0468da51b8235fc11d8837042622ec085889b0f2a04d432a42ef88a6190c69988b70c72317c1f0912b04ce196c0468da51b8235fc6dd8a650ada13e410991d91a6a042c241810303a90b1614c808d01020f8416288a7064244dc3ca813525ee392c32a823b060220da162c299011a0204086802907c239244538321058a0a3c60f813101f20494061823b1c26120c2bc8bb0858b02340408e49085e1ce416290d114ca227472588bd12160bba190c08d062f0204187c10b05fb084c71a42f9a29a375214cd049021b043414c82e383de3d5214cc21b05310436171807705f20bf40cc8453137e050c895824b07c20c3c0468f511d223b247ac80cf012613fc0868f5710aa1e5409a889d0ca90c3e04682e300ee0be417e819908a626fc0a1912b0496083c74c8f771d963dfc186c19d012613fc90f41999a5e47140cc81fc85fb0bf46a7430584263dea17ec08d05f7042c11182131e810be69ad82e285ef2b8404e8024856700cc1244129885204a415942ef84760bae2bc86b708c10b8e1718081011a0b2e1658e2e85c70b8c72382e9843638ca171c07f05c30a647aa42dd827a410a16dcf7d0e923dda16bc7d718490b4e1ee927485a310a428381848597083c71a408f938629d40478016858b02347098e490e72033e1ee9275019e0e342bc823a8567141c80e40eb80fe03aa155c07f1d450a9e3f58be48293052418b42a3843a20ec7c4429d84ee007c9bf4299841e3dea0f0c1631211067e0f0819e83df086c1058f4683ab0a3c56c40b988a635f2059c69516be08fa058c28b1579010e033850f022900b60da802d00ca010c97c81d5017202c405981ee852f07ec0e18188852b122c1ef91e121a108267ce82091fb1065e0c281970ee90a2e15d910916bd0a0e7238e3904123e22140c63d21c509fe23e84c084ef0a3c0988c4c84eb448408a4267916e1b9c133426d82624dfc14780f9250d09a65e18be084cf22dc229818522561bac56a851284cb08741058f8a80db10a403642618f2a04dc147833b067a0d5418442598c721afc3494257851e04c462680c3003e120c1d7937e84ab18ec2de425389f62a92043c0871539094621390f6849705544f94249820643ba120d055219108c618882968457057c972421f9d563a9c41a8e98842b078437641ff800e37520f8c47f0a2107be9648c4a83d7101420087bd02c615a20f0c44f03c107a61258c6283c71a3c40e41e18a16190408a41cb8f12374468841b9837208ec1b8810a838f14042288114837f1e3c9e541bd8076096a0ddc44f22fe26ea0dcc36d276d068e5dc839906b227920cfc44f18be41bc08a419d87c64372084c3f50056042200bc017011a3c2a06fc03501bd005e00b88ee8213129407f897b00c23ca40e480c4814f0fd407f8f291355005e00b8453014e4dcc0468d53005600ec1fa825a802f23bc05383a108ae04241fc808d1e2a18bc01d802b26e6115c54a83f51e1e096c200845107723c442b08483002d003e0078280832f003c10f4191801e195a0c7c00f0d01063600785228317003c8134189801e2ea2070c00f01c1061e00781e28173003c05c4185801e30fa0bfc00f1dfd05f6007919a82cf003c6bd4161801e36020a9c00f1a29053e00782f68283003c47c413d801e1d42091c00f22f1048600781ca822b003c20e4025801e0092084c0a708ae0fe40468f131e2a0f842f6803b00564dcc22b8a9507ea43bc5a5825b00ba136c2288b1b0ac232ea07ec0291dc6005407f805881e700246f840ef841e0f3a074c57b1e79029e22b80a5001e03a49b9845707f223bc06b808d01de10a43ca80a70c7230fc77b85030a0a) (ReplayFast.packedGroup 6 0xcfc066800b009218e40b381b100ca114c62f819703d20d5c1388b9523021a4c2fc823d0dc21bbc016879b05a2063409c82a684e3467c1b3836513c907a6992877f03a20d5c2d88b9d054d065e024884d03a1059e3218013067e033402486390362114c62f88b681e718e43218013067e033400586590cbe01242e685d301e6067c032808e820f0bdc93340f3867e190c00980cd0016196432f808f016318e4229818501621e62066cd331bd102ce01d912b162e02661cb83510731002e00581b1009203cc31c80b3067e004c0838669080a02640fc81fb00762c5c227914d019a453c25e86890ad1041e00581b122560124059803b162e0fe4014803b077a483207bc59510ae06b2079c6630167002c19f8049002606c4059803b162e0194014844f0c72317c3cc87bb24ce0bdc03b920c8167196c0cb80999b5a082c6c2406395c23752005c1070d7e0cfc02486390cc6488c687840906b6317c14587af24ce00a417b80f30016018c1c882df039e0054138406388120d6c3d792670ba622dc1c780b315c221d404c8166801703cc02481070d7e198c91184090c72343c62f833f05160d6c3d7926705ee00a46a082cd07fe002c41284cb09ca018c240400b85ee07a4268800b090102ce6f880b281e7012408386bf0cc6488c20486391a1e317c19f828b06b61ebc93382f700520b941c58ae101e60162071c4b901c503ce8ac80f701e50bde01481fb03860bdc8a642e58092041c35f86391a1e317c331833f05160b3401482e5104a13949128e7e85cb13a43a08e7e859b012408386bf0c72343c62f8663067e0a2c014805d059a2b820f4cb8b05ca0264570816683133d7c1b783151956260c3e78cac820f041c214833f0092004c31c86690b9a174c0d88185049a2402094c1e90251041e083804900520cfc00986390cc6269c1de91a9036200ec83c937d00ea2c8c344824d116e16c4074835722b201640fd8d1b229a062417180d903820d2414b8d19268909366d6808d1bd507fe01481fe83d309340f4429786be042c1058f86820f012401481b100ca114c01d807720f24df403a81070e62456414b8058820f06c401d84530092174c2e6833f00260d6c1338185020e16c4074835705c60fe449390f901ad06c619f81b0820f00a429d8ad10cd6041c88a431586de0c52059d10901650d7e10e82131ef102ce31c84010cb602ca1aed01b0102398a1adc6390802196c3cc43579806406a070c0e109810d564268baf03390d3e11d8c0314a50d2e6cc823e868f0d1c1058f9f0ade3e72179c43d11290a26014810180820fbc86940e981d20d2c1a7901f1e6103d60fd828907120404179400981ea00246f89054867b33b419e8cee86a714243b9435185ce46b2074c0e920523cda1a7c5770ade3cba1a5c57f0af615cc79c42a786960a9c61087ef17c50a9e3f882a6869b401c2b790088697303460587ed17c10d264268b0f03a10d1e2bc857304163e9a1a1c3430ade15e47ed43439fc615cc7ec433f867e2314024433f809200a413c80ea84e300a41c889dd04e1002e0058fbc867b1f2c67842dd8cba0b740e84315990a31d418a8caa865b11ec23b84ee863f306418f8cf30fda328a18fc7e70fca1f7c650431d8fe21f64659431b834e12b40d7431987de49ea188c367010909962b9857904ca3f8a178c4a701850b8e60a936b19e61f44650429984c6097c1278c6484b309646188c8c84b3096418d831519050966637831118e503ae47780ea847f2e5411f86968497070401284090cc9088e1b383630d2d006e32f8029218604f400d81ce83c71ed42cd882283bf4e0c8478ced0fae327a0cecc7106d631dc1898c8682ff4dd44348d0503be1f7c658417382e631f418c8ca282e70c7c18e8c7281d3169407441658b8e0c9a094cc4518a21f44629411d89561522088c0891f8103be3a18f0c80930124171804904360b82024c01301de012404686431a663d4c09481111ea20f8c08e92ff08523d041098259021504767ab91731eb215b45db811c8253092c97f4049811604a48b9808d0091035e5dd80748093059407781291a7e035c3218d330076114c31c83ef24f6290c02584bf00923c441f190dd113a22f41118837021608ec35f878b12260b1c0b9838b0e82078c4f2404980760fbc52184bf096e114c93d85e505e2190c6998103009201840f985c707c6031c4794165811a03bc09491e9041e3dda094c01302c9035e04580ef05a2092c2298639002e0a648b9824b01ae005c0ce8899011a22bc7878f110ac210c427c83ef251503ae0758a75138503be077817f02510a660338041084e4d648818eb307d20f4428740ef810205fc04580ef1c2d080e08183f5029a152c877803f007a07f42608c0e82ff18e40bf81b104060bc414c84291a9e1e5412c86e50062177c330432b80fe38ca180c07f1c190a660d8804107de290c25b84bf05e245cc10183011aea01245778299043608ec7ec8fdb1d4615bc2e384f9064f2ddc46c92d0860305fc45342ab8916405214cce3300fe3d52101c1b10c8634cc101842904b2080212dc5c707c6218441b4259826a112c2d083ef05e20f443c942038c8634cc0d8804102fe02048b983ef05e2290c25f84b70092229c04689cb1c92392c11d8e0b07c60c92100c08122ea38c410e8e2e818f1aec3f940498896))))) (q (q (q (ReplayFast.packedGroup 6 0x93c0378290803f0e4c15e831b1ab22b7484e401b84da00a4005801b050a2b7422a80c28037002c6a680630272007a008c0150012002c00d81c9051e410c52387530022010422a81908037002c004801500522b74028845501fa006a007c01501f2002404d800b048600a488b80af004603741428add00c6115405081ff03f6030c38f80550382003c091819506d22b82061c0a101f22b648e384d71395005600480150f2a026c00591170b4202bc0318d4d119e443400f80c3062632043ea8c7e818732443ea8c92803f322c1898c7a802b002400a81ff03f207ec04d8029036e05ec005904902062b740318b1b01864434063801f21760e4c68b835916f62e645fe8d951791007e0818009013600a41c191c703ae016c00f80cb0336132c06e8240819704e46728cec818f068419890bb0726345c15e909c8187002c004801503fe018c0fd809b222e003c449800b0012445c04d80af0ad64124453801500522b7444b80630206090c01491c70532016c39c83db01863f641908fda8187118445d889b21a202760408e48802b0054028c0090cbe026c014800b01ba0a140818add08aa064409e926708f611fc23b84f100a2048200ac00b00c600240148015221a059c0e740158012026c014800b222e0a140818add00b2115400a80a1039e0ccc007409b813600a429d8a5d109a0272057d38303be02bc3f787dd1a0d02be0ef9383195a1f546544063818e018a050c65f027a430a011c1310efe008c14e4099824e047a02ac75506521e6a016cc9719a21f5c66a4023851e0cd462680c3024a0c2423c82bf24cd003e61082d717c50026011800f0852002402a8095005a2f4c00588c50bf602641408666812b10a420b85050a06499c330402d8a62068429c4023869e003c214800b004627a40bf4023801e002400582430016004c21486630cce174c01685a1004500b631e8303060e0afc068400f8012003c6a6834f005a2f4c005867901420e4c1ac8063050608243b38c2c805b002c004800f012a0d3c92d80c7015e06840168c20815f099419e40a180520b9c16f809d95064aaa04acbaf0ba6198a031c6a50d723f7a007c8c50012002c33185d5001e1f1485e8367258e0ab44538d4d053208ec03180af0339018e014800b112e375400a911d01f201840d683db0ad60c142df86b71335003e004800f02fe08ec005803384860a62007c6630ba62b44082800b0cc6174c56882ad0f8a0abc29d884d048e00a40e7801500be138c08c800f025205cc08540238a760d544ad810b1ebe04a2009c7c50f7e0ab436f8ad0801f03a40c483428013037433185cd001220ec09a82811ca9002607b86630ba617342ea85bf1a82002c014803324b60e0c0048063038607240fc914d001e0254050809d06760bd4184875d0cce102400988a71806069c8118eb9004615ac07a409d87120e0c5708193064602748908cfc812b025413b40a180660e0c031914d0196002c01486630386003c0e4800924b6174c5d785d5036e05ec050833b06121bc480c891d005a2ffc50b8b7c81eb20a463540a1870645340fc838915c2198c2e98d410342064c1918867013a1274083406380660e241c18ae1262d00ce33185d3001600cc58781c903f20cdc8b2817f22660462019c0f70052002c44b86630ba617542df8063057a0ab41218ad101ea04640bf886f217a1efc1df83370de2049c0e280a1004a00cc04788a705323a341d98899113a229445e83c905920bac96240f5826203e49844063805205e407a806282f300a433185d315a24a640b3c0151ba9046614c823a81ef198c2e68d0f00160a24583831881c7164c907409d813a415407140f38b3e072a074c7e50639033621492688193058445b40b3885206fa058c5a906ed02662e68254810f0e7c782402d8e6e373a009c18b02f1002e016864300260cfc066800b0f160a5a024cf8f04fe0312016c64300260cfc066800b005a0124043879503620194229817d072e02c401d81ff273241e2043c02d0c86004c19f80cd001601240d880650132021c05940998092190c009833f019a002c01681b108a6019405880990cba032413382e70345026622986391b32317c45b80988193074419782dc8163196432f80b0810f18e42e685d30cb2197c0cf402d805a190c009833f019a002c043817d00ca0a141ae4087805a03cc3218013067e03340058049005206c4032912b0076026c58b80871a860fe48a64087889e03a416e81d101920ccc043867e81d30a942dd81d28173040c07b409b909a41fc0e8402d805a026c0d88013067e190c066800b0f2a01242148d4d030a1494168909500ca18e4229818d178a00a40fd803b03822f74288937d00ea426c7d0409b80260cfc14b81b108a6190c009833f019a002c0248639013616c413388b70cba317a04dc1b1007600b402481fb0052190c009833f019a002c3bf879106ae019483f80b90cba0614133827101d2009423f8513013604644f2824d22a503a63218013067e0334005865d030a00ec024845320fe18e40da85bb0d3201d41fc86fb05da0cb205cc4530c86004c19f80cd009218e462f88b701d209c40ef402d809203cc3218013067e0334005802d000e18e40d8816701720a5c0e8884d264a0ccc1ab85b101d209a20b3c04901e607fa09cc347068500b607986430026) (ReplayFast.packedGroup 6 0x392439c839f09f215b4245851b0c8a4572083c08101fa0e3405685ad02060b1494881ad024e050c08285450076056c0af934d00520be2082c8a7011e3924328873910a2384a07ec0f90262477207dc0fb026206ba045c0db25f5005e477808b014a47a400b4097812e2f0206dc0db01ef088494d85450442484a070c4f509e611d407040efa3d223ba06dc08d01b503a61f08cbc80af169c09a838d00ae43f46e140db844229f411080c7a6b6484a02bc5a70f1a015a060c07f1a3d02f6200806e809b442405e804c80df0fe40de405f80fe3992023cd270182017a00ec01d00de011c04080b4808f0074037804726b60142037c08d0039015602084c901b60484825404781163c4200ecfdb008e3f6c02a935b0039011e804854500a9008e2138eb3273a0f9a007c02b2092003a00dc14d0ba20942009c7c90025005600a80110036007679880891fb5006e0458011050e005600d8023002a00443e480470f4a01bc00e8f89072e06e421487c9001627a465686ad0609007694b806d0f92136441387950852002c4f480e9003a05fa037c0150022008c00d80c7008e1e9421487c9001627a403783970372018c656406f907618b421d87a5073e15dc0378ed904163b32074c4290f2a01b4097883b0cc609f43909120818f008c00a8110812b084c71c406f89fe051c483401b802a008c00887c90b62002c02387a50aee006c3e4800b00c5011e00580891fbd008e00a801101dd007e47a87bf0eb2045200ac08d0029006e67880230f8a0d9c0c18c36802b0044005801b00de025400a808b002e007c1f18888803f113402387a5086215cc00f40958022022c784401f9172007c92f88af04521794490854f07b101be008800b0d56005200dc01111dd004e678925b222e004c18f401581163c52008c01501d200540638011002a03a400d801500de03dc07e808d02aa025448f8fd115aa0f7420692611cbe3a9a07ec08d1fc503de0468fc480df005403780e881eb084c7cf40e99f3e082c7ed40c7811a394c04cc2131efd01be04680151efe026400a863700de083c7ac406f813210cc037801b002a3f8c7e283431dba0e7c27d92eb2315026600a809580163fb2037c01500161aac7f64015812a0054135801b0f92002c063809900de025409a86ad0f4a3092061c20b1f2502660378095002a006c061826b0d5a1e943e4800b01ea05541058f9d0ade03a485e87bf0eb2026207ac39f01ea03447ce86ad0f4a1f24005856f018e03a66128cf10342097c65640d18d5a10ec31b822d01d1030e00a9007069a005400d806f012a13e47c980c3200a1ab431b822d22162c9a061c44d008e1ab43d2863711c5025600a801b00de030c0688fc1012a032c2148795026a03dc27b886281ef3dec7e6800b221623ec16490ac812b032c2268047085202b40058795026a025476c85071a6243ec0b5936703da0f6204acf7b0c6e1e54226839f1b6a10a421d84ff25ce083c43d88991eaa239404a90ad046a195429b85e507b64eca068c01501a23f641a180c300de006c7bd84f91f823f3421d87a50c6e0fec885889911c223ec2a4854d215a19ec1e1814304520ecc03c85bf215103d641484ff1dcd03a643e8ae881a3030c00a806f0f4a006c023844d06863f6427c88e30c6e3dea065c3051f11030e352806e803f113402386ab0ae610ec3d288c11172497c47288af0bca2ba41ec83fd02390056046801504b6007a050c3ef1b19007e00a806f0d5615cc3d2801b0f92002c0638cf102062e1c6129387061605ec093819503423b546208cad068a052c00f401580de15cc3d2801b0f92002c00a80c70d564cfa00ac0c3003601bc00a80a11eae042c99580cb20ea3a4445f91c507b64222050c0050c8634cc037801b0f92002c063839f0d5615cc3d2817b19e200a405092e9020609e41ed84e309ae132c5c391fb1112341c66e8ce301ce2bcc68188b90e0611cc42785e703b21b6a063c7c5258e08aa00ac06f0d5615cc3d287c90016031c06884290029034606380c300de006c3e4800b1eae040c0658e9115622edc0cc8b1b1ea60aec3e290c681970f8c93040c780de1aac3d287c90016031c214813513d23092063c0c300de1aac3218d330f4a006c3e4800b018e04c41df8c24818f0e7c05092e91d4a0f6c844821f1171028601d92ab00521f24974810304f20f6c02c91fb24c207e46dd80a11f9d030e7a8806f0c8634cc00d800b015f369401d92ab00521f2413c8dd516363efc0fc80a1a18e1a1c96392e480df0284037800b04163e8a050c08d00df002c7ef806f0141026e04d810a8143042c005809b84263e0a037c011001601bc12d8fc880df006c005806f1fce3d7401492e9020609e41ed8fd5106e299445d8eab1136095a037c00b1f91015603f8e668037006c02a806f0136081c71c409b80fe0152037c7c900fe347c0048e3280ab006c3e480ad00120b8200dc01b011a01460408e4a8037023400d402399e2496c64f401b8036020412d8e42803f0b54527401b8f92190c6998009010202347174015a67e23d43df9117272500462148795026a3504431400f95ba080a004c34f0052002400a80f9001e1df4099849b01ba499c9b4400f802a03e4004809b0016090c014800f119e004413690bb17a6006c146839306b2007c0d08add0bf6018c5df8b991836)) (q (ReplayFast.packedGroup 6 0xedc05381091e52013c06240c1800a028c11d8073000a44ac8019212817f0e241c182c68147023400740518b860aaa007c005001e014411d80a3226e032a051c0a30b3636d4056801b20921ec43bb8f5510420e3499940a39f823f642cd800b1fbe44ac72391731f9a032c1c680fb017e3a8a028c00f000a014489b826a80a300148958a5304d6003c002912b0b361e2c1c68dd110421ec402880c100350146051800504d6166c1c6912b020645cc047807f114e014408340a3800a09ac039c38d0b3603ea02fc38d0b3601460ac81270355003e02880050b2a040c895853d02f6090c00780a31fba3f7c117805f06160e3434e807281470014895800f00a21654081853d02f63edc185838d048608e411780730d464842039cc6918ca2dfc2c282d511e2473c749904e80bf3f741138f8880a300142ca912b089e06ec028800f00e61ed402f858f047e106c20384b480bf017c7ec4051800a16540dd844f020644ac00787b500a20e340f1873d00e6028c11f93a913d9028e20b80e314c101ce06080ac80a30014895800f121601440518515027e3e24028800500e6089c81640739f1216540dd844f22561ed406186410c7e01cc203802b07ea0ee4949908a80e71654895844f0f6a030c20b90351b7a038c0f08641083614540dd842b042a0e3c039918d14c21cf440d871b077a2e4a061c23f0696088c86040739f12028c28a86e51bee3764254879f0ed10146002912b00a20c04751405180a208ec7ee80fd200501460028d5d0b2a06ec22781032256294c3da826b071a04c486085f700a2058c530823e80a30a4c17840339d4e3a7c7508e910ada446a007ca530475001600b800526b60d3c004c5ad001d0016004800500660fbc00b823b011a294c87a93810d160a8a019c00904760014019808d07de403c8118eb914a6247c974815502863dc48208eec80672edc0024009802e190c00280091a660fbc08185ad185201cc02884290f1203cc0198495093e026e8908666812b020439c8e491c260f8c93a40518016014405088a680a300240058bb701420144040873915ba3924014856d09f205947174073802e0014046800880671e2421483ef185214c427a840d0832140c39e927b0b6e054a004c5ad07de002c0048fdf1f823f6c1cf80cb071a1e2c41090bd15de0ce47518f7b1b1a049c31b8e4717563b62004c3ef001600241c68d8d006500260058f8901422b740148219065500160028c03001100162d68009002e002c081817b00e60e343c580d9104242f4002808d1f7e3f1400e8fc91f860e84353856d231e2e0c6778c9f191618dc16a8230800b005c00480730f1616b41c688250e82002c41090bd02060364948808d003a025419c8127000a3f447508fcf25b23b5a002c017000a002c85e830b0c8634cc0bd8081035a050c8cb81050de21bbc0ad86870bea13040ed80990bda1a9c6538b85191e337c16a82a106821cb42f1409981863f9a04ac0fd00e701cc046810b04263dda039c00b00e6023400e86431a6603cc93b85bf0b5a10a43c48841073e040c0bd83b31142226444e882d114a22f404d80991fa2025476b40998d4e17b458981dd078a21dc6808b8505b227c47b58144812b4b9c316866680e7023400e85ad0016225c04a80731fa23a847e78fd50d4e15b424580d480e7042c00e800b112e020404c8fe3138e4b147f38e490d4e00ec03981551db6084c16d407380e608a497a8ce9187a150c2a0867d155a0f1204cc10b013229941098e9881873aac5328fec812b0014046801d073e16b4081800b02f6028c0618fd11b563f3c7ea86a70ada13e48c78b83012a4762061c10b0b5a002c04080e701860262073c2131ef9030e085856d0136084c71a917b16361a9c243409581ce18cc31a8489090a42da004c017012a08ec6fd8dfd201e406c005902f07be1aa42f681f51ee200a4004803b255637540f981f911e61a1c2df90a900e90256081800b012a030c06cc4290b5a131c1c681350a0a06a499e40c39f1209ac18240958b5a025406c80f5071a1e2c41288210e6e1cf408c80c31f81046608c8fcd1fb23b640e68ea28233040c08c8103001606b40a1815b232e1bc437784c1095217d427683db023e047475888511dc9047e1058f9c823b047442890d11dd6228412e82630bda4d7208eceb70d5217b466d8ce90a2e340208cc08f00fe041e0d68e651c2a38340a1939a81eb3e240838f8904d63f347ec8ed917023a8a06cc5ad001603641c681270f16208485e833881b33e2407a80951f120364083c2131f25036600580d915aa09ac7e68fd91d4613e414a87611a1d0366135808f1fbe3f647238739017f0f7c8689077250502562d680951b6a37443c5826a812b03f401385ad0206002c05f809500ca45ec01d814101b206b40af815b219a45343a081fd03ca0a6417040d9870e064c89a8072812b3e241828f8900fe025205fc0270b5a040c2fb81a7035e23f41c38ae11cfe02fc8a68d4e817f009c16080d922ee07f489680bf09320724890824a802f036c00b8fdd25da036c00b80c7046d03a63188f768117170c193401d87c20f8c7df4017803a005c045401d803a036c11d90030116015c083802b15ba041c9ad8081011e39242b685ad07ea1ac407441118262029a083c107176e04442a28ee9269904460408431114e) (q (ReplayFast.packedGroup 6 0x1400486cb014e003c2d682028023166c3c5838d005600c408183f51852006c3d8881f0e8202a2004c00f26b6002c0088009010225249094023801e044400e4011811a0026007935b0012001400780331f9a008c01980091f9a2314008403782020cdc58390bd14da0f5a008c00902ba003a004c00f26b60e841e0801d000a029c007869b001200440198e471fb63b6421c80391fb213ec01b8fdf059208bc8be8f7a80731094216401180120014053801d001e017c7ed801100e641243654009800a029c01980370d9614f4004800e806f002c97e4033800a0044365800f209201ca008c01126b6003a011c0230d95007600790d7000a003c053803107ea040c2d68c29152a00ac12490a3001a013c01f803d131e27540d7813f02b2055c04180e0801f00dc0078fc1012244ac7e2803901563f0c2b680a1020602540058fc9000a029c931801d01fa16b458981a51d3e06b445d8ed50286214c8f2400f8142024401c80ab0206027404a800b225600ec01b80050062029c00e926301fa16b40d2800f035a050c0af815b01360164019809880b300a48a68058806700cc0518fe305a63b72051ca651db60c347ab40338066271a050c0910142025201cc005014e040c01b809102160254005803b006202bc01492ab00b207e40518038815f00dc17d40a3842635fa04ec0950016024405c80a301560272051c0b9006e3f3404a800b000a029c93182c501fa0f7c05581271d4602fc7ec4095812a00dc048854501563f0c0488545006e028c7df83a11f8244ac03480b51f8e001434d801d01d2463a051c037012215147e38ee91ea208447bb40958122151401b8d788123229c00280a7006e0244051838d015e030400580b3183e0252060c0af010200dc4a48236815f00dc00280a701460e340488029015e4bf400580b3183e3f641778ea2817f49d476c40a3806e042c05180b9806e032a057c3df15ba3f32048c037012202041654095858a049c04a409185c200de04680af012200ec0148dd503f2001405392ab006e00c46ed80c90071024601b88aa8073040c01c4037811a00dc05780910a8a002c00280a704d602ce21487890b4e00c489b9263098e48ac85e85050a06470440f872f24cd024604680908023002c00840a180160282057c08d03dd02ae0028135058a029a01bc08d006d02a602d8061007e07f2053c6cf00161b3204ed12b020600141f78ee921ea48fc9c08bb700c247448e984b7097e1b343a086e10b5a14d201bc091007600dc0058103000a00c436685ad03de00a49558dd503f208747c4926301fa06b4343809b8dba1bac254921880731a1c67592e4806f001436580110a8a402c6ed8f93019208447b44011a42601fc01b4005800a026c01c800b0045001604d8039000a45cc008409b8156026c54a809c8137023c05380390016001404e809b02de0f840408e49211222e445282b31269029e01c800b000a1f2404e806301363f347ef82c90156391c05490e707b6029a055d35b013902a604d82e0813b026c01c8005002244ac054809d226e0c5a051c08105f9027600280a90072002c04d80112256028c0b7808f114e0f740408e492112027445d87390206226c71a825704dd02a601c8005002244ac04d8fc100163f7c7238fcd0f92018c16483df014f037c7bd40a38072001400880a3014e00e489591370401029e01c80050022028c895809b0016229c04780811c5e393c72485792235028e01c8005002244ac04d800b1f823d547e68e47266a3f7a04dc09b26b600e404d90490072002c04d810321de152c01f913103fa0ab452582988137023404d409d87ba498204dc039000a0044895809180fe0242039c07f05d100e603980c7007101ce01c8a95044200e4002935b013601cc3b2809c80e700e49ad802b15ba001403982210136023c08183e10a9602b406e90ef007a00fc1fa800d0d661f2405180bf01720d0c6698cbd17e241fc199802d03ae175c3cb40a38d661f243ce83e119a5026e110803900e600147ec876526b6391c6da83f5020602b408490ef0a963ca4751803f007a453480180bf05fe02e476c8fdb13b223744c34073a59e088401c935b00e500e607b823701ee028c04d80390102369405680051c8644ac06480b5015e3f22051c0f7007202042a2894881374d3407b8545007201ce04082251c5d00e601c92fc80af159c5bb403980fe08840bb8e68806f083471c400f9f7e3f3c76b8ea10e9249d41c6810a800b003c601800f00ae190c6998005014e0014895800f01ba015c3218d33006e10a492787890166125404d4037800a44ac00780810146392402b800b1c9e229c8b9808f07ba14f40bd86a70bda01cc39c848b21a2228444c889f105a229441f8b63078a000401b8039015202ac16780ed1096054442f906103ee18aa039c00f010200148958073061d029e1fa842700560eec2e58b4b0b36040c614908b0f621ddc40d88210e820e1c57090ee80af00148959213000a44ac05180dd0476166c056810300ae00ac1fa854b21de428c7948187007a27544c7816315c21d046b78c0e80af001489580c1014645cc04781030e7208ec2cd88a700ae0564913900280af003c0408005225608ec7099003019e015c724409389f6024c8f28b6b0a3e02a40558381059e22144fd91ca809f03e401383f5094a) (ReplayFast.packedGroup 6 0x39349da87890d8a343a021c00d007a08ec725843b015a010c0628a951c86012405890031c990126006866d1c8a17b402783df1c9a1b148188048808700f411d81e7001a384c70d8171001a392c0a3843b0cda2a54721839f0086310461a86c51c9a18bc2e183df1b6e30ec72280711c15010e0068a951c86392c0a384ff0b46010c705914910aa214c41e88e10aa212ac57b8e4500fe13ac279848301ca44e203fc7fb07be30ca021c5a3094249143fd837d24ba1034511403d801a392c21d84210cda1f243d280f50b3a386c2bb803d02e2384c0a380431872382c25080d6807b003407a8e1b0b3a108401e807f222e1f1485e87bf24b64c0c15686df02160a6c12c407f982204bc1cb81b91949017e02f800d015e39240568dbb0119017e03f81e700be00ec223937d24e619b4078808700be02369aa802911ad021e0448d6480bf003402f80891c49017e00681e700bd004e336853d0aee004a03fc00511d60262027c62f0bda013c33b407d8dea1b842e6936080f70e7c28e406b819e45b2034c50b0eae0452023d0d1113e41d441f889920a6122c3a492d7010e18dc049404184263532007d16900a100360078bb7001a03d403583ab008e01fc03e80f71e290036006804107de003c07f913c801b0034007401984f6006404f90f904e9003603f800d021603d41098470806b08741098090801b03d403480eb00fe0fdc07f8035001a4dfa01ac0f500d616fc1d58047023200d41ef83b300fa22645a98f14806f49f4220927f006d003e00781e700f5003e00780d480f701fc007810880d7003c035810680972a1c1fb859d094246dc2378c2315fe012a035c1e700fe01aa038cef51e3649f2035c07d1d0a00bc7844055885204dc13087951839014627c8ffe807b1084096400f801e00f2021c57701a500f603e81070086110408d8043020e02dc02a804322e603d4035807f00a200f2035c043020e0e7c93e85e522e601ac21f80f500fe3c4c7888f0f016213e411d8ef70d4a08cc8be406b81ea040202ac0f50195010e03e80f500fe04640078f1500aa26bc02180f500fa01fc08c8055135e041c1fb8423247601ac2ce85a902223c3a035c0f5020e01fc0078f1500aa26bc1fb846f0d3617b41ef80df1ded015607a810700aa3c4c5e780679de2083c77b405581ea4bba026c48b0a422dda021c07f00863c4a025c4210a61012636280f2802f1b2c00b404381de34e2007c047001e01c4002800f8086011c154800e808701f40688069008605c4023800f005e1114033813b07e205245c7897300fa0f5420f8eaf0056012c07d807f08d23a14026856b00920bca021c07d008e003c03d8eaf008601fc97780fc80970a7c2518eaf005e0fc420f844500d649ec02584c300aa2464233406787e2107c8ea404987862e5a021c02b00ce041474b8042801f01f4005800e808f01245db8046809302340f38049135d02360028873009302340f38049023102360248069011d012608381e7011a041c36180dd008e03fc1fb80490b2203f454383df1a724ebc51740498d860374034804900fa01fc07e83e51e2208ec69c889f20ea2caa024c3f701fe009c250859d236e4a844268048811b023407a807f1222025c07ac1e70009025e02380f5012e046603e88a8812f025c07ec07d11cd025e80183f700d201f403f899724b2025c78883df047605c40a480fc81c71c6c53440c98d864962054c59101c5011e023808da3c6002a023c047011a02a40f392788153011c03e808d03ce4d7a046c0a9042e0232023c047023201f40f380c88233011c03e811903ce239a08cc11900d2079c086807f07ca265c34d86c304761d9408ec5c300af191402b411980d2079c086807f07ca01460288f10822308ec7858f1107be0c92086c4450235014627c839f0b8601445bb864717b22262084c07d1d09041e00280f4820b002c222842301ba18e43cc828b0109040e3b28518820301fc78a40fd8d5e30ca07dc7431e15010e31c800b088a037462f80431d5d03e61f69036818b108406240978256009c9858097155103de7858ef1266a3c2207ac06901d503be01a939481db0f7c5b9404f87be013a074c0c72341039e2f9800a81c711b400540e1a0b2002a06ec6c10015010e213804281b3122c0c040d7a22e1efc3ac853081ab01fc05140d180fe3c42067c8db0d3d032e03f8f08819301fc74240c78846002a062c5a321b5003e007837a8177003c05d40c3801e3cd2060c00f1bf902fe00790248173003c7ee40b5801e3f02059c00f1fbd02be0078fd88157003c6da40a9801e402a052c00f1e3d028e0078ea28143003c810409d801e3f6a04dc00f1e1902660078f2e812b003c76c4091801e3dea046c00f1f25020e0078efc8103003c7e64073801e3d5202fc00f1cc9004e3d28012809f170c9a54039801e0014786400f809e003c1f784570072002c6c6400f801e23ba027c00f021900e6978800f8072115c0074047800a029201fc00501d500f603f8f0e8073115c00280ef021900de9bf8f1b1dc500ce8b580d6804713e4068401d87f6234c6d3401b85824552008c4512451002607f8dae800b001400486cb014e0074007801b2092004200dc00500121b2c007904900460014053801d00121b2c3c5800f084e0e34015801b00820fa41f38eb3008e172c2d680368037)))) (q (q (ReplayFast.packedGroup 6 0x25c95a80ce807b02240288092802b088411280d6802700f4009400b807a002c009c0f507c9002e00980150082002a00ac03f002a002c2cb8443157200fc00a86c3001603d402591731746024c07780d300a303b4062404b80aa014200ac059002a002c02580f5003a03d43b281eb0475012e34d80f5009603bc08e80d08097015c031804b0afa48d42e183df22e603da031c07f0b8602f202bc69b00c615f403f80570179018e026804a80b3002c154803e80a7022407740138016265c01f400b80d6002c0098031009701640794031a3c600fa005c04b0062004c01f806303ce0fdc07080c900de014c00583df01ed002e01880130096018c037803f03ce002c11088d3012e191451d406f807e0fdc07080eb042e0282031c013007e0fdc0708c428097004c01f83eb01c2012a029c48b22e2035408180ee809700d401f83eb0062004c03580150192018c02586c709f200742b7808a802b00d400a4031802600fc1fb80e1007a014c07d4013807a004c018406d83ce07aa00ec0ef011203c2009c03f00da01ac00e80df03ce004a00ec03f03ce1b1c01f81e703d6033c069801d015d01b6036803e80d700fc035806d83ce012e025809880d700d4035803f00da02dc0498089012d01ae035806d80da00fc1f880e1005a03c2036c03f07e21114944822101120384077406b80d600fc0f38483007a01b43118031074241ec4698a3b00de023c31880ca80df41ec469928f106a01ea036c03f083e0fc401583bb0baa01b4043808901ad01b60368089041e02ba036c0d3040e02aa035c29f007d00f601a803d01a6082c055403d811200fc1fb8515021a00fc01e80ce80c72fac06a405f82fe21bc0424055811202c2028c0f501a1013e21d805080870194223811480832d3c01f403180be030a016c22100d5008613991650489005e3e0816d008500364e8800d015a079c00b80c704421ba200bc3f7001a00c482b400d806228ac15a86f30f8e16ac2d48017001a0154027806d0f4a010200bc2b90042005c2d485ab0d1a02b200bc59d0b56018c0568d651ae2355400b8d4a804316a42d582b50de61f1c01886f7056e35a47018e05015a0084356837500de326c26184d909ae48fc64e802d0bfa37b41e18ca680df167415c85a90b56008470280ad1c061ab46b4837500de120c9b7406f9bba37fc01886e50df212a469b848b1935010601880ad00420dd4020406b842e02ba02cc21701b1012e044809e80931144221803e808f0d940424033888e00cc4db404386ca01e2020c6ad195900d60f3803e8047334c0718cc4802f0e7c011400b8016122c00ac01301bd002e110800a80270224072400b81a641ec04f4009811200240218072801305ec01f80090a8a02941fa802902c201bc0bd803f001215140528a950016012402083f5090610042288b3b0b7e01c436580170f9201ac02585b1002602fa004c00b006a35340bd9049002a0124004817b209200540058049014a00a40208483007e022413c80b3010202541ef916f013a0164048401582f60fe401a8d4d002a10a4020849f092a05ec82480a5007e0584005848300ca4d8403e91210b7e054c05183b5089a022444c80b30122027404088ff012900560208495209200fc0b08507025e4a5c0668589014e0054696883b0182455a004c009008d002e01f817b0016114c2a280bb014a00ac1fa806e811b036c04680b8814701940e34063811202b2023c03f00c60294080804701fa00740448090808f044c023406380c60292023c0a5008e018e01f85450016018a023c04701120252023c0a501460404044809d22e6020421b83df008d028e2b8814725ba07ac05141018112028a07ec089013902960528089016900360068d2281f7003473840f7801a3982079c00d1cb103c60068e4c81df003471440eb801a383a072c00d1c0d037e0068e0a81b3003471b40d7801a38ba06ac00d1c59034e0068e1a81a3003470f40cf801a393a065c00d1c7903160068e2a8187003473940bd801a3972058c00d1c8502be0068e348157003470c40a1801a382204fc00d1c9502660068e26812f00347224093801a3882047c00d1cf1021e0068e1680ff003473d407b801a38ea036c00d1a5501560068d28809f00346894041809e00fc020800b0a8a01b405a404180aa0104002808680db0014047405581220106027803f00f6082c01c80b501660e7c2a2863700fe027421d804100da02546db80a300aa083c039407f808201ec01f804f041602d42a2842926c901ee1078049007e013c10580ad007202d403980b3073e18dc04980950426353402c809d0876007403d810f01461d8417a8ffd051e03fc19b8bf300fd016627d8637073e00fc01c80ab015a00ec2289173010210dc20888791086216446980d91a864df405180ff00b1024e020803f009e082c05a80b300e600e4024803b23de028c00e840f0139023e04480a4811b085c04840878112020a03fc03f000a00ec1fc805880e300140618063811202ca027c03f26e200ac00283f5017a0ee2025c06300161ae435780b88093017c0504043841e024201ec05f268600f434d8204807b162c01e823b00861e8c0068e4b01ea01247098171001a2a54721839f01ea386c2d1843b009e39343178db70096382a027c00d01621b1472283df1d85012600680c52006) (ReplayFast.packedGroup 5 0x3d12001c035000500261fb8008803b00141fb806c801303fc013801c800700b401a800900061ef4038806f0d12156c01f4021a676008400e80610052474200ac0150009005e0468b93001a00dc01c820b1b26005a01cc08d172600dc0068dc7002d00de0068221042e35fc00bc0350076015c1fb8029007a005c176801c803f1f2402f40098012007a001c049000500ce10d8000803b00ec02d401780760172009c6530735002600980168007154c2ac8059007d00060008023007200040118008800302d400080151f85000605a804f000201947df4001809e007405a8047028600dc76a84fb00663f2421b926f1f8e108c0008555008618b40014001816a00740278047006e3b5427d80331f9249bc7e3842320a6050c8fe8001114a457c02a4033809e02d40548032808f011c05a404f9f8a02d40238143003a22bc6d280ad07ee01d40148f5100f608ec02780771f9101ee05a80351e3208947e3401d816a00d400e823b0b522ef40ba8fc680a70fdc02a401d80ee01ec78488d3016a1f240298fc704a63b5400e8fc509f22a92029c0b50846014c98d8fc480a701dc7e480b5006a1a9403d8f090afa13e43d2803b00a618dc7bb407b83ce02d203cc0dd01d101de05a83f701c200ce7bb82171f8d001600280090136082c041400b8066002a00bc017001501a6314800a8087010c0054013802601a200fc013003d01d69aa800a80e7004c0c840719b72002a037c013031d01b6834800a80d7246c00540658892002a031d37d00150166009814e80af49cc0054055a3e2002a029c8e300150146009813c809701dc00540479606002a022c045001501060098114807700ec00540258026009201fc079001500f603a800a806f05a40054035888e002a011c3f30045001e0058ed3000e18a2018c00b008a07944db402f855e133a016c01300160c44023807880570b8c01587e10faa1fbc659402b80561f743f48d0a805732bc3e78cb08047002c015803b083e0a7c2e091f080430ac48a5401d80161644010400f8876003c4ec40118022002a00ad3430015004e032800b803a00b401882210c8600fc00983f70016145401786c9016208ec2e187650d5e008c80183df002a00dc04b4031806203c4009803f005a0fdc00580ff004e079c00e802f0162033c0698041013e00d4025809707be17b48b783b3090600f2025c03f11ee002a01ac035113100f6069800b0b7e171c06b81d523f60e5c0dc8c94806b033c04f83fb015d00c6036803e805b00c401680f1006a014a00ec03d007e16a40f383f708de1b1400e403d801600fc01781e7004e03fc1fb80f9019201840f986c7007a)) (q (ReplayFast.packedGroup 3 0xd400b84230b9a174c02282c30366009400c80f50ba61f241578ad1000a01ac1618423000600040068035005e006c0bf83530ca60102000c005006a000400b8015008a0b0c0258031004e06cc00e8006804f00a4000401d806a108c028800d0052499c0f88072802b00540028017084600d402887c9001e438400e400f81ce002601d8068800303d40138089002a03d4013800511ae008c00087610afa005c002802d000a00d401d803d0286108c1fb800901c248ec0078f58805b083c2e3804d00123a62013c74300cd008601a803b00c600f41fb8057084648ec010400f89f2003c75581651eb9000600080330416) (q (ReplayFast.packedGroup 2 0x18c89a800323b6139c0294003800a000400380f5002e00ec00480230f92108c00180790016015c01a806903da00bc0319135007a007c0158465180a118c009811700850026002800101ea005c03c80110041001e01480090002001401a801700f2001c018800e801300a400280350002005c03c8009000a) (ReplayFast.packedGroup 1 0x5c00180f50002001c3a140038012000c0024001800208ea004c5a90009001e0008bea8007108c36280708003001401a8001002e108c03c803b00ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35387 : (runProg 6 (evenMask 217) (s35387,get4 s35387 0) p35387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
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
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h22 h52 h68 h70 h85 h88 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u2 := (R u22 (R u8 (R u6 Z259 6) 8) 22)
  have u14 := (R u22 (R u8 (R u6 Z261 6) 8) 22)
  have u38 := (R u22 (R u8 (R u6 Z263 6) 8) 22)
  have u72 := (R u8 Z353 8)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s35387 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3298,Z7726,(R u1 Z9 1)⟩,⟨(R u22 Z1047 22),Z4284,(R u22 Z1047 22),(R u22 Z1047 22)⟩,⟨(R u101 Z1889 101),(R Z5163 u14 14),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2649 52),Z6664,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u8 (R u6 Z357 6) 8),Z3589,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨Z1324,Z4476,Z1324,Z1324⟩,⟨Z2112,Z5649,Z2112,Z2112⟩,⟨Z2834,Z7188,Z2834,Z2834⟩⟩,⟨⟨(R u68 Z608 68),Z3824,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1494 u85 85),Z4608,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2304 101),Z5864,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2948 57),(R Z7420 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z784,(R Z4140 u14 14),Z784,Z784⟩,⟨Z1632,Z5020,Z1632,Z1632⟩,⟨(R Z2457 u44 44),(R Z6405 u85 85),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3194,(R (R Z7575 u85 85) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3314,Z7806,(R u65 Z32 65)⟩,⟨(R u22 (R u6 Z1111 6) 22),Z4372,(R u22 (R u6 Z1111 6) 22),(R u22 (R u6 Z1111 6) 22)⟩,⟨(R u101 Z1933 101),(R Z5187 u14 14),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2665 52),Z7073,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z455,Z3639,Z455,Z455⟩,⟨(R u27 Z1363 27),Z4510,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2156 108),Z5735,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2862,(R Z7229 u88 88),Z2862,Z2862⟩⟩,⟨⟨Z669,Z3875,Z669,Z669⟩,⟨Z1527,Z4640,Z1527,Z1527⟩,⟨(R (R Z2355 u14 14) u38 38),Z6140,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 Z2980 121),Z7447,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z819,(R Z4172 u14 14),Z819,Z819⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5076 u14 14),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2474 108),(R Z6453 u88 88),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3210,(R Z7609 u85 85),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3418,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4408,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1985 101),Z5309,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u101 Z2740 101),(R Z7107 u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z507,Z3694,Z507,Z507⟩,⟨(R u91 Z1390 91),Z4542,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,Z5773,Z2222,Z2222⟩,⟨Z2888,(R Z7295 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R Z723 u70 70),Z4070,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u27 Z1554 27),Z4672,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2389,(R Z6241 u85 85),Z2389,Z2389⟩,⟨(R u108 Z3097 108),(R (R Z7489 u85 85) u88 88),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z911,Z4212,Z911,Z911⟩,⟨Z1765,(R Z5112 u14 14),Z1765,Z1765⟩,⟨(R u52 Z2544 52),(R Z6476 u88 88),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3259,(R Z7644 u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3521,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R u22 Z1216 22),Z4442,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z2032 u38 38),Z5529,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2800,Z7142,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z558 91),Z3752,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),Z4578,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2265 108),Z5829,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2932 121),(R Z7342 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z759,Z4104,Z759,Z759⟩,⟨(R u91 Z1592 91),Z4708,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2430,Z6320,Z2430,Z2430⟩,⟨Z3158,Z7512,Z3158,Z3158⟩⟩,⟨⟨(R u27 Z954 27),Z4246,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u52 Z1824 52),(R Z5141 u14 14),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2592,Z6564,Z2592,Z2592⟩,⟨Z3276,(R Z7666 u88 88),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3302,Z7743,(R u65 Z20 65)⟩,⟨(R u22 Z1097 22),Z4292,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u101 Z1893 101),(R Z5173 u14 14),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u52 Z2653 52),(R Z7040 u85 85),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u8 (R u6 Z367 6) 8),Z3596,(R u8 (R u6 Z367 6) 8),(R u8 (R u6 Z367 6) 8)⟩,⟨Z1344,Z4484,Z1344,Z1344⟩,⟨Z2134,Z5671,Z2134,Z2134⟩,⟨Z2841,Z7194,Z2841,Z2841⟩⟩,⟨⟨Z618,Z3841,Z618,Z618⟩,⟨(R Z1499 u85 85),Z4616,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2313 101),Z5871,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2952 57),(R Z7424 u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4148 u14 14),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1644,(R Z5057 u14 14),Z1644,Z1644⟩,⟨(R u108 Z2462 108),(R Z6418 u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3198,(R Z7580 u85 85),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3321,Z7811,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1148,Z4380,Z1148,Z1148⟩,⟨(R u101 Z1939 101),(R Z5191 u14 14),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u52 Z2670 52),Z7079,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R (R Z481 u2 2) u14 14),Z3645,(R (R Z481 u2 2) u14 14),(R (R Z481 u2 2) u14 14)⟩,⟨(R u27 Z1377 27),Z4518,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2168,Z5747,Z2168,Z2168⟩,⟨(R u52 Z2866 52),(R Z7235 u88 88),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z701,Z3880,Z701,Z701⟩,⟨Z1533,Z4648,Z1533,Z1533⟩,⟨Z2368,Z6162,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7453,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z826,(R Z4180 u14 14),Z826,Z826⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5081 u14 14),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 Z2478 108),(R Z6458 u88 88),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3233,(R Z7620 u85 85),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3434,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1200 u85 85),Z4416,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1995 101),Z5377,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2764,(R Z7112 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z511,Z3716,Z511,Z511⟩,⟨Z1394,Z4550,Z1394,Z1394⟩,⟨(R u108 Z2253 108),Z5778,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7308 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z733,Z4078,Z733,Z733⟩,⟨(R u27 Z1564 27),Z4680,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2403,(R Z6297 u85 85),Z2403,Z2403⟩,⟨(R u57 Z3110 57),(R Z7495 u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z924,Z4220,Z924,Z924⟩,⟨Z1788,(R Z5123 u14 14),Z1788,Z1788⟩,⟨Z2560,(R Z6485 u88 88),Z2560,Z2560⟩,⟨Z3264,(R Z7650 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z300,Z3540,Z300,Z300⟩,⟨(R u8 Z1221 8),Z4450,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2059 u72 72),Z5568,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R Z2804 u86 86),Z7149,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z588 u44 44),Z3758,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1426 91),Z4586,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2269 108),Z5843,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2936 121),Z7372,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z765,Z4112,Z765,Z765⟩,⟨Z1603,Z4716,Z1603,Z1603⟩,⟨Z2434,Z6330,Z2434,Z2434⟩,⟨Z3178,Z7523,Z3178,Z3178⟩⟩,⟨⟨(R u91 Z971 91),Z4258,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u68 Z1848 68),(R Z5149 u14 14),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2597 52),Z6570,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3280,(R Z7677 u88 88),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3306,Z7767,(R u65 Z24 65)⟩,⟨(R u22 Z1102 22),Z4300,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u101 Z1897 101),(R Z5177 u14 14),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u52 Z2657 52),Z7053,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z406,Z3616,Z406,Z406⟩,⟨Z1351,Z4492,Z1351,Z1351⟩,⟨(R Z2140 u44 44),Z5702,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2852,(R Z7203 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z3860,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1504,Z4624,Z1504,Z1504⟩,⟨(R u101 Z2322 101),(R Z5906 u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2956 57),(R Z7429 u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z804,(R Z4156 u14 14),Z804,Z804⟩,⟨(R Z1653 u88 88),(R Z5065 u14 14),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u108 Z2466 108),(R Z6438 u85 85),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3202,(R Z7588 u85 85),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3331,Z7836,(R u65 Z71 65)⟩,⟨Z1160,Z4388,Z1160,Z1160⟩,⟨(R u37 Z1960 37),Z5234,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2710 37),Z7084,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z491,Z3665,Z491,Z491⟩,⟨(R u91 Z1381 91),Z4526,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2194 u44 44),Z5751,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u52 Z2871 52),Z7257,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z709,Z3885,Z709,Z709⟩,⟨Z1542,Z4656,Z1542,Z1542⟩,⟨Z2376,(R Z6185 u88 88),Z2376,Z2376⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7463,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z852,(R Z4188 u14 14),Z852,Z852⟩,⟨(R (R Z1734 u2 2) u38 38),(R Z5085 u14 14),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2485,(R Z6462 u88 88),Z2485,Z2485⟩,⟨Z3240,(R Z7634 u88 88),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3441,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1206,Z4424,Z1206,Z1206⟩,⟨(R u101 Z1999 101),Z5401,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2774 u38 38),(R Z7117 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u27 Z531 27),Z3724,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1398 27),Z4562,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2257 108),Z5783,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2915 57),(R Z7330 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z749,Z4088,Z749,Z749⟩,⟨(R u27 Z1571 27),Z4688,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2408,(R Z6302 u88 88),Z2408,Z2408⟩,⟨(R u121 Z3136 121),(R Z7502 u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z931 u86 86),Z4230,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1812,(R Z5128 u14 14),Z1812,Z1812⟩,⟨Z2584,(R Z6492 u88 88),Z2584,Z2584⟩,⟨Z3268,(R Z7655 u88 88),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z346,Z3569,Z346,Z346⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4458,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2063 u72 72),Z5596,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2813,Z7160,Z2813,Z2813⟩⟩,⟨⟨(R u68 Z593 68),Z3764,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1430 91),Z4592,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2273 108),Z5849,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2940 121),(R Z7399 u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z772,Z4120,Z772,Z772⟩,⟨Z1622,Z4724,Z1622,Z1622⟩,⟨Z2439,Z6342,Z2439,Z2439⟩,⟨Z3182,Z7545,Z3182,Z3182⟩⟩,⟨⟨Z985,Z4266,Z985,Z985⟩,⟨(R u108 Z1855 108),(R Z5153 u14 14),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2632,Z6605,Z2632,Z2632⟩,⟨Z3284,(R Z7685 u88 88),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3310,Z7774,(R u65 Z28 65)⟩,⟨(R u22 Z1106 22),Z4308,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u101 Z1902 101),(R Z5182 u14 14),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u52 Z2661 52),(R Z7069 u85 85),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3632,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z4502,Z1355,Z1355⟩,⟨(R u108 Z2147 108),Z5716,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2858,(R (R Z7215 u85 85) u88 88),Z2858,Z2858⟩⟩,⟨⟨Z657,Z3866,Z657,Z657⟩,⟨(R u22 Z1511 22),Z4632,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2350 u38 38),(R Z6121 u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2976 121),Z7439,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z810,(R Z4164 u14 14),Z810,Z810⟩,⟨(R Z1657 u88 88),(R Z5069 u14 14),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2470,(R Z6449 u88 88),Z2470,Z2470⟩,⟨Z3206,(R Z7597 u85 85),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3341,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1173,Z4396,Z1173,Z1173⟩,⟨(R u37 Z1971 37),Z5297,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2729 101),(R Z7099 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z499,Z3689,Z499,Z499⟩,⟨(R u91 Z1385 91),Z4534,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2200 108),Z5767,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u52 Z2877 52),Z7271,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R Z718 u70 70),Z4054,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1550 u86 86),Z4664,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2380,Z6233,Z2380,Z2380⟩,⟨(R u52 Z3070 52),Z7474,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u22 Z894 22),Z4200,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1760,(R Z5106 u14 14),Z1760,Z1760⟩,⟨(R u121 Z2525 121),(R Z6470 u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3247,(R Z7640 u88 88),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3449,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R u8 Z1211 8),Z4434,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2028,Z5405,Z2028,Z2028⟩,⟨Z2790,Z7134,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z550 91),Z3746,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),Z4570,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2261 108),Z5788,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2928 57),(R Z7335 u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z754,Z4096,Z754,Z754⟩,⟨(R u91 Z1585 91),Z4698,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2418,Z6313,Z2418,Z2418⟩,⟨(R u121 Z3143 121),(R Z7507 u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z935 u86 86),Z4238,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1817,(R Z5133 u14 14),Z1817,Z1817⟩,⟨(R Z2588 u116 116),Z6538,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3272,(R Z7661 u88 88),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3575,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4466,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2100 121),Z5616,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2829,Z7170,Z2829,Z2829⟩⟩,⟨⟨(R u68 Z602 68),Z3816,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1469,Z4600,Z1469,Z1469⟩,⟨(R u37 Z2278 37),Z5853,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2944 121),(R Z7413 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z776,(R Z4128 u14 14),Z776,Z776⟩,⟨Z1628,Z4732,Z1628,Z1628⟩,⟨Z2449,(R Z6354 u88 88),Z2449,Z2449⟩,⟨Z3187,(R (R Z7569 u85 85) u88 88),Z3187,Z3187⟩⟩,⟨⟨(R u68 Z1018 68),Z4276,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1879 37),(R Z5159 u14 14),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2644 u116 116),Z6620,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3294,Z7695,Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3299,Z7731,(R u1 Z16 1)⟩,⟨(R u22 Z1051 22),Z4286,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u101 Z1890 101),(R Z5165 u14 14),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2650 52),Z6682,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u8 Z361 8),Z3591,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1329,Z4478,Z1329,Z1329⟩,⟨Z2117,Z5656,Z2117,Z2117⟩,⟨Z2837,(R Z7189 u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3830,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R Z1495 u85 85),Z4610,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2307 101),Z5865,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2949 57),(R Z7421 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z785 8),(R Z4142 u14 14),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1635,Z5038,Z1635,Z1635⟩,⟨(R Z2458 u44 44),(R Z6413 u85 85),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3195,(R (R Z7576 u85 85) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3315,Z7807,(R u65 Z33 65)⟩,⟨(R u22 (R u6 Z1112 6) 22),Z4374,(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,⟨(R u101 Z1934 101),(R Z5188 u14 14),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u52 Z2666 52),Z7074,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z459,Z3641,Z459,Z459⟩,⟨(R u27 Z1365 27),Z4512,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2157 108),Z5736,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2863,(R Z7230 u88 88),Z2863,Z2863⟩⟩,⟨⟨Z670,Z3876,Z670,Z670⟩,⟨Z1529,Z4642,Z1529,Z1529⟩,⟨Z2358,Z6150,Z2358,Z2358⟩,⟨(R u121 Z2981 121),Z7448,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z822,(R Z4174 u14 14),Z822,Z822⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5078 u14 14),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2475,(R Z6454 u88 88),Z2475,Z2475⟩,⟨Z3211,(R Z7610 u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3420,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4410,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1986 101),Z5333,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2753,(R Z7108 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z508,Z3707,Z508,Z508⟩,⟨(R u91 Z1391 91),Z4544,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2250 108),Z5774,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2893,Z7296,Z2893,Z2893⟩⟩,⟨⟨Z724,Z4072,Z724,Z724⟩,⟨(R u27 Z1558 27),Z4674,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2392,(R Z6245 u88 88),Z2392,Z2392⟩,⟨(R Z3100 u116 116),(R Z7490 u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z913,Z4214,Z913,Z913⟩,⟨Z1773,(R Z5113 u14 14),Z1773,Z1773⟩,⟨(R u52 Z2553 52),(R Z6481 u88 88),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3260,(R Z7646 u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3536,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z4444,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2049,Z5535,Z2049,Z2049⟩,⟨(R Z2801 u86 86),Z7144,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z560,Z3754,Z560,Z560⟩,⟨(R u91 Z1423 91),Z4580,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2266 108),Z5834,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2933 121),Z7352,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z760,Z4106,Z760,Z760⟩,⟨(R u91 Z1596 91),Z4710,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2431,Z6325,Z2431,Z2431⟩,⟨Z3161,Z7516,Z3161,Z3161⟩⟩,⟨⟨(R u91 Z964 91),Z4248,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u52 Z1830 52),(R Z5144 u14 14),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2593 u116 116),Z6566,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3277,(R Z7673 u88 88),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3303,Z7745,(R u65 Z21 65)⟩,⟨(R u22 (R u6 Z1098 6) 22),Z4294,(R u22 (R u6 Z1098 6) 22),(R u22 (R u6 Z1098 6) 22)⟩,⟨(R u101 Z1894 101),(R Z5174 u14 14),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2654 52),(R Z7041 u88 88),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u8 (R u6 Z368 6) 8),Z3613,(R u8 (R u6 Z368 6) 8),(R u8 (R u6 Z368 6) 8)⟩,⟨Z1345,Z4486,Z1345,Z1345⟩,⟨Z2135,Z5689,Z2135,Z2135⟩,⟨Z2845,Z7196,Z2845,Z2845⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z3854,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1500,Z4618,Z1500,Z1500⟩,⟨(R u101 Z2316 101),Z5872,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2953 57),(R Z7425 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z795 8),(R Z4150 u14 14),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1645,(R Z5059 u14 14),Z1645,Z1645⟩,⟨Z2463,(R Z6420 u85 85),Z2463,Z2463⟩,⟨Z3199,(R Z7582 u85 85),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3323,Z7815,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1151,Z4382,Z1151,Z1151⟩,⟨(R Z1957 u70 70),(R Z5192 u14 14),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u52 Z2672 52),Z7080,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R (R Z484 u2 2) u14 14),Z3649,(R (R Z484 u2 2) u14 14),(R (R Z484 u2 2) u14 14)⟩,⟨(R u91 Z1378 91),Z4520,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,Z5748,Z2170,Z2170⟩,⟨Z2867,(R Z7236 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z703,Z3881,Z703,Z703⟩,⟨Z1536,Z4650,Z1536,Z1536⟩,⟨Z2369,Z6166,Z2369,Z2369⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7455,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z827 u72 72),(R Z4182 u14 14),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1712,(R Z5082 u14 14),Z1712,Z1712⟩,⟨(R u108 Z2479 108),(R Z6459 u88 88),(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3234,(R Z7631 u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3436,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1202 22),Z4418,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u101 Z1996 101),Z5378,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u22 Z2766 22),(R Z7113 u88 88),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z512,Z3718,Z512,Z512⟩,⟨(R u27 Z1395 27),Z4552,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2254 108),Z5779,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z7320 u85 85) u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z737,Z4080,Z737,Z737⟩,⟨(R u27 Z1565 27),Z4682,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2404,(R Z6298 u85 85),Z2404,Z2404⟩,⟨(R u57 Z3112 57),(R Z7498 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z925,Z4222,Z925,Z925⟩,⟨Z1799,(R Z5124 u14 14),Z1799,Z1799⟩,⟨Z2573,(R Z6486 u88 88),Z2573,Z2573⟩,⟨Z3265,(R Z7651 u88 88),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3563,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1254,Z4452,Z1254,Z1254⟩,⟨(R Z2060 u72 72),Z5582,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R Z2805 u86 86),Z7150,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3760,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1427 91),Z4587,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2270 108),Z5845,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2937 121),Z7375,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z768,Z4114,Z768,Z768⟩,⟨Z1606,Z4718,Z1606,Z1606⟩,⟨Z2435,Z6332,Z2435,Z2435⟩,⟨Z3179,Z7525,Z3179,Z3179⟩⟩,⟨⟨(R u91 Z977 91),Z4260,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1849 108),(R Z5150 u14 14),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2598 52),Z6572,(R u52 Z2598 52),(R u52 Z2598 52)⟩,⟨Z3281,(R Z7679 u88 88),Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3307,Z7770,(R u65 Z25 65)⟩,⟨(R u22 (R u6 Z1103 6) 22),Z4302,(R u22 (R u6 Z1103 6) 22),(R u22 (R u6 Z1103 6) 22)⟩,⟨(R u101 Z1898 101),(R Z5178 u14 14),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u52 Z2658 52),(R Z7056 u88 88),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3618,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1352,Z4496,Z1352,Z1352⟩,⟨(R Z2141 u44 44),Z5704,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2853,Z7205,Z2853,Z2853⟩⟩,⟨⟨(R Z644 u5 5),Z3861,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u22 Z1505 22),Z4626,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2325,Z6110,Z2325,Z2325⟩,⟨(R u121 Z2973 121),(R Z7431 u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z806,(R Z4158 u14 14),Z806,Z806⟩,⟨(R Z1654 u88 88),(R Z5066 u14 14),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u108 Z2467 108),(R Z6440 u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3203,(R Z7589 u85 85),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z88,Z3333,Z88,Z88⟩,⟨Z1164,Z4390,Z1164,Z1164⟩,⟨(R u37 Z1961 37),Z5273,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2712 37),Z7087,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z495,Z3666,Z495,Z495⟩,⟨(R u91 Z1382 91),Z4528,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2195 u44 44),Z5752,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2873,Z7263,Z2873,Z2873⟩⟩,⟨⟨Z710,Z3886,Z710,Z710⟩,⟨Z1545,Z4658,Z1545,Z1545⟩,⟨Z2377,(R Z6186 u88 88),Z2377,Z2377⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7465,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4190,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1735 u2 2) u38 38),(R Z5086 u14 14),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u57 Z2490 57),(R Z6463 u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3241,(R Z7635 u88 88),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3443,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u8 Z1207 8),Z4426,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2000 101),Z5402,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2780,Z7123,Z2780,Z2780⟩⟩,⟨⟨(R u91 Z541 91),Z3742,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1399 27),Z4564,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2258 108),Z5784,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2917 57),(R Z7332 u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z751,Z4090,Z751,Z751⟩,⟨(R u27 Z1572 27),Z4690,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2411,(R Z6304 u88 88),Z2411,Z2411⟩,⟨(R u121 Z3137 121),(R Z7503 u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z932 u86 86),Z4232,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1813,(R Z5129 u14 14),Z1813,Z1813⟩,⟨Z2585,Z6497,Z2585,Z2585⟩,⟨Z3269,(R Z7657 u88 88),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3570,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4460,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2067 57),Z5601,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2815,Z7161,Z2815,Z2815⟩⟩,⟨⟨(R u108 Z595 108),Z3799,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1446,Z4594,Z1446,Z1446⟩,⟨(R u108 Z2274 108),Z5850,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2941 121),Z7403,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z773,(R Z4122 u14 14),Z773,Z773⟩,⟨Z1625,Z4726,Z1625,Z1625⟩,⟨Z2443,Z6346,Z2443,Z2443⟩,⟨Z3183,Z7554,Z3183,Z3183⟩⟩,⟨⟨Z989,Z4270,Z989,Z989⟩,⟨(R u68 Z1857 68),(R Z5154 u14 14),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,Z6606,Z2639,Z2639⟩,⟨Z3291,(R Z7686 u88 88),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3311,Z7775,(R u65 Z29 65)⟩,⟨(R u22 (R u6 Z1107 6) 22),Z4310,(R u22 (R u6 Z1107 6) 22),(R u22 (R u6 Z1107 6) 22)⟩,⟨(R u101 Z1903 101),(R Z5183 u14 14),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u52 Z2662 52),(R Z7070 u88 88),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3633,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1356,Z4504,Z1356,Z1356⟩,⟨Z2150,Z5721,Z2150,Z2150⟩,⟨Z2859,(R Z7224 u85 85),Z2859,Z2859⟩⟩,⟨⟨Z665,Z3868,Z665,Z665⟩,⟨Z1513,Z4634,Z1513,Z1513⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z6122 u88 88),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z2977 121),Z7443,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z813,(R Z4166 u14 14),Z813,Z813⟩,⟨(R Z1658 u88 88),(R Z5070 u14 14),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2471,(R Z6450 u88 88),Z2471,Z2471⟩,⟨Z3207,(R Z7602 u85 85),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3412,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1193,Z4398,Z1193,Z1193⟩,⟨(R u37 Z1972 37),Z5302,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2732 101),(R Z7104 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z501,Z3690,Z501,Z501⟩,⟨(R u91 Z1387 91),Z4536,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2201 108),Z5769,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u52 Z2878 52),Z7278,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R Z719 u70 70),Z4056,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1551 u86 86),Z4666,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2381,Z6234,Z2381,Z2381⟩,⟨(R Z3075 u44 44),Z7476,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u22 Z896 22),Z4206,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1761,(R Z5108 u14 14),Z1761,Z1761⟩,⟨(R u121 Z2529 121),(R Z6472 u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3251,(R Z7641 u88 88),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3463,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R u22 Z1212 22),Z4436,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u8 Z2029 8),Z5408,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2791,Z7135,Z2791,Z2791⟩⟩,⟨⟨(R u91 Z554 91),Z3747,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),Z4572,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2262 108),Z5807,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2929 57),(R Z7337 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z755,Z4098,Z755,Z755⟩,⟨(R u91 Z1586 91),Z4700,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2424,Z6316,Z2424,Z2424⟩,⟨(R u121 Z3144 121),(R Z7509 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z936,Z4240,Z936,Z936⟩,⟨Z1818,(R Z5134 u14 14),Z1818,Z1818⟩,⟨(R Z2589 u116 116),Z6540,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3273,(R Z7662 u88 88),Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z352,Z3577,Z352,Z352⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4468,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2102 121),Z5634,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2830,Z7171,Z2830,Z2830⟩⟩,⟨⟨(R u108 Z604 108),Z3820,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1470,Z4602,Z1470,Z1470⟩,⟨(R u37 Z2285 37),Z5854,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2945 121),(R Z7414 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z777,(R Z4134 u14 14),Z777,Z777⟩,⟨Z1629,(R Z4917 u14 14),Z1629,Z1629⟩,⟨Z2450,(R (R Z6401 u85 85) u88 88),Z2450,Z2450⟩,⟨Z3188,(R (R Z7570 u85 85) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u68 Z1029 68),Z4278,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1880 37),(R Z5160 u14 14),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2645 u116 116),Z6626,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3295,Z7696,Z3295,Z3295⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3300,Z7733,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z1068 u5 5),Z4288,(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u101 Z1891 101),(R Z5171 u14 14),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2651 52),Z6686,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u8 Z362 8),Z3593,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1330,Z4480,Z1330,Z1330⟩,⟨Z2122,Z5659,Z2122,Z2122⟩,⟨Z2839,(R Z7190 u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u108 Z610 108),Z3833,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1496,Z4612,Z1496,Z1496⟩,⟨(R u101 Z2310 101),Z5869,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2950 57),(R Z7422 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u8 Z786 8),(R Z4144 u14 14),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1636,Z5047,Z1636,Z1636⟩,⟨(R Z2460 u44 44),(R Z6416 u85 85),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3196,(R (R Z7577 u85 85) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3316,Z7809,(R u65 Z34 65)⟩,⟨(R u22 (R u6 Z1114 6) 22),Z4376,(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,⟨(R u101 Z1936 101),(R Z5189 u14 14),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u52 Z2667 52),Z7076,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z475,Z3642,Z475,Z475⟩,⟨(R u27 Z1369 27),Z4514,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2158 108),Z5737,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u52 Z2864 52),(R Z7232 u88 88),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z698,Z3878,Z698,Z698⟩,⟨Z1530,Z4644,Z1530,Z1530⟩,⟨Z2365,Z6152,Z2365,Z2365⟩,⟨(R u121 Z2982 121),Z7450,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z824 u72 72),(R Z4176 u14 14),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5079 u14 14),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2476,(R Z6456 u88 88),Z2476,Z2476⟩,⟨Z3219,(R Z7611 u85 85),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4412,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1987 101),Z5366,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u22 Z2760 22),(R Z7109 u88 88),(R u22 Z2760 22),(R u22 Z2760 22)⟩⟩,⟨⟨Z509,Z3708,Z509,Z509⟩,⟨(R u91 Z1392 91),Z4546,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2251 108),Z5775,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2899,Z7299,Z2899,Z2899⟩⟩,⟨⟨Z726,Z4074,Z726,Z726⟩,⟨(R u27 Z1559 27),Z4676,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2398,(R Z6246 u88 88),Z2398,Z2398⟩,⟨Z3105,(R Z7491 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z918,Z4216,Z918,Z918⟩,⟨Z1786,(R Z5115 u14 14),Z1786,Z1786⟩,⟨(R u52 Z2554 52),(R Z6482 u88 88),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3262,(R Z7647 u88 88),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3538,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u8 Z1218 8),Z4446,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2054,Z5538,Z2054,Z2054⟩,⟨(R Z2802 u86 86),Z7146,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z565,Z3756,Z565,Z565⟩,⟨(R u91 Z1424 91),Z4582,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2267 108),Z5838,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2934 121),Z7362,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z761,Z4108,Z761,Z761⟩,⟨(R u91 Z1597 91),Z4712,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2432,Z6326,Z2432,Z2432⟩,⟨Z3172,Z7517,Z3172,Z3172⟩⟩,⟨⟨(R u91 Z967 91),Z4250,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1845,(R Z5145 u14 14),Z1845,Z1845⟩,⟨Z2594,Z6568,Z2594,Z2594⟩,⟨Z3278,(R Z7675 u88 88),Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3304,Z7746,(R u65 Z22 65)⟩,⟨(R u22 Z1099 22),Z4296,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u101 Z1895 101),(R Z5175 u14 14),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2655 52),Z7045,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u8 (R u6 Z369 6) 8),Z3614,(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨Z1347,Z4488,Z1347,Z1347⟩,⟨Z2137,Z5691,Z2137,Z2137⟩,⟨Z2847,Z7197,Z2847,Z2847⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z3858,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨Z1501,Z4620,Z1501,Z1501⟩,⟨(R u101 Z2317 101),Z5890,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2954 57),(R Z7426 u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z796,(R Z4152 u14 14),Z796,Z796⟩,⟨Z1648,(R Z5061 u14 14),Z1648,Z1648⟩,⟨Z2464,(R Z6425 u85 85),Z2464,Z2464⟩,⟨Z3200,(R Z7585 u85 85),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3326,Z7816,(R u65 Z69 65)⟩,⟨Z1152,Z4384,Z1152,Z1152⟩,⟨Z1958,Z5230,Z1958,Z1958⟩,⟨Z2700,Z7081,Z2700,Z2700⟩⟩,⟨⟨(R (R Z485 u2 2) u14 14),Z3661,(R (R Z485 u2 2) u14 14),(R (R Z485 u2 2) u14 14)⟩,⟨(R u91 Z1379 91),Z4522,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2188,Z5749,Z2188,Z2188⟩,⟨Z2868,(R Z7237 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z704,Z3882,Z704,Z704⟩,⟨Z1538,Z4652,Z1538,Z1538⟩,⟨Z2371,Z6177,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7460,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4184 u14 14),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1726,(R Z5083 u14 14),Z1726,Z1726⟩,⟨(R u108 Z2480 108),(R Z6460 u88 88),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3237,(R Z7632 u85 85),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3437,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u22 Z1203 22),Z4420,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u101 Z1997 101),Z5379,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u22 Z2768 22),(R Z7115 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u27 Z518 27),Z3719,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),Z4556,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2255 108),Z5780,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7324 u85 85),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z738,Z4084,Z738,Z738⟩,⟨(R u27 Z1566 27),Z4684,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2406,(R Z6300 u85 85),Z2406,Z2406⟩,⟨(R u57 Z3118 57),(R Z7500 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z929,Z4226,Z929,Z929⟩,⟨Z1801,(R Z5125 u14 14),Z1801,Z1801⟩,⟨Z2574,(R Z6488 u88 88),Z2574,Z2574⟩,⟨Z3266,(R Z7652 u88 88),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3564,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4454,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2061 u72 72),Z5587,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2806,Z7151,Z2806,Z2806⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3762,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1428 91),Z4588,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2271 108),Z5847,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2938 121),Z7376,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z770,Z4116,Z770,Z770⟩,⟨Z1620,Z4720,Z1620,Z1620⟩,⟨Z2437,Z6338,Z2437,Z2437⟩,⟨Z3180,Z7531,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z980 91),Z4262,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u68 Z1851 68),(R Z5151 u14 14),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2600 52),Z6582,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3282,(R Z7680 u88 88),Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3308,Z7771,(R u65 Z26 65)⟩,⟨(R u22 Z1104 22),Z4304,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u101 Z1899 101),(R Z5180 u14 14),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u52 Z2659 52),Z7060,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3619,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z4498,Z1353,Z1353⟩,⟨(R u108 Z2144 108),Z5712,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2855,Z7209,Z2855,Z2855⟩⟩,⟨⟨Z647,Z3863,Z647,Z647⟩,⟨Z1507,Z4628,Z1507,Z1507⟩,⟨Z2329,(R Z6117 u85 85),Z2329,Z2329⟩,⟨(R u121 Z2974 121),(R Z7432 u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z807,(R Z4160 u14 14),Z807,Z807⟩,⟨Z1655,(R Z5067 u14 14),Z1655,Z1655⟩,⟨(R u108 Z2468 108),(R Z6446 u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3204,(R Z7594 u85 85),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3337,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1169,Z4392,Z1169,Z1169⟩,⟨(R u37 Z1969 37),Z5276,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2714 37),(R (R Z7095 u85 85) u88 88),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z497,Z3668,Z497,Z497⟩,⟨(R u91 Z1383 91),Z4530,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2197 108),Z5759,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2874,Z7266,Z2874,Z2874⟩⟩,⟨⟨Z713,(R Z4050 u14 14),Z713,Z713⟩,⟨(R Z1547 u86 86),Z4660,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2378,(R Z6188 u88 88),Z2378,Z2378⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7466,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4192,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z5087 u14 14),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u57 Z2493 57),(R Z6464 u88 88),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3245,(R Z7637 u88 88),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3445,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u8 Z1209 8),Z4428,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2009,Z5403,Z2009,Z2009⟩,⟨Z2781,Z7127,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z544 91),Z3743,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),Z4566,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2259 108),Z5785,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2918 57),(R Z7333 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z752,Z4092,Z752,Z752⟩,⟨(R u91 Z1580 91),Z4692,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2412,Z6310,Z2412,Z2412⟩,⟨(R u121 Z3138 121),(R Z7504 u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z933,Z4234,Z933,Z933⟩,⟨Z1814,(R Z5131 u14 14),Z1814,Z1814⟩,⟨Z2586,Z6516,Z2586,Z2586⟩,⟨Z3270,(R Z7658 u88 88),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3572,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4462,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2093 121),Z5604,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,Z7162,Z2824,Z2824⟩⟩,⟨⟨(R u68 Z596 68),Z3813,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1447,Z4596,Z1447,Z1447⟩,⟨(R u108 Z2275 108),Z5851,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2942 121),Z7408,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z774,(R Z4124 u14 14),Z774,Z774⟩,⟨Z1626,Z4728,Z1626,Z1626⟩,⟨Z2444,(R Z6350 u85 85),Z2444,Z2444⟩,⟨Z3184,(R (R Z7567 u85 85) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u52 Z1002 52),Z4272,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z5155 u14 14),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R Z2641 u116 116),Z6612,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3292,(R Z7687 u88 88),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3312,Z7789,(R u65 Z30 65)⟩,⟨(R u22 (R u6 Z1109 6) 22),Z4312,(R u22 (R u6 Z1109 6) 22),(R u22 (R u6 Z1109 6) 22)⟩,⟨(R u101 Z1904 101),(R Z5184 u14 14),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u52 Z2663 52),Z7071,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3635,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z4506,Z1357,Z1357⟩,⟨(R u108 Z2154 108),Z5728,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u52 Z2860 52),(R Z7227 u88 88),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z666,Z3873,Z666,Z666⟩,⟨(R u22 Z1515 22),Z4636,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z6124 u88 88),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z2978 121),Z7444,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z815,(R Z4168 u14 14),Z815,Z815⟩,⟨Z1659,(R Z5072 u14 14),Z1659,Z1659⟩,⟨(R u108 Z2472 108),(R Z6451 u88 88),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3208,(R Z7606 u85 85),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3415,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1194,Z4400,Z1194,Z1194⟩,⟨(R u37 Z1973 37),Z5303,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2734 101),(R Z7105 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z504,Z3691,Z504,Z504⟩,⟨(R u91 Z1388 91),Z4538,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2203 108),Z5770,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2879,Z7293,Z2879,Z2879⟩⟩,⟨⟨(R Z721 u70 70),Z4058,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1552 u86 86),Z4668,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2382,Z6236,Z2382,Z2382⟩,⟨(R u108 Z3090 108),Z7478,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z898,Z4208,Z898,Z898⟩,⟨Z1762,(R Z5109 u14 14),Z1762,Z1762⟩,⟨Z2537,(R Z6473 u88 88),Z2537,Z2537⟩,⟨Z3257,(R Z7642 u88 88),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3483,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z4438,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u8 Z2030 8),Z5409,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2793,Z7136,Z2793,Z2793⟩⟩,⟨⟨(R u91 Z555 91),Z3749,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),Z4574,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2263 108),Z5813,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2930 121),(R Z7338 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z757,Z4100,Z757,Z757⟩,⟨(R u91 Z1590 91),Z4704,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2427,Z6317,Z2427,Z2427⟩,⟨(R u121 Z3149 121),(R Z7510 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u27 Z941 27),Z4242,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1819,(R Z5135 u14 14),Z1819,Z1819⟩,⟨(R Z2590 u116 116),Z6550,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3274,(R Z7664 u88 88),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z355 6) 8),Z3578,(R u8 (R u6 Z355 6) 8),(R u8 (R u6 Z355 6) 8)⟩,⟨Z1307,Z4470,Z1307,Z1307⟩,⟨(R u121 Z2106 121),Z5636,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2831,Z7173,Z2831,Z2831⟩⟩,⟨⟨(R u68 Z605 68),Z3822,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1473,Z4604,Z1473,Z1473⟩,⟨(R u37 Z2290 37),Z5857,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2946,(R Z7415 u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z782 8),(R Z4136 u14 14),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1630,(R Z4918 u14 14),Z1630,Z1630⟩,⟨Z2451,(R (R Z6402 u85 85) u88 88),Z2451,Z2451⟩,⟨Z3192,(R (R Z7572 u85 85) u88 88),Z3192,Z3192⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z4280,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u37 Z1885 37),(R Z5161 u14 14),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2646,Z6628,Z2646,Z2646⟩,⟨Z3296,Z7711,Z3296,Z3296⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3301,Z7742,(R u65 Z19 65)⟩,⟨(R u22 Z1096 22),Z4290,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u101 Z1892 101),(R Z5172 u14 14),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u52 Z2652 52),Z7038,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u8 Z363 8),Z3594,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1331,Z4482,Z1331,Z1331⟩,⟨Z2126,Z5661,Z2126,Z2126⟩,⟨Z2840,Z7192,Z2840,Z2840⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3835,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R Z1498 u85 85),Z4614,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2311 101),Z5870,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2951 57),(R Z7423 u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z787,(R Z4146 u14 14),Z787,Z787⟩,⟨Z1642,Z5053,Z1642,Z1642⟩,⟨(R Z2461 u44 44),(R Z6417 u85 85),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3197,(R Z7579 u85 85),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3317,Z7810,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 (R u6 Z1115 6) 22),Z4378,(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,⟨(R u101 Z1937 101),(R Z5190 u14 14),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u52 Z2668 52),Z7077,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R (R Z480 u2 2) u14 14),Z3644,(R (R Z480 u2 2) u14 14),(R (R Z480 u2 2) u14 14)⟩,⟨(R u27 Z1372 27),Z4516,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2159 108),Z5743,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u52 Z2865 52),(R Z7233 u88 88),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z700,Z3879,Z700,Z700⟩,⟨Z1532,Z4646,Z1532,Z1532⟩,⟨Z2367,Z6161,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7451,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z825 u72 72),(R Z4178 u14 14),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5080 u14 14),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2477,(R Z6457 u88 88),Z2477,Z2477⟩,⟨Z3232,(R Z7618 u85 85),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),Z4414,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1988 101),Z5376,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u22 Z2762 22),(R Z7110 u88 88),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z510,Z3713,Z510,Z510⟩,⟨(R u91 Z1393 91),Z4548,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2252 108),Z5776,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z2906 u116 116),Z7302,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z728,Z4076,Z728,Z728⟩,⟨(R u27 Z1560 27),Z4678,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2401,Z6276,Z2401,Z2401⟩,⟨(R u57 Z3106 57),(R Z7493 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z923,Z4218,Z923,Z923⟩,⟨Z1787,(R Z5116 u14 14),Z1787,Z1787⟩,⟨(R u52 Z2557 52),(R Z6484 u88 88),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3263,(R Z7649 u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3539,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u8 Z1220 8),Z4448,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2058,Z5550,Z2058,Z2058⟩,⟨(R Z2803 u86 86),Z7147,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3757,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1425 91),Z4584,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2268 108),Z5839,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2935 121),Z7371,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z764,Z4110,Z764,Z764⟩,⟨(R u91 Z1598 91),Z4714,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2433,Z6328,Z2433,Z2433⟩,⟨Z3174,Z7519,Z3174,Z3174⟩⟩,⟨⟨(R u91 Z970 91),Z4252,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1846 108),(R Z5148 u14 14),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2595 52),Z6569,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3279,(R Z7676 u88 88),Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3305,Z7747,(R u65 Z23 65)⟩,⟨(R u22 (R u6 Z1101 6) 22),Z4298,(R u22 (R u6 Z1101 6) 22),(R u22 (R u6 Z1101 6) 22)⟩,⟨(R u101 Z1896 101),(R Z5176 u14 14),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2656 52),Z7050,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u8 Z373 8),Z3615,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1350,Z4490,Z1350,Z1350⟩,⟨(R Z2138 u44 44),Z5698,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2850,Z7199,Z2850,Z2850⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z3859,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u22 Z1502 22),Z4622,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u101 Z2320 101),(R Z5902 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2955 57),(R Z7428 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4154 u14 14),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1651,(R Z5063 u14 14),Z1651,Z1651⟩,⟨Z2465,(R Z6432 u85 85),Z2465,Z2465⟩,⟨Z3201,(R Z7587 u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3327,Z7817,(R u65 Z70 65)⟩,⟨Z1158,Z4386,Z1158,Z1158⟩,⟨(R u37 Z1959 37),Z5231,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2703 37),(R Z7083 u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z488,Z3663,Z488,Z488⟩,⟨(R u91 Z1380 91),Z4524,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2193 u44 44),Z5750,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u52 Z2870 52),Z7247,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z707,Z3883,Z707,Z707⟩,⟨Z1539,Z4654,Z1539,Z1539⟩,⟨Z2374,(R Z6181 u85 85),Z2374,Z2374⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7462,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z829 u72 72),(R Z4186 u14 14),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1733 u38 38),(R Z5084 u14 14),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2481,(R Z6461 u88 88),Z2481,Z2481⟩,⟨Z3239,(R Z7633 u88 88),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3439,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z4422,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R u101 Z1998 101),Z5381,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u22 Z2771 22),(R Z7116 u88 88),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u27 Z522 27),Z3722,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),Z4560,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2256 108),Z5782,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7329 u85 85),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z739,Z4086,Z739,Z739⟩,⟨(R u27 Z1570 27),Z4686,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2407,(R Z6301 u88 88),Z2407,Z2407⟩,⟨(R u121 Z3132 121),(R Z7501 u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z930 u86 86),Z4228,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1811,(R Z5127 u14 14),Z1811,Z1811⟩,⟨Z2577,(R Z6490 u88 88),Z2577,Z2577⟩,⟨Z3267,(R Z7654 u88 88),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3566,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4456,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2062 u72 72),Z5591,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2811,Z7158,Z2811,Z2811⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3763,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1429 91),Z4590,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2272 108),Z5848,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2939 121),(R Z7398 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z771,Z4118,Z771,Z771⟩,⟨Z1621,Z4722,Z1621,Z1621⟩,⟨Z2438,Z6340,Z2438,Z2438⟩,⟨Z3181,Z7543,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z982 91),Z4264,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5152 u14 14),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2604 52),Z6584,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3283,(R Z7681 u88 88),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3309,Z7773,(R u65 Z27 65)⟩,⟨(R u22 (R u6 Z1105 6) 22),Z4306,(R u22 (R u6 Z1105 6) 22),(R u22 (R u6 Z1105 6) 22)⟩,⟨(R u101 Z1901 101),(R Z5181 u14 14),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2660 52),Z7068,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3620,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1354,Z4500,Z1354,Z1354⟩,⟨(R u108 Z2145 108),Z5713,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2856,Z7210,Z2856,Z2856⟩⟩,⟨⟨Z648,Z3864,Z648,Z648⟩,⟨(R u22 Z1509 22),Z4630,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2341,(R Z6118 u85 85),Z2341,Z2341⟩,⟨(R u121 Z2975 121),(R Z7433 u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z809,(R Z4162 u14 14),Z809,Z809⟩,⟨(R Z1656 u88 88),(R Z5068 u14 14),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2469,(R Z6448 u85 85),Z2469,Z2469⟩,⟨Z3205,(R Z7595 u85 85),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3339,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1170,Z4394,Z1170,Z1170⟩,⟨(R u37 Z1970 37),Z5294,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2716 37),(R Z7097 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z498,Z3670,Z498,Z498⟩,⟨(R u91 Z1384 91),Z4532,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),Z5760,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u52 Z2876 52),Z7270,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z716,(R Z4052 u14 14),Z716,Z716⟩,⟨(R Z1548 u86 86),Z4662,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2379,Z6214,Z2379,Z2379⟩,⟨Z3052,Z7467,Z3052,Z3052⟩⟩,⟨⟨Z883,Z4198,Z883,Z883⟩,⟨Z1750,(R Z5105 u14 14),Z1750,Z1750⟩,⟨(R u121 Z2516 121),(R Z6469 u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3246,(R Z7638 u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3446,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1210,Z4432,Z1210,Z1210⟩,⟨Z2011,Z5404,Z2011,Z2011⟩,⟨Z2784,Z7129,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z546 91),Z3745,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),Z4568,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2260 108),Z5787,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2924 57),(R Z7334 u88 88),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z753,Z4094,Z753,Z753⟩,⟨(R u91 Z1584 91),Z4696,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2414,Z6312,Z2414,Z2414⟩,⟨(R u121 Z3142 121),(R Z7506 u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z934 u86 86),Z4236,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1815,(R Z5132 u14 14),Z1815,Z1815⟩,⟨Z2587,Z6536,Z2587,Z2587⟩,⟨Z3271,(R Z7659 u88 88),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3574,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4464,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2096 121),Z5606,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2827,Z7164,Z2827,Z2827⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3814,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1455,Z4598,Z1455,Z1455⟩,⟨Z2276,Z5852,Z2276,Z2276⟩,⟨(R u121 Z2943 121),(R (R Z7411 u85 85) u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z775,(R Z4126 u14 14),Z775,Z775⟩,⟨Z1627,Z4730,Z1627,Z1627⟩,⟨Z2445,(R Z6353 u88 88),Z2445,Z2445⟩,⟨Z3186,(R (R Z7568 u85 85) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R Z1010 u4 4),Z4274,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5156 u14 14),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R Z2642 u116 116),Z6618,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3293,Z7688,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3313,Z7803,(R u65 Z31 65)⟩,⟨(R u22 Z1110 22),Z4370,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u101 Z1932 101),(R Z5185 u14 14),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u52 Z2664 52),Z7072,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3637,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1358,Z4508,Z1358,Z1358⟩,⟨(R u108 Z2155 108),Z5734,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2861,(R Z7228 u88 88),Z2861,Z2861⟩⟩,⟨⟨Z668,Z3874,Z668,Z668⟩,⟨(R u22 Z1518 22),Z4638,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R Z2354 u14 14) u38 38),Z6138,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z2979 121),Z7445,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z816,(R Z4170 u14 14),Z816,Z816⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5074 u14 14),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2473 108),(R Z6452 u88 88),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3209,(R Z7607 u85 85),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3417,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4404,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1974 37),Z5308,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2738 101),(R Z7106 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z506,Z3692,Z506,Z506⟩,⟨(R u91 Z1389 91),Z4540,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2205 108),Z5772,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2887,(R Z7294 u85 85),Z2887,Z2887⟩⟩,⟨⟨(R Z722 u70 70),Z4068,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1553,Z4670,Z1553,Z1553⟩,⟨Z2388,Z6237,Z2388,Z2388⟩,⟨(R u108 Z3094 108),Z7482,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u22 Z901 22),Z4210,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1763,(R Z5111 u14 14),Z1763,Z1763⟩,⟨Z2541,(R Z6474 u88 88),Z2541,Z2541⟩,⟨Z3258,(R Z7643 u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3512,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z4440,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2031 8),Z5412,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2796,Z7137,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z557 91),Z3750,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z4576,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2264 108),Z5828,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2931 121),(R Z7340 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z758,Z4102,Z758,Z758⟩,⟨(R u91 Z1591 91),Z4706,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2429,Z6318,Z2429,Z2429⟩,⟨Z3155,(R Z7511 u88 88),Z3155,Z3155⟩⟩,⟨⟨(R u27 Z945 27),Z4244,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u52 Z1821 52),(R Z5136 u14 14),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2591 u116 116),Z6560,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3275,(R Z7665 u88 88),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z356 6) 8),Z3579,(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨Z1319,Z4472,Z1319,Z1319⟩,⟨(R u121 Z2109 121),Z5647,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2833,(R Z7175 u85 85),Z2833,Z2833⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3823,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1476,Z4606,Z1476,Z1476⟩,⟨(R u37 Z2291 37),Z5863,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2947 57),(R Z7418 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z783,(R Z4138 u14 14),Z783,Z783⟩,⟨Z1631,Z4975,Z1631,Z1631⟩,⟨Z2455,(R (R Z6404 u85 85) u88 88),Z2455,Z2455⟩,⟨Z3193,(R (R Z7573 u85 85) u88 88),Z3193,Z3193⟩⟩,⟨⟨(R u22 Z1044 22),Z4282,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5162 u14 14),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u52 Z2648 52),Z6654,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3297,Z7722,Z3297,Z3297⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35387 ok35387)
