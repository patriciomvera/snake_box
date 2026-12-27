import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s37396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171700960) (lf 57349) (lf 57349)) (node (lf 8265006124671624741008) (lf 837768497206870068) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399665325) (lf 98417028448288) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029808365607) (lf 999880487445282836) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 25290780827654) (lf 3506553) (lf 25290780827654) (lf 25290780827654)) (node (lf 57727112224777) (lf 7822284270745919422504) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115288670369) (lf 135802974240838) (lf 106115288670369) (lf 106115288670369)) (node (lf 1957999) (lf 7305649331493499338784) (lf 1957999) (lf 1957999))) (node (node (lf 3172975101862547177478) (lf 126454307356774) (lf 3172975101862547177478) (lf 3172975101862547177478)) (node (lf 1071961176731410598) (lf 1144052855360962684) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 693629114774667272) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 8781650068370359042084) (lf 2056371) (lf 2056371))) (node (node (lf 52229017165847) (lf 774706007527112728) (lf 52229017165847) (lf 52229017165847)) (node (lf 466983) (lf 806234502379896840) (lf 466983) (lf 466983)) (node (lf 69825364418591) (lf 8191020979543525720078) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719037) (lf 8781541995173441486908) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1335443) (lf 3359023) (lf 1335443) (lf 1335443)) (node (lf 450388552724029474) (lf 1144037461124431968) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 9298023808193998979228) (lf 90165322604580) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870068535266164902) (lf 9445624759837960749076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 792721505079378056) (lf 98965710725172) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 128105521160357) (lf 9150593959243499175976) (lf 128105521160357) (lf 128105521160357)) (node (lf 15302557828) (lf 122053777408080) (lf 15302557828) (lf 15302557828)) (node (lf 131957436235950) (lf 8781442900588476366880) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1677910025) (lf 117659288076374) (lf 1677910025) (lf 1677910025)) (node (lf 97318524526737) (lf 8855301948771138011194) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108007568553951430) (lf 738665111048454152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 108857020432426) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282395) (lf 1135001674298916888) (lf 105014166282395) (lf 105014166282395)) (node (lf 9076653869361316282518) (lf 74774038863880) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 794719) (lf 8560027918612425900046) (lf 794719) (lf 794719)) (node (lf 141304358887647) (lf 999907975236288582) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 1006706695) (lf 1006706695)) (node (lf 125906229436549) (lf 1135001674701570078) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325087) (lf 127555362160682) (lf 12819325087) (lf 12819325087)) (node (lf 7584161833) (lf 8781370839695903424538) (lf 7584161833) (lf 7584161833))) (node (node (lf 14161240211) (lf 954855485616971816) (lf 14161240211) (lf 14161240211)) (node (lf 103915728511141) (lf 1080962878159061044) (lf 103915728511141) (lf 103915728511141)) (node (lf 860241) (lf 127555362193512) (lf 860241) (lf 860241)) (node (lf 62129722695729) (lf 1071944679627030560) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 828750302635278484) (lf 864790094165835828) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8855234388183685070992) (lf 9372081002112122585152) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120967253) (lf 8781442887394336833544) (lf 8120967253) (lf 8120967253)) (node (lf 2023639) (lf 140746079174698) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140627843104918) (lf 9298167903037351002136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526441) (lf 1112497969141694478) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 8560136005003482988558) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023808609) (lf 122053039210576) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 7305658333200028598407) (lf 3408231) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766215) (lf 1144008874627416104) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228421268288241696) (lf 135801498075184) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621465768) (lf 891797393983979546) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 99516339658901) (lf 1026904287588679704) (lf 99516339658901) (lf 99516339658901)) (node (lf 61027123585067) (lf 1080981569856733270) (lf 61027123585067) (lf 61027123585067)) (node (lf 7449731143) (lf 8559928836122088685576) (lf 7449731143) (lf 7449731143)) (node (lf 132507124957360) (lf 792723701618835492) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 102265051635858) (lf 1026943870007279712) (lf 102265051635858) (lf 102265051635858)) (node (lf 93089501971846011145191444) (lf 9372081019704308629600) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8389353557) (lf 1044909887320621064) (lf 8389353557) (lf 8389353557)) (node (lf 8523833403) (lf 96764271657008) (lf 8523833403) (lf 8523833403))) (node (node (lf 123705863954585) (lf 1116985077034582056) (lf 123705863954585) (lf 123705863954585)) (node (lf 138001528610971) (lf 135799618797588) (lf 138001528610971) (lf 138001528610971)) (node (lf 59930430971941) (lf 8781650056275731136526) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002337)))) (node (node (node (node (lf 155655) (lf 9482770504547611443392) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 864793393506025530) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021021) (lf 98417028759584) (lf 139100906021021) (lf 139100906021021)) (node (lf 131407277777123) (lf 792714903646765076) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 351306061715726342) (lf 3441021) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 89464347826477860678582280) (lf 9298023796645367906344) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7121298999747529801888) (lf 1044943977214443590) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826438291535) (lf 8781388857392947822624) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14429659287) (lf 139648446890110) (lf 14429659287) (lf 14429659287)) (node (lf 1071961176664227982) (lf 9298167915131978907694) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 696341) (lf 6051252706886319079432) (lf 696341) (lf 696341)) (node (lf 9224480056518695862450) (lf 1071946878650515492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 17044242358287) (lf 6862945483724127797272) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515687) (lf 846775145363636232) (lf 1515687) (lf 1515687)) (node (lf 4649011904371877396510) (lf 6493947546356924235790) (lf 4649011904371877396510) (lf 4649011904371877396510)) (node (lf 139105000128700) (lf 103361341423676) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552483) (lf 1117024659453182064) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523358271) (lf 1044933530847346724) (lf 8523358271) (lf 8523358271)) (node (lf 57731273498665) (lf 1071938082557263892) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 792721505079378056) (lf 131951059927107) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 128104984289417) (lf 9150611973642008690728) (lf 128104984289417) (lf 128104984289417)) (node (lf 3763523143490421145606) (lf 7248412723) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 1974385) (lf 8560136014899087638560) (lf 1974385) (lf 1974385))) (node (node (lf 2214797321) (lf 136350985748600) (lf 2214797321) (lf 2214797321)) (node (lf 132503030849705) (lf 9298276008120105762874) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 792708304429465608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 1071965570347876394) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282383) (lf 8264952076524132401176) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825639449) (lf 1071955126732570632) (lf 3825639449) (lf 3825639449)) (node (lf 6510338129) (lf 1044913185855193102) (lf 6510338129) (lf 6510338129)) (node (lf 140204578824383) (lf 1153030364848586822) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 8855446048566051340318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 130853897093162) (lf 17114325151) (lf 17114325151)) (node (lf 128108608659625) (lf 846761396367867930) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 234200376172232708) (lf 1008911876090257472) (lf 234200376172232708) (lf 234200376172232708)) (node (lf 12617908397) (lf 1080966176693944378) (lf 12617908397) (lf 12617908397)) (node (lf 1477237857751449608) (lf 1153049059969204328) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 70926084153425) (lf 8781650066171335786528) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1269787) (lf 1080966174814896186) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 9150593983432754987092) (lf 1466419) (lf 1466419)) (node (lf 8120868889) (lf 8191201120230085984264) (lf 8120868889) (lf 8120868889)) (node (lf 141303956283625) (lf 8560136023695180660784) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1318945) (lf 9372026936926361485336) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 135799216144398) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668512) (lf 8191246159524894654478) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023611969) (lf 1071984262045827152) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 92918464454791) (lf 3482023) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745419399) (lf 9297942731852075089960) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421873) (lf 1112497972228702268) (lf 106115691421873) (lf 106115691421873)) (node (lf 8255283307) (lf 8781541976481743814682) (lf 8255283307) (lf 8255283307))) (node (node (lf 117110136316053) (lf 1143997877900525592) (lf 117110136316053) (lf 117110136316053)) (node (lf 91277957943850287122169894) (lf 1035951071141085280) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449731087) (lf 5903624711100845686792) (lf 7449731087) (lf 7449731087)) (node (lf 111830139851395718072385586) (lf 891802891542118436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186389) (lf 1135030261064368224) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916265447589) (lf 9150666050922397696102) (lf 103916265447589) (lf 103916265447589)) (node (lf 8322285658) (lf 8560289124092278980616) (lf 8322285658) (lf 8322285658)) (node (lf 17114816699) (lf 999895881548021808) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677893785) (lf 98967590502452) (lf 106113677893785) (lf 106113677893785)) (node (lf 1126004372998078618) (lf 1071955127537877012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604255219359170596) (lf 1071934784022609934) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141304358969537)))) (node (node (node (node (lf 548883) (lf 3391763) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1116998271174115392) (lf 11208532131) (lf 11208532131)) (node (lf 103915996946589) (lf 98417028988960) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108608413863) (lf 8781442893991406600212) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 86871083442310) (lf 3408255) (lf 86871083442310) (lf 86871083442310)) (node (lf 128104447402149) (lf 8486457129393218813992) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602264933327044768) (lf 108859637989446) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 4132570630350539702318) (lf 87968178323488) (lf 4132570630350539702318) (lf 4132570630350539702318))) (node (node (lf 14429708439) (lf 1144001176435408926) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446959) (lf 8265006135112823734324) (lf 62126769446959) (lf 62126769446959)) (node (lf 134154714497172) (lf 7305631303900850290696) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121131061) (lf 999895880608120874) (lf 8121131061) (lf 8121131061))) (node (node (lf 52231030431759) (lf 837764098891923480) (lf 52231030431759) (lf 52231030431759)) (node (lf 1466535) (lf 1112497968739041288) (lf 1466535) (lf 1466535)) (node (lf 123710025162911) (lf 6493974567954688507918) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634747998) (lf 999902478617788476) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483200005) (lf 3473717) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 1144050655263965304) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228243487) (lf 98418102239274) (lf 4228243487) (lf 4228243487)) (node (lf 8121032807) (lf 8781695095570539806740) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812111379) (lf 92369446264872) (lf 1812111379) (lf 1812111379)) (node (lf 8560081976655523119240) (lf 9298275998224501112872) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15436669062) (lf 130853897093200) (lf 15436669062) (lf 15436669062)) (node (lf 62129856946225) (lf 8191246169420499304480) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84122774184073) (lf 837765197866680366) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318390276241) (lf 9150593972437638709312) (lf 97318390276241) (lf 97318390276241)) (node (lf 5839167513) (lf 74774038790152) (lf 5839167513) (lf 5839167513)) (node (lf 2023543) (lf 7248412714) (lf 2023543) (lf 2023543))) (node (node (lf 122606218076311) (lf 8265096191712208519192) (lf 122606218076311) (lf 122606218076311)) (node (lf 8120705081) (lf 806225706689396750) (lf 8120705081) (lf 8120705081)) (node (lf 1056865) (lf 7305703364793423233038) (lf 1056865) (lf 1056865)) (node (lf 9445881521099733975230) (lf 9445732873716808532038) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3490121) (lf 10134560903) (lf 10134560903)) (node (lf 2751782947) (lf 837764099965665320) (lf 2751782947) (lf 2751782947)) (node (lf 35738222010401) (lf 1112497971423395888) (lf 35738222010401) (lf 35738222010401)) (node (lf 136905372803301) (lf 7305703371390492999706) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 378330957612228612) (lf 1117024657037197379) (lf 378330957612228612) (lf 378330957612228612)) (node (lf 26941189349415) (lf 1080969475228827712) (lf 26941189349415) (lf 26941189349415)) (node (lf 745539) (lf 5460875831733246869512) (lf 745539) (lf 745539)) (node (lf 111225898279995991999184944) (lf 9445777888822361391136) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 49480036737042) (lf 1008911879311720512) (lf 49480036737042) (lf 49480036737042)) (node (lf 417811) (lf 9150621006130030886998) (lf 417811) (lf 417811)) (node (lf 991257) (lf 9445579717244617195528) (lf 991257) (lf 991257)) (node (lf 9445854497302812360888) (lf 891809488611885104) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 35186586927128) (lf 783718704608559144) (lf 35186586927128) (lf 35186586927128)) (node (lf 33539064422427) (lf 1071955127135223822) (lf 33539064422427) (lf 33539064422427)) (node (lf 15504023779) (lf 9445624756539425865742) (lf 15504023779) (lf 15504023779)) (node (lf 70926889525345) (lf 1153052355081388112) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 6198790635083801870468) (lf 3424627) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 8855247895680004816936) (lf 1384489) (lf 1384489)) (node (lf 141300197744817) (lf 135802303152188) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255266859) (lf 84669643751450) (lf 8255266859) (lf 8255266859))) (node (node (lf 7822230220957885309074) (lf 95667981778990) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318524477583) (lf 1144037462198173792) (lf 97318524477583) (lf 97318524477583)) (node (lf 7584096337) (lf 7305577260705321746440) (lf 7584096337) (lf 7584096337)) (node (lf 2007251) (lf 8781541981979301953572) (lf 2007251) (lf 2007251))) (node (node (lf 103364630364308) (lf 1144046256412147824) (lf 103364630364308) (lf 103364630364308)) (node (lf 103915996881045) (lf 9372081032898448162936) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701911) (lf 8781695088973470040072) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615725) (lf 9445777897618454413360) (lf 8389615725) (lf 8389615725))) (node (node (lf 106113677861009) (lf 117659288174678) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723570860085) (lf 891797396601225242) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789605) (lf 720657309608706068) (lf 15369789605) (lf 15369789605)) (lf 141304224751841)))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1080981568782991446) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697964) (lf 806241101328810020) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143297191) (lf 846758101054357524) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 88520417992841) (lf 3539327) (lf 88520417992841) (lf 88520417992841)) (node (lf 101716705222821) (lf 8265105207707556298792) (lf 101716705222821) (lf 101716705222821)) (node (lf 811075) (lf 1153030368271532102) (lf 811075) (lf 811075)) (node (lf 132507192058031) (lf 792721500716531744) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143619768341) (lf 95669055520814) (lf 18143619768341) (lf 18143619768341)) (node (lf 61575939866664) (lf 9150666023434607001652) (lf 61575939866664) (lf 61575939866664)) (node (lf 52232641372183) (lf 720650714417987592) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 891816085010481194) (lf 7852564565) (lf 7852564565))) (node (node (lf 86441664369572614550765582) (lf 1008900884732313624) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2023615) (lf 135798813491208) (lf 2023615) (lf 2023615)) (node (lf 139653010940062) (lf 720654012952870926) (lf 139653010940062) (lf 139653010940062)) (node (lf 115457101795695841518534718) (lf 9445777904215524180028) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 125905692598437) (lf 864785697058848798) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 5369126954) (lf 12953575599) (lf 12953575599)) (node (lf 8121032805) (lf 7305631313796454940698) (lf 8121032805) (lf 8121032805))) (node (node (lf 10134659219) (lf 131951865233475) (lf 10134659219) (lf 10134659219)) (node (lf 58277203632162) (lf 1116988376643207214) (lf 58277203632162) (lf 58277203632162)) (node (lf 5436399625) (lf 140746079264848) (lf 5436399625) (lf 5436399625)) (node (lf 70926084202545) (lf 9445624766435030515744) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 101715094446217) (lf 1116988374764159022) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030833297) (lf 9298239982621621616704) (lf 132503030833297) (lf 132503030833297)) (node (lf 991319) (lf 792708306576998408) (lf 991319) (lf 991319)) (node (lf 974935) (lf 122053039210538) (lf 974935) (lf 974935))) (node (node (lf 122606218043535) (lf 8855401009271242670104) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526453) (lf 98415820488718) (lf 12953526453) (lf 12953526453)) (node (lf 8657838113) (lf 792711606990929934) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841393) (lf 1071965570348187718) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 6912598055) (lf 1026915284315570216) (lf 6912598055) (lf 6912598055)) (node (lf 35737953509409) (lf 135801497845808) (lf 35737953509409) (lf 35737953509409)) (node (lf 1117024664621465828) (lf 8781442897289941483546) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 99516339626131) (lf 837753103238774808) (lf 99516339626131) (lf 99516339626131)) (node (lf 61026184060943) (lf 963886880033259604) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376005711) (lf 6936615357632695353352) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074417) (lf 1044925280483098660) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102815008792731) (lf 1144019868133081152) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 9298240000213807661152) (lf 1466515) (lf 1466515)) (node (lf 1007707) (lf 891787500258377736) (lf 1007707) (lf 1007707)) (node (lf 2056315) (lf 8781541988576371720240) (lf 2056315) (lf 2056315))) (node (node (lf 88521357631641) (lf 1008898685977493544) (lf 88521357631641) (lf 88521357631641)) (node (lf 94905178124558541550665754) (lf 806241100255068180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1071934784022380558) (lf 1876069) (lf 1876069)) (node (lf 70926620958785) (lf 1153043558988349534) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 756688309946753158) (lf 3408249) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26940786663433) (lf 7084387486198430908456) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728441) (lf 1153024870713393212) (lf 141300197728441) (lf 141300197728441)) (node (lf 61579966890084) (lf 8781695098869074690074) (lf 61579966890084) (lf 61579966890084))) (node (node (lf 1237015) (lf 116558702706772) (lf 1237015) (lf 1237015)) (node (lf 131403519221903) (lf 1135039059036438640) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 8781316786604770230280) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 90167201890340) (lf 2023635) (lf 2023635))) (node (node (lf 18144022454287) (lf 954848893110747160) (lf 18144022454287) (lf 18144022454287)) (node (lf 9002857885867424759956) (lf 806222407751811080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701855) (lf 9445804897225986129928) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389566573) (lf 891816085681651772) (lf 8389566573) (lf 8389566573))) (node (node (lf 7084274890716363292816) (lf 138550009102460) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68173815038004) (lf 135800021450778) (lf 68173815038004) (lf 68173815038004)) (node (lf 16443547813) (lf 8781388850795878055956) (lf 16443547813) (lf 16443547813)) (lf 141303956250849))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171700928) (lf 155653) (lf 155653)) (node (lf 8265006124671490523280) (lf 864790094971142196) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103916399665309) (lf 891811143248035872) (lf 103916399665309) (lf 103916399665309)) (node (lf 61029808136231) (lf 1044916484390076436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42882966872070) (lf 3375485) (lf 42882966872070) (lf 42882966872070)) (node (lf 31339370061833) (lf 7896071247040891846696) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197695665) (lf 999907980940656710) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826572574827) (lf 738678305187987488) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268893331) (lf 131951865495664) (lf 10268893331) (lf 10268893331)) (node (lf 1071953480082833550) (lf 8265006131814288850990) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 696403) (lf 8559982879317617229832) (lf 696403) (lf 696403)) (node (lf 1859795) (lf 1044925280752042020) (lf 1859795) (lf 1859795))) (node (node (lf 34636831121423) (lf 8855148807692109463576) (lf 34636831121423) (lf 34636831121423)) (node (lf 93696104730989123072213014) (lf 98415417835528) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364353055) (lf 8559955861018387841038) (lf 69825364353055) (lf 69825364353055)) (node (lf 140754468946164) (lf 9445624781828193304636) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 89070240841860) (lf 3440943) (lf 89070240841860) (lf 89070240841860)) (node (lf 450381955452911620) (lf 1080989265364385892) (lf 450381955452911620) (lf 450381955452911620)) (node (lf 4362592315) (lf 98417297195044) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 999880487445594132) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 87970662170760) (lf 105562780491840) (lf 87970662170760) (lf 87970662170760)) (node (lf 128104447385737) (lf 9298167911833444024360) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 135804584968272) (lf 1630279) (lf 1630279)) (node (lf 139654084812974) (lf 7305757417884556427296) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 18143619751945) (lf 123156846215264) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849709) (lf 8855446063959214129210) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 8560027915313891016712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 999907975236206634) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326811) (lf 1144008873553674264) (lf 122606352326811) (lf 122606352326811)) (node (lf 1515577) (lf 98415418376200) (lf 1515577) (lf 1515577)) (node (lf 6510338129) (lf 8781388847497343172622) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887615) (lf 1044943972181082182) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 1543577607) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 1144008873956327454) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 135805256138794) (lf 17114325179) (lf 17114325179)) (node (lf 8121032745) (lf 7305649328194964455450) (lf 8121032745) (lf 8121032745))) (node (node (lf 7748434236364146507923) (lf 105564659540032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103365905588388) (lf 1135006073687605300) (lf 103365905588388) (lf 103365905588388)) (node (lf 663561) (lf 127551335661672) (lf 663561) (lf 663561)) (node (lf 70926084186193) (lf 1153009474127659040) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 828746454143238280) (lf 1008905282241953844) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8855301943827497320592) (lf 8265105231896812109908) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510256153) (lf 9445525674049088651272) (lf 6510256153) (lf 6510256153)) (node (lf 2039929) (lf 7305757426680649449520) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104910) (lf 8855464059666025971736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526425) (lf 78070694699022) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490593) (lf 846754802519474190) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808577) (lf 1071978764487606352) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1122313) (lf 3424615) (lf 1122313) (lf 1122313)) (node (lf 15503532199) (lf 6641611585233067819048) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288176160) (lf 1071955129416925232) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117024664621449384) (lf 8191246166121964421146) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 117108525703317) (lf 1080947483117223960) (lf 117108525703317) (lf 117108525703317)) (node (lf 61026049810447) (lf 1117010366875762774) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302181903) (lf 639585921125171208) (lf 5302181903) (lf 5302181903)) (node (lf 140753663541424) (lf 8781442902787499622436) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 102265185853586) (lf 1035951069262037088) (lf 102265185853586) (lf 102265185853586)) (node (lf 93091568025198314593337380) (lf 8855473108646722584676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402709) (lf 74774039101448) (lf 8389402709) (lf 8389402709)) (node (lf 8255266875) (lf 1071953475720052784) (lf 8255266875) (lf 8255266875))) (node (node (lf 106113677910161) (lf 1134999475544096808) (lf 106113677910161) (lf 106113677910161)) (node (lf 855787295844221082) (lf 1044933529773604884) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 64328745918501) (lf 1044913186124136462) (lf 64328745918501) (lf 64328745918501)) (lf 141304359002305)))) (node (node (node (node (lf 286727) (lf 9482761497348356702400) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 1135009371148746810) (lf 6644080675) (lf 6644080675)) (node (lf 106115557138605) (lf 87968916832288) (lf 106115557138605) (lf 106115557138605)) (node (lf 128108608643271) (lf 8191147083631627206676) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 87420906365063) (lf 3539325) (lf 87420906365063) (lf 87420906365063)) (node (lf 89464347826477860678565896) (lf 9371810772940340330536) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9445602264933595545776) (lf 1112516664597741638) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826438291503) (lf 891800691847544864) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 94568604368926) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 9150666020136072118318) (lf 1450033) (lf 1450033)) (node (lf 7852433429) (lf 720650709988802568) (lf 7852433429) (lf 7852433429)) (node (lf 2007157) (lf 9445804912619148918820) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915351) (lf 7084306412609045069848) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515671) (lf 891787497708085256) (lf 1515671) (lf 1515671)) (node (lf 4649011904371877330974) (lf 7305604285601620901902) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 140754468896956) (lf 1071960072789819452) (lf 140754468896956) (lf 140754468896956)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063587) (lf 1135039057962696816) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341807) (lf 1112516662316040228) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642343) (lf 1153002877057892372) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96767761850504) (lf 139647641436227) (lf 96767761850504) (lf 96767761850504)) (node (lf 128105521160329) (lf 8855473075661373751336) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 12013371472) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856946281) (lf 846764698124124192) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825475609) (lf 138550009004156) (lf 3825475609) (lf 3825475609)) (node (lf 106114751783057) (lf 8265105220901695832128) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510272597) (lf 891787497708011528) (lf 6510272597) (lf 6510272597)) (node (lf 16443547861) (lf 1153030364848504874) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326799) (lf 8855247886883911794712) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120639541) (lf 1071931486091722760) (lf 8120639541) (lf 8120639541)) (node (lf 6510338081) (lf 78072573673486) (lf 6510338081) (lf 6510338081)) (node (lf 140204578693311) (lf 8560289158177139441734) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 9150666011339979096094) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588751483038) (lf 846775148047990832) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136905372803303) (lf 891797393312661530) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 378315564248088580) (lf 1080969471201927232) (lf 378315564248088580) (lf 378315564248088580)) (node (lf 12617883812) (lf 1135009372222488634) (lf 12617883812) (lf 12617883812)) (node (lf 647235) (lf 130849266565171) (lf 647235) (lf 647235)) (node (lf 70926084153393) (lf 9445732852826087604256) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 32437673615379) (lf 1144016569598197818) (lf 32437673615379) (lf 32437673615379)) (node (lf 434227) (lf 9150666041026793046100) (lf 434227) (lf 434227)) (node (lf 991329) (lf 8560136001704948105224) (lf 991329) (lf 991329)) (node (lf 136905641238713) (lf 846773494217146416) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 35736342749209) (lf 94568604467230) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622809) (lf 1044933529370951694) (lf 16711622809) (lf 16711622809)) (node (lf 17181712544) (lf 8560181040999756775438) (lf 17181712544) (lf 17181712544)) (node (lf 70926889590897) (lf 1153049056546455632) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 92919001325703) (lf 3539313) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503581351) (lf 6862999535715749363752) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421857) (lf 103359462211635) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315742763) (lf 9445624763136495632410) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136348821) (lf 86871888756766) (lf 117110136348821) (lf 117110136348821)) (node (lf 91277957943850287122169870) (lf 1080987067414872160) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929432590) (lf 6051198663690790535176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023669) (lf 8191246171619522560036) (lf 2023669) (lf 2023669))) (node (node (lf 103914654638229) (lf 1144037460319125600) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916265447573) (lf 9298276037806919712880) (lf 103916265447573) (lf 103916265447573)) (node (lf 8322236500) (lf 999873891315466248) (lf 8322236500) (lf 8322236500)) (node (lf 139654890217658) (lf 8781650074967428808752) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 123705863938201) (lf 102266125385786) (lf 123705863938201) (lf 123705863938201)) (node (lf 1548349) (lf 98416625795098) (lf 1548349) (lf 1548349)) (node (lf 13134604257418583777316) (lf 1152999578523238414) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 141304358904033)))) (node (node (node (node (lf 548899) (lf 3359007) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1135012669683630144) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 1071955128343183392) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143526599) (lf 7305757411287486660628) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95667176464518) (lf 3441023) (lf 95667176464518) (lf 95667176464518)) (node (lf 97318121824393) (lf 8855392010868080934952) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602263833815416992) (lf 135802974470214) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 4649083970763082022958) (lf 1071944679626719264) (lf 4649083970763082022958) (lf 4649083970763082022958))) (node (node (lf 14429642887) (lf 94569275457576) (lf 14429642887) (lf 14429642887)) (node (lf 62126769446953) (lf 8855301945472603127860) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 720650712538939400) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 1044931877552914474) (lf 8389566565) (lf 8389566565))) (node (node (lf 86440483642843358226989070) (lf 864785696656195608) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1466519) (lf 74772159815688) (lf 1466519) (lf 1466519)) (node (lf 140202699579551) (lf 7305631307199385174030) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634747966) (lf 8781650081564498575420) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 1144052854287220860) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341871) (lf 103366105989162) (lf 8523341871) (lf 8523341871)) (node (lf 66527500754985) (lf 9445777882225291624468) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812127763) (lf 11544002627) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123400) (lf 9372080988917983051816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 126458200121478) (lf 135805658841168) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129856913489) (lf 8560181050895361425440) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954929289) (lf 864786795630952494) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 9298167925027583557696) (lf 132503030833321) (lf 132503030833321)) (node (lf 794711) (lf 1071931485487185928) (lf 794711) (lf 794711)) (node (lf 991351) (lf 130849266335786) (lf 991351) (lf 991351))) (node (node (lf 105014032031887) (lf 8855392002071987912728) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825541145) (lf 1112470481350590478) (lf 3825541145) (lf 3825541145)) (node (lf 794657) (lf 792711605111881742) (lf 794657) (lf 794657)) (node (lf 9408965512754617893054) (lf 1044943972449714246) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 3154452519) (lf 864785697729937448) (lf 3154452519) (lf 3154452519)) (node (lf 35738221944865) (lf 96762392371248) (lf 35738221944865) (lf 35738221944865)) (node (lf 132506789388457) (lf 792718202181648410) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321931657363) (lf 85772108693528) (lf 86321931657363) (lf 86321931657363)) (node (lf 34637904994347) (lf 1116998272247857216) (lf 34637904994347) (lf 34637904994347)) (node (lf 876635) (lf 5903597689503081414664) (lf 876635) (lf 876635)) (node (lf 111225344864161882050265136) (lf 1071944679627259936) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 49481915809819) (lf 1080969473349779520) (lf 49481915809819) (lf 49481915809819)) (node (lf 1482931) (lf 9150666042126304673878) (lf 1482931) (lf 1482931)) (node (lf 540484737614643224) (lf 891787498379329544) (lf 540484737614643224) (lf 540484737614643224)) (node (lf 1153058410315284664) (lf 8191246178216592326704) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52778772971544) (lf 810740302372831272) (lf 52778772971544) (lf 52778772971544)) (node (lf 34638576050203) (lf 1071934784626606094) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 999877188910710798) (lf 15369789603) (lf 15369789603)) (node (lf 70926889525313) (lf 1044957166589247582) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 684626317392527492) (lf 3473779) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663461) (lf 9150395800859894513704) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744801) (lf 1044938479656304700) (lf 141300197744801) (lf 141300197744801)) (node (lf 68727060930667) (lf 1071941381092147226) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7822230218758660702340) (lf 98966516662324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131403519221927) (lf 1080989266438127716) (lf 131403519221927) (lf 131403519221927)) (node (lf 61579094270030) (lf 666607517010395144) (lf 61579094270030) (lf 61579094270030)) (node (lf 2007219) (lf 9445624768634053771300) (lf 2007219) (lf 2007219))) (node (node (lf 103364831715476) (lf 1135043455203901560) (lf 103364831715476) (lf 103364831715476)) (node (lf 134702859460773) (lf 98418102820912) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332690001951) (lf 9445777875628221857800) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658067565) (lf 1071953475720282160) (lf 8658067565) (lf 8658067565))) (node (node (lf 123705863905425) (lf 123156846313568) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723839311925) (lf 84667764465690) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 8781370836397368541204) (lf 16443580645) (lf 16443580645)) (lf 141304224686305)))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 1080987066341130336) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298023808194401697948) (lf 846775147242684452) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076870068535266394310) (lf 891794095449096212) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 97316511015049) (lf 83572547936280) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318121808009) (lf 9150548923247225389096) (lf 97318121808009) (lf 97318121808009)) (node (lf 1876181) (lf 1153030364848906310) (lf 1876181) (lf 1876181)) (node (lf 140203907735727) (lf 8191147090228696973344) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1677910037) (lf 98967590404148) (lf 1677910037) (lf 1677910037)) (node (lf 61576946524206) (lf 9298239976024551850036) (lf 61576946524206) (lf 61576946524206)) (node (lf 122609976631495) (lf 8781370829800298774536) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852433461) (lf 103359462211626) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664369572064459407374) (lf 1026915283241828376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1368215) (lf 999897532694511624) (lf 1368215) (lf 1368215)) (node (lf 1144037465621446814) (lf 8781370833098833657870) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304358985967) (lf 1071960072790048828) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1220741) (lf 3522871) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 963864888861179934) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 12013142058) (lf 12953575583) (lf 12953575583)) (node (lf 7047258153) (lf 720660608143589402) (lf 7047258153) (lf 7047258153))) (node (node (lf 10403094675) (lf 139648446742595) (lf 10403094675) (lf 10403094675)) (node (lf 58278008963115) (lf 837768498280611892) (lf 58278008963115) (lf 58278008963115)) (node (lf 860231) (lf 140754065293392) (lf 860231) (lf 860231)) (node (lf 62129856716849) (lf 999887084515360800) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715631349897) (lf 1135002773273673774) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030800529) (lf 9372026958916594040896) (lf 132503030800529) (lf 132503030800529)) (node (lf 712729) (lf 8191147077034557440008) (lf 712729) (lf 712729)) (node (lf 2040055) (lf 1071978764487606314) (lf 2040055) (lf 2040055))) (node (node (lf 122608365592719) (lf 9150548914451132366872) (lf 122608365592719) (lf 122608365592719)) (node (lf 12416622761) (lf 891790796242968590) (lf 12416622761) (lf 12416622761)) (node (lf 8657838161) (lf 8781442890692871716878) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841377) (lf 1153030364848816198) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355835527) (lf 3391845) (lf 13355835527) (lf 13355835527)) (node (lf 3763342978612457652230) (lf 1080958479844114472) (lf 3763342978612457652230) (lf 3763342978612457652230)) (node (lf 70922862469153) (lf 999897535378866224) (lf 70922862469153) (lf 70922862469153)) (node (lf 9150666052579048063144) (lf 846761397710192666) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117108525670547) (lf 864774701003046936) (lf 117108525670547) (lf 117108525670547)) (node (lf 25841409253391) (lf 1008922876307046484) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449747535) (lf 7305550239107557474312) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363505) (lf 7305703376888051138596) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 837756402579759250) (lf 1008923973939626070) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 9372026976508780085344) (lf 1482805) (lf 1482805)) (node (lf 745499) (lf 8781541966586139164680) (lf 745499) (lf 745499)) (node (lf 8523849851) (lf 9445624775231123537968) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357631633) (lf 1026913084487008296) (lf 88521357631633) (lf 88521357631633)) (node (lf 105016045559963) (lf 891811142442729492) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930430972003) (lf 1152999578523009038) (lf 59930430972003) (lf 59930430972003)) (node (lf 70926084087873) (lf 1071984262045859944) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 756688309946753156) (lf 3424633) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 26940786647049) (lf 8264979106917989695528) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557105825) (lf 108857020432435) (lf 106115557105825) (lf 106115557105825)) (node (lf 68177238007914) (lf 9445777885523826507802) (lf 68177238007914) (lf 68177238007914))) (node (node (lf 2080579607) (lf 117658214334550) (lf 2080579607) (lf 2080579607)) (node (lf 131403384938639) (lf 1144046258291196016) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 5903651732698609958920) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1071946878650286116) (lf 2023603) (lf 2023603))) (node (node (lf 34636831121435) (lf 1008892088639291416) (lf 34636831121435) (lf 34636831121435)) (node (lf 9002839869819446395028) (lf 806225706286743560) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909938719) (lf 6936642382528994508814) (lf 52232909938719) (lf 52232909938719)) (node (lf 8389500989) (lf 8191246184813662093372) (lf 8389500989) (lf 8389500989))) (node (node (lf 8264866511433774596240) (lf 139649520730238) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68174016389172) (lf 98416626335770) (lf 68174016389172) (lf 68174016389172)) (node (lf 1099005867797004452) (lf 846758097832984596) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141303956250817))))) (node (node (node (node (node (lf 286725) (lf 9482770506747171569856) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1080962877085319220) (lf 1335331) (lf 1335331)) (node (lf 103916399599773) (lf 1112497970349654048) (lf 103916399599773) (lf 103916399599773)) (node (lf 108203214782563847118798886) (lf 6936768486617095995412) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42884040613894) (lf 3391869) (lf 42884040613894) (lf 42884040613894)) (node (lf 57727649128457) (lf 8265006128515753967656) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695649) (lf 999907976914124870) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826572574767) (lf 8560027928508030550048) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671562903) (lf 136349912006776) (lf 10671562903) (lf 10671562903)) (node (lf 1071961176731410574) (lf 8855446057362144362542) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5704933397) (lf 693629116653715464) (lf 5704933397) (lf 5704933397)) (node (lf 1859763) (lf 8781695104366632828964) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165839) (lf 774711505085333528) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515699) (lf 806241099449761800) (lf 1515699) (lf 1515699)) (node (lf 4649011904371877396558) (lf 8781316789903305113614) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 1153060609606975676) (lf 999902477678149692) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 450388552522678276) (lf 1080990364876013670) (lf 450388552522678276) (lf 450388552522678276)) (node (lf 4362592303) (lf 90167940087844) (lf 4362592303) (lf 4362592303)) (node (lf 1908841) (lf 1044916484390387732) (lf 1908841) (lf 1908841))) (node (node (lf 96766755192968) (lf 123154966773827) (lf 96766755192968) (lf 96766755192968)) (node (lf 101716705222793) (lf 8486529186987256873000) (lf 101716705222793) (lf 101716705222793)) (node (lf 5839118407) (lf 127555362160720) (lf 5839118407) (lf 5839118407)) (node (lf 1144046262788341934) (lf 846764696245076000) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2214797333) (lf 125355869470820) (lf 2214797333) (lf 2214797333)) (node (lf 106114751783081) (lf 9298167921729048674362) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108003719927611542) (lf 738665112927502344) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 1044943972181000234) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357582479) (lf 8264925054926368129048) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543157) (lf 74774777528328) (lf 4362543157) (lf 4362543157)) (node (lf 8657838175) (lf 891790796242894862) (lf 8657838175) (lf 8657838175)) (node (lf 141304358756543) (lf 108858899562566) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113757855906) (lf 8264925058224903012382) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 12013371434) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404901) (lf 738675006653104154) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1220629) (lf 123156845822019) (lf 1220629) (lf 1220629)) (node (lf 103365905588388) (lf 864793394579767354) (lf 103365905588388) (lf 103365905588388)) (node (lf 7047094281) (lf 1071984266676387944) (lf 7047094281) (lf 7047094281)) (node (lf 70926084186161) (lf 8560289137286418513952) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 828750302635278472) (lf 1135006071808557108) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497287824) (lf 9150548947436481200212) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 991317) (lf 7305757404690416893960) (lf 991317) (lf 991317)) (node (lf 8658034793) (lf 846773492338098224) (lf 8658034793) (lf 8658034793))) (node (node (lf 8191210140627843072142) (lf 9150666008041444212760) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711688377) (lf 98415820800014) (lf 16711688377) (lf 16711688377)) (node (lf 17181712606) (lf 9445579720543152078862) (lf 17181712606) (lf 17181712606)) (node (lf 70927023743073) (lf 1153043558988234832) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2751537159) (lf 3375473) (lf 2751537159) (lf 2751537159)) (node (lf 11745419427) (lf 6862972514117985091624) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268019740704) (lf 891816085010481203) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449976939) (lf 8560181047596826542106) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 1116976280136253464) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026049777679) (lf 1144031964640034902) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449862223) (lf 8781289765007005958152) (lf 7449862223) (lf 7449862223)) (node (lf 140753663492272) (lf 846766895268331556) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 88521223397525) (lf 1080987065535823968) (lf 88521223397525) (lf 88521223397525)) (node (lf 93091568025198314593337364) (lf 9150621013826612281444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68176164110420) (lf 1071931485487497224) (lf 68176164110420) (lf 68176164110420)) (node (lf 17114833147) (lf 1153018270220681264) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863954577) (lf 1144006674798854184) (lf 123705863954577) (lf 123705863954577)) (node (lf 1126004373065261234) (lf 98416223682580) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 13134604257418583777378) (lf 8781695092272004923406) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304358969585)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 1008911880117026880) (lf 2886000675) (lf 2886000675)) (node (lf 106115557073053) (lf 135800424103968) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407277777095) (lf 8560081965106489327636) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318121824421) (lf 7896161319033439420456) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595545760) (lf 108858899480627) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 4649083970763082219598) (lf 87966299275296) (lf 4649083970763082219598) (lf 4649083970763082219598))) (node (node (lf 14429642899) (lf 963857191340261406) (lf 14429642899) (lf 14429642899)) (node (lf 35737416622121) (lf 8264979113515059462196) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916693) (lf 6493974564656153624584) (lf 14295916693) (lf 14295916693)) (node (lf 8389599349) (lf 891809487940616234) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636696870927) (lf 8855193843688383250456) (lf 34636696870927) (lf 34636696870927)) (node (lf 2023609) (lf 891811141637423112) (lf 2023609) (lf 2023609)) (node (lf 4649011904371608895518) (lf 693632413309550606) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 2089087) (lf 1153024867290447932) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3391797) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 1144046257217454192) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341791) (lf 98417297424420) (lf 4228341791) (lf 4228341791)) (node (lf 7584161895) (lf 8781650059574266019860) (lf 7584161895) (lf 7584161895))) (node (node (lf 1204243) (lf 1080947480969371672) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 9150620980841263448104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15436792007) (lf 7986839632) (lf 15436792007) (lf 15436792007)) (node (lf 70926084202605) (lf 9445579730438756728864) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3825410057) (lf 139649520631934) (lf 3825410057) (lf 3825410057)) (node (lf 132504104607919) (lf 9150548936441364922432) (lf 132504104607919) (lf 132504104607919)) (node (lf 712789) (lf 74772159741960) (lf 712789) (lf 712789)) (node (lf 16443547829) (lf 122052099571754) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365609119) (lf 8265006119719660945432) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362543145) (lf 1112519958971924488) (lf 4362543145) (lf 4362543145)) (node (lf 53332689952801) (lf 1071934784022069262) (lf 53332689952801) (lf 53332689952801)) (node (lf 140203773386943) (lf 999907976175927366) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 4764917767) (lf 4764917767)) (node (lf 8412526040113757855876) (lf 783720904437121064) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 1112492473865175088) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 84667764391962) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3099287204759376904196) (lf 1080987063388209219) (lf 3099287204759376904196) (lf 3099287204759376904196)) (node (lf 103365905588388) (lf 963875884916981824) (lf 103365905588388) (lf 103365905588388)) (node (lf 745551) (lf 130853897093228) (lf 745551) (lf 745551)) (node (lf 62129454063665) (lf 1044923081728786464) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50031738707987) (lf 954868683783176256) (lf 50031738707987) (lf 50031738707987)) (node (lf 483379) (lf 8855446079352376918102) (lf 483379) (lf 483379)) (node (lf 794649) (lf 846751503984590856) (lf 794649) (lf 794649)) (node (lf 141303956185273) (lf 8781496952580097933360) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53330676293663) (lf 1008893188419354654) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150449853405299277976) (lf 1112516660839645198) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6913040483) (lf 891790798793261070) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590881) (lf 130849266565200) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 92919001325701) (lf 3359091) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503515783) (lf 7084360464600666636328) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744829) (lf 103366106153020) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449960491) (lf 999883785980477466) (lf 7449960491) (lf 7449960491))) (node (node (lf 6641530511650192507012) (lf 92369446895656) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91277957943850287122137102) (lf 1117015864433901664) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223439) (lf 666607514460258312) (lf 6510223439) (lf 6510223439)) (node (lf 2056437) (lf 8560181053094384680996) (lf 2056437) (lf 2056437))) (node (node (lf 87971467575444) (lf 1117024658647875696) (lf 87971467575444) (lf 87971467575444)) (node (lf 101716973625493) (lf 9372063014101892137072) (lf 101716973625493) (lf 101716973625493)) (node (lf 8322285652) (lf 8781650052977196253192) (lf 8322285652) (lf 8322285652)) (node (lf 2072701) (lf 1044931877821808688) (lf 2072701) (lf 2072701))) (node (node (lf 106113677893777) (lf 105564660269120) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738222026805) (lf 806241100657721370) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241507) (lf 693635711844433940) (lf 15638241507) (lf 15638241507)) (lf 141304358904001)))) (node (node (node (node (lf 297256268312133636) (lf 3440927) (lf 297256268312133636) (lf 297256268312133636)) (node (lf 15235080355) (lf 1080980469271363668) (lf 15235080355) (lf 15235080355)) (node (lf 139100905906333) (lf 1071944680231256096) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143526567) (lf 846758099175309332) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95668115996815) (lf 3473791) (lf 95668115996815) (lf 95668115996815)) (node (lf 128104984289447) (lf 9150539916047970631720) (lf 128104984289447) (lf 128104984289447)) (node (lf 581699) (lf 1071965574978715718) (lf 581699) (lf 581699)) (node (lf 4649079464414407147566) (lf 6936768493214165762080) (lf 4649079464414407147566) (lf 4649079464414407147566))) (node (node (lf 7895918115861830975622) (lf 783718703803252776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35187660800040) (lf 8855446060660679245876) (lf 35187660800040) (lf 35187660800040)) (node (lf 6376054855) (lf 8191075019440519381000) (lf 6376054855) (lf 6376054855)) (node (lf 8389566549) (lf 96764271394858) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572614550798358) (lf 954857689203769368) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564839) (lf 98415418146824) (lf 1564839) (lf 1564839)) (node (lf 139653010940118) (lf 720654011073822734) (lf 139653010940118) (lf 139653010940118)) (node (lf 115457138711704186634616894) (lf 1044938474891575356) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 9297915704756752678942) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 108863664209962) (lf 8523341855) (lf 8523341855)) (node (lf 7047274537) (lf 1071938082557493268) (lf 7047274537) (lf 7047274537))) (node (node (lf 5570256915) (lf 105563585798208) (lf 5570256915) (lf 5570256915)) (node (lf 8560118009301034107016) (lf 963865989312331822) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 663623) (lf 140746078945331) (lf 663623) (lf 663623)) (node (lf 62129856913457) (lf 891800694397911072) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88520954912905) (lf 1008901983707070510) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751766673) (lf 9371954901322555981888) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967255) (lf 6936768480020026228744) (lf 8120967255) (lf 8120967255)) (node (lf 1040503) (lf 140746078945322) (lf 1040503) (lf 1040503))) (node (node (lf 122606218076303) (lf 9150539907251877609496) (lf 122606218076303) (lf 122606218076303)) (node (lf 8120639529) (lf 806232303759261710) (lf 8120639529) (lf 8120639529)) (node (lf 8657838161) (lf 8191147080333092323342) (lf 8657838161) (lf 8657838161)) (node (lf 2105473) (lf 8781695123058330501190) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 2751782919) (lf 963864889532268584) (lf 2751782919) (lf 2751782919)) (node (lf 70922862567473) (lf 98418102501424) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835899561) (lf 8560081968405024210970) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 99516071190675) (lf 756688309945958424) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941189349391) (lf 1135012670757371968) (lf 26941189349391) (lf 26941189349391)) (node (lf 58280156708930) (lf 6051171642093026263048) (lf 58280156708930) (lf 58280156708930)) (node (lf 111225898279995991730552880) (lf 9445804910420125663264) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 49481915785234) (lf 1116998270368809024) (lf 49481915785234) (lf 49481915785234)) (node (lf 1532083) (lf 9298194964217533874272) (lf 1532083) (lf 1532083)) (node (lf 778331) (lf 8191246156226359771144) (lf 778331) (lf 778331)) (node (lf 1121531563521933496) (lf 8560181059691454447664) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52780853370910) (lf 837761900137103400) (lf 52780853370910) (lf 52780853370910)) (node (lf 67623924883483) (lf 1153019920428040206) (lf 67623924883483) (lf 67623924883483)) (node (lf 15504007331) (lf 1044913185855504398) (lf 15504007331) (lf 15504007331)) (node (lf 70926621089889) (lf 8781695136252470034526) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 756683911430455428) (lf 3539315) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 22542605918217) (lf 9297969753449839362088) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171377) (lf 103366106382396) (lf 106115557171377) (lf 106115557171377)) (node (lf 68727060930661) (lf 1153006175592775706) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957683957892) (lf 102265051545658) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015240155279) (lf 1080990365949755494) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586579) (lf 8559955857719852957704) (lf 6107586579) (lf 6107586579)) (node (lf 2056439) (lf 999889283538616356) (lf 2056439) (lf 2056439))) (node (node (lf 1302559) (lf 1144050654458658936) (lf 1302559) (lf 1302559)) (node (lf 6936804533563976614036) (lf 108863664611398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825498701903) (lf 1071931485487726600) (lf 69825498701903) (lf 69825498701903)) (node (lf 70926889492541) (lf 1153018270220910640) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123708011454617) (lf 131952939335792) (lf 123708011454617) (lf 123708011454617)) (node (lf 35188466204724) (lf 98416626106394) (lf 35188466204724) (lf 35188466204724)) (node (lf 134705812644005) (lf 738671708118220820) (lf 134705812644005) (lf 134705812644005)) (lf 141304224686273)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 1117015863360159840) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401632412) (lf 891811143516471332) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266394278) (lf 891794097328144404) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 97317584773263) (lf 10470162499) (lf 97317584773263) (lf 97317584773263)) (node (lf 128104984289445) (lf 8412724196293774934056) (lf 128104984289445) (lf 128104984289445)) (node (lf 1745029) (lf 122052099571763) (lf 1745029) (lf 1745029)) (node (lf 140203773452463) (lf 8560081971703559094304) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143619768329) (lf 102266125287482) (lf 18143619768329) (lf 18143619768329)) (node (lf 61576946524200) (lf 9298276004821570879540) (lf 61576946524200) (lf 61576946524200)) (node (lf 118211661586583) (lf 9445453616455050592264) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 1044938474622779434) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615255) (lf 1080958478770372632) (lf 88521357615255) (lf 88521357615255)) (node (lf 2023591) (lf 1044933528968298504) (lf 2023591) (lf 2023591)) (node (lf 139652943757470) (lf 7305649321597894688782) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304358985951) (lf 1153024867290677308) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1351813) (lf 3359035) (lf 1351813) (lf 1351813)) (node (lf 125905424130181) (lf 1008900885134966814) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114341567) (lf 7986610218) (lf 17114341567) (lf 17114341567)) (node (lf 8121098345) (lf 8560009910810986151962) (lf 8121098345) (lf 8121098345))) (node (node (lf 14161191059) (lf 1080950779504255006) (lf 14161191059) (lf 14161191059)) (node (lf 58278008938530) (lf 864790096044884020) (lf 58278008938530) (lf 58278008938530)) (node (lf 581641) (lf 1071978765091717214) (lf 581641) (lf 581641)) (node (lf 70926084186217) (lf 1044923081460154400) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6789122479188201341064) (lf 1144009972528431150) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7084346957107568115856) (lf 9298276011418640646208) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120885273) (lf 8560081958509419560968) (lf 8120885273) (lf 8120885273)) (node (lf 2089207) (lf 127550597431338) (lf 2089207) (lf 2089207))) (node (node (lf 7010483411371519295630) (lf 8855446045267516456984) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416622745) (lf 891811142040076302) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 7305757407988951777294) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841345) (lf 9445804931310846591046) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355901063) (lf 3424613) (lf 13355901063) (lf 13355901063)) (node (lf 11342766243) (lf 1116987276863143976) (lf 11342766243) (lf 11342766243)) (node (lf 96716463925156082222497824) (lf 1044933531652653104) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1080992019110461608) (lf 8560136011600552755226) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117110136283283) (lf 954846693550620696) (lf 117110136283283) (lf 117110136283283)) (node (lf 61026049810471) (lf 1117009267364134996) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465167) (lf 639585919246123016) (lf 5436465167) (lf 5436465167)) (node (lf 141303419314353) (lf 792723699739787300) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 86871888846994) (lf 1080981567977685078) (lf 86871888846994) (lf 86871888846994)) (node (lf 31339638464533) (lf 9298276029010826690656) (lf 31339638464533) (lf 31339638464533)) (node (lf 6376087579) (lf 9445624753240890982408) (lf 6376087579) (lf 6376087579)) (node (lf 8389615723) (lf 999895880608383024) (lf 8389615723) (lf 8389615723))) (node (node (lf 106113677910173) (lf 1035920283741765672) (lf 106113677910173) (lf 106113677910173)) (node (lf 138001528627387) (lf 1112497969544347668) (lf 138001528627387) (lf 138001528627387)) (node (lf 59930162520101) (lf 8560289127390813863950) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304359002361) (lf 1153049056546488424) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 57727649128485) (lf 9150422822457658785832) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197728433) (lf 108863664291910) (lf 141300197728433) (lf 141300197728433)) (node (lf 68177036656740) (lf 1071941381092376602) (lf 68177036656740) (lf 68177036656740))) (node (node (lf 2080563219) (lf 123155772473440) (lf 2080563219) (lf 2080563219)) (node (lf 131404458745999) (lf 1135043457082949752) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 6493947543058389352456) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 1153011673150914596) (lf 2056419) (lf 2056419))) (node (node (lf 52229017165851) (lf 1080949682677350424) (lf 52229017165851) (lf 52229017165851)) (node (lf 9002857884217955877012) (lf 806229004821676040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364451359) (lf 7305577264003856629774) (lf 69825364451359) (lf 69825364451359)) (node (lf 114852675792889672658419772) (lf 8560181066288524214332) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8265006124671624773784) (lf 864786796436258862) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557187741) (lf 1071941381091909658) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 891794094777778196) (lf 1892455) (lf 1892455)) (lf 141303956119745))))) (node (node (node (node (node (lf 548869) (lf 9482770506746634698944) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 1135006072613863476) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 87966299349024) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214755541699262988326) (lf 7305703368091958116372) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 42884040736783) (lf 3416479) (lf 42884040736783) (lf 42884040736783)) (node (lf 89464347826477860678582308) (lf 9150449844055423057960) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197630113) (lf 1112511167039520838) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129856700463) (lf 738678307067035680) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10268893319) (lf 138548935262332) (lf 10268893319) (lf 10268893319)) (node (lf 8781505959783715618958) (lf 9150593962542034059310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 958549) (lf 8781343808202534502408) (lf 958549) (lf 958549)) (node (lf 1728691) (lf 9445777891021384646692) (lf 1728691) (lf 1728691))) (node (node (lf 52231030448159) (lf 6641584554839210524696) (lf 52231030448159) (lf 52231030448159)) (node (lf 1564857) (lf 1112485874110955528) (lf 1564857) (lf 1564857)) (node (lf 3542202753600629358622) (lf 9445399576558056931342) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 140754468946108) (lf 1044938474622943292) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 73733) (lf 3506479) (lf 73733) (lf 73733)) (node (lf 450388552724029444) (lf 1117019161895043174) (lf 450388552724029444) (lf 450388552724029444)) (node (lf 4362592287) (lf 135800692539428) (lf 4362592287) (lf 4362592287)) (node (lf 7047274597) (lf 81371108868116) (lf 7047274597) (lf 7047274597))) (node (node (lf 96767761850510) (lf 125353990062147) (lf 96767761850510) (lf 96767761850510)) (node (lf 128105521225897) (lf 8855464068462118993960) (lf 128105521225897) (lf 128105521225897)) (node (lf 6912925767) (lf 135805256138832) (lf 6912925767) (lf 6912925767)) (node (lf 139654017630382) (lf 8191201133424225517600) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1677893641) (lf 131952939237488) (lf 1677893641) (lf 1677893641)) (node (lf 97318524493969) (lf 9298239979323086733370) (lf 97318524493969) (lf 97318524493969)) (node (lf 1108007568553853078) (lf 8781388844198808289288) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 108858899480618) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606352326807) (lf 8855220865286147522584) (lf 122606352326807) (lf 122606352326807)) (node (lf 3825639465) (lf 1071931485487259656) (lf 3825639465) (lf 3825639465)) (node (lf 6510338081) (lf 78070694625294) (lf 6510338081) (lf 6510338081)) (node (lf 140204578824415) (lf 1071965570347958342) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 8412490009117514285188) (lf 8265006123018195828766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 130849266098218) (lf 17114325167) (lf 17114325167)) (node (lf 136904835916005) (lf 8560027925209495666714) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801155093) (lf 131952938975299) (lf 46732801155093) (lf 46732801155093)) (node (lf 11812577444) (lf 1008908582655885370) (lf 11812577444) (lf 11812577444)) (node (lf 860169) (lf 1112519965414375528) (lf 860169) (lf 860169)) (node (lf 62129722499121) (lf 999887085454999584) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 828750302635262088) (lf 1144013271063314484) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8855301943827363070096) (lf 8855446078252865290324) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 696345) (lf 846751502105542664) (lf 696345) (lf 696345)) (node (lf 113643749955258445950943288) (lf 8191201142220318539824) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140077751713934) (lf 9298239960631389061144) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416524441) (lf 78073312182286) (lf 12416524441) (lf 12416524441)) (node (lf 15101313184) (lf 891790796914212878) (lf 15101313184) (lf 15101313184)) (node (lf 70927023743041) (lf 127550597431376) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 180157179838382084) (lf 3441009) (lf 180157179838382084) (lf 180157179838382084)) (node (lf 15503515811) (lf 7084333443002902364200) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228420168508112928) (lf 891816092325429308) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7315742819) (lf 891797395863027738) (lf 7315742819) (lf 7315742819))) (node (node (lf 117108257235077) (lf 1134990678645768216) (lf 117108257235077) (lf 117108257235077)) (node (lf 61027123585039) (lf 1026943871886327904) (lf 61027123585039) (lf 61027123585039)) (node (lf 6375989263) (lf 9445372551661757775880) (lf 6375989263) (lf 6375989263)) (node (lf 958563) (lf 8560136017098110894116) (lf 958563) (lf 958563))) (node (node (lf 103914654638235) (lf 1117015862554853472) (lf 103914654638235) (lf 103914654638235)) (node (lf 93091568007182266614972436) (lf 9150666049822886068324) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6443188308) (lf 1152996279988125704) (lf 6443188308) (lf 6443188308)) (node (lf 16980598971) (lf 8560289146082511536176) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223381137) (lf 95669055619118) (lf 88521223381137) (lf 88521223381137)) (node (lf 9224227824150620029082) (lf 135799619026964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134568226422340206628) (lf 9445777878926756741134) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 141304358969569)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 1080969474155085888) (lf 6644129827) (lf 6644129827)) (node (lf 139101174472877) (lf 1044933530578911264) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407277777063) (lf 792714905525813268) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 783713206245908614) (lf 3383707) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 92919941079177) (lf 8265096200508301541416) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933595480224) (lf 108863664521286) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 4649083970763082219566) (lf 1044923081459843104) (lf 4649083970763082219566) (lf 4649083970763082219566))) (node (node (lf 10671546503) (lf 1008893187614048286) (lf 10671546503) (lf 10671546503)) (node (lf 62125695688745) (lf 8855274923874838855732) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443416725) (lf 6936696422425988169736) (lf 16443416725) (lf 16443416725)) (node (lf 8121131109) (lf 96762392346666) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915343) (lf 783720903363379224) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564851) (lf 891787500996575240) (lf 1564851) (lf 1564851)) (node (lf 140202833862871) (lf 9445426598155821203470) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726687) (lf 8560289152679581302844) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 303109) (lf 3424565) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 1135043456009207928) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 1071955128611618852) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243881) (lf 1044916484659019796) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1543675923) (lf 86871888125982) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123428) (lf 9150666016837537234984) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14362927238) (lf 16576774224) (lf 14362927238) (lf 14362927238)) (node (lf 62129856946257) (lf 891800692518862880) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88520954929301) (lf 810743600102408238) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849681) (lf 8855446067257749012544) (lf 132503030849681) (lf 132503030849681)) (node (lf 8120885333) (lf 1044909887320309768) (lf 8120885333) (lf 8120885333)) (node (lf 16443416757) (lf 127550328799274) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421577519247) (lf 7896161310237346398232) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362543129) (lf 1153019920025387016) (lf 4362543129) (lf 4362543129)) (node (lf 794705) (lf 6936768483318561112078) (lf 794705) (lf 794705)) (node (lf 9445881521099734106302) (lf 8781650087062056714310) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 810742502201393192) (lf 1368103) (lf 1368103)) (node (lf 35738356162593) (lf 891811144321777712) (lf 35738356162593) (lf 35738356162593)) (node (lf 136904835915945) (lf 1044919782924959770) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 378330957410877444) (lf 1117015860944044099) (lf 378330957410877444) (lf 378330957410877444)) (node (lf 1433647) (lf 1008911881190768704) (lf 1433647) (lf 1433647)) (node (lf 876623) (lf 140749501890668) (lf 876623) (lf 876623)) (node (lf 70926083956785) (lf 8781695102167609573408) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 31887850692626) (lf 963875883037933632) (lf 31887850692626) (lf 31887850692626)) (node (lf 417827) (lf 9150593984532266614870) (lf 417827) (lf 417827)) (node (lf 8120967193) (lf 8781496930589865377800) (lf 8120967193) (lf 8120967193)) (node (lf 1153058410315284712) (lf 9445579739234849751088) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 53330676293657) (lf 94569275555880) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 98415821029390) (lf 1531963) (lf 1531963)) (node (lf 3911169165770642440226) (lf 8781541969884674048014) (lf 3911169165770642440226) (lf 3911169165770642440226)) (node (lf 70926889590849) (lf 140746079174736) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 92919001391241) (lf 3391859) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 8264952085320225423400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691323553) (lf 103362079621180) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181459499) (lf 1044919782925271066) (lf 7181459499) (lf 7181459499))) (node (node (lf 7822122132367603810436) (lf 11544002704) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91277957943849737030778894) (lf 1135030262943416416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965263) (lf 6493920521460625080328) (lf 7583965263) (lf 7583965263)) (node (lf 2007267) (lf 891802893421166628) (lf 2007267) (lf 2007267))) (node (node (lf 103364831715482) (lf 1135039057157390448) (lf 103364831715482) (lf 103364831715482)) (node (lf 134702591025317) (lf 9372081028500401651824) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826911) (lf 1044909887589253128) (lf 1826911) (lf 1826911)) (node (lf 8658067579) (lf 8781695110963702595632) (lf 8658067579) (lf 8658067579))) (node (node (lf 123705863938193) (lf 116559776546900) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723839311931) (lf 891811142845382682) (lf 68723839311931) (lf 68723839311931)) (node (lf 128108474425509) (lf 7305631310497920057364) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751857)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 1017911383462019235) (lf 1008923974744932438) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7084401006900703232156) (lf 98417296883748) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 127008828350631) (lf 8560136008302017871892) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95668115988614) (lf 3506559) (lf 95668115988614) (lf 95668115988614)) (node (lf 128104447402121) (lf 9371900844932887904296) (lf 128104447402121) (lf 128104447402121)) (node (lf 680003) (lf 1112519963132674118) (lf 680003) (lf 680003)) (node (lf 140203907735783) (lf 7305703374689027883040) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1253401) (lf 1080956279210246184) (lf 1253401) (lf 1253401)) (node (lf 504438345926295592) (lf 9298167918430513791028) (lf 504438345926295592) (lf 504438345926295592)) (node (lf 5839052823) (lf 8560009900915381501960) (lf 5839052823) (lf 5839052823)) (node (lf 8389566517) (lf 1071953475719790634) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550798350) (lf 963864888458526744) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564823) (lf 74774777298952) (lf 1564823) (lf 1564823)) (node (lf 123160269340830) (lf 8560009904213916385294) (lf 123160269340830) (lf 123160269340830)) (node (lf 115457138711701987074490430) (lf 8781695117560772362300) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1122437) (lf 3408183) (lf 1122437) (lf 1122437)) (node (lf 95119098552453) (lf 810742501530304542) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575611) (lf 135802974158890) (lf 12953575611) (lf 12953575611)) (node (lf 7584161893) (lf 9445804903823055896596) (lf 7584161893) (lf 7584161893))) (node (node (lf 82814444134824463330082835) (lf 123155772080195) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31888924565538) (lf 1008901985586118702) (lf 31888924565538) (lf 31888924565538)) (node (lf 7047094343) (lf 140749501890640) (lf 7047094343) (lf 7047094343)) (node (lf 70926084202577) (lf 8781541979780278698016) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 101715631349909) (lf 1080959577745129518) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607917) (lf 9150666030031676768320) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510272537) (lf 7305703361494888349704) (lf 6510272537) (lf 6510272537)) (node (lf 974951) (lf 1044957166320730154) (lf 974951) (lf 974951))) (node (node (lf 122608365592731) (lf 8265105198911463276568) (lf 122608365592731) (lf 122608365592731)) (node (lf 8120639513) (lf 806234502782550030) (lf 8120639513) (lf 8120639513)) (node (lf 6510223393) (lf 8560081961807954444302) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841401) (lf 9445777909713082318918) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 6912548903) (lf 1008900885806055464) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567457) (lf 96765009854512) (lf 70922862567457) (lf 70922862567457)) (node (lf 136905372803241) (lf 792718204060696602) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117108257235091) (lf 94568201715736) (lf 117108257235091) (lf 117108257235091)) (node (lf 61026184060971) (lf 1144019870012129344) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436465223) (lf 6493893499862860808200) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363561) (lf 90165322530852) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87421711769747) (lf 1135012668878323776) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466531) (lf 9150666047623862812768) (lf 1466531) (lf 1466531)) (node (lf 745555) (lf 8560181037701221892104) (lf 745555) (lf 745555)) (node (lf 1153058410315186360) (lf 891809490490933296) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 52780853370904) (lf 864783497901375528) (lf 52780853370904) (lf 52780853370904)) (node (lf 94905178124558541550665770) (lf 1153057303823384590) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 126459139874978) (lf 78072573984782) (lf 126459139874978) (lf 126459139874978)) (node (lf 70926621089857) (lf 1071978764487721054) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 756688309476966532) (lf 3375481) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 57727112241189) (lf 9371756729744811786280) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171361) (lf 1071960077420576828) (lf 106115557171361) (lf 106115557171361)) (node (lf 558507933760831588) (lf 1044919783193903130) (lf 558507933760831588) (lf 558507933760831588))) (node (node (lf 7822230220957885309060) (lf 105563586428992) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131404458762415) (lf 1117024660526923888) (lf 131404458762415) (lf 131404458762415)) (node (lf 3320801289020732096530) (lf 666607518889443336) (lf 3320801289020732096530) (lf 3320801289020732096530)) (node (lf 2023651) (lf 1044925280483409956) (lf 2023651) (lf 2023651))) (node (node (lf 18144022454295) (lf 94568470216728) (lf 18144022454295) (lf 18144022454295)) (node (lf 9002857885867424759972) (lf 16576544819) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332689936415) (lf 1152996279988355080) (lf 53332689936415) (lf 53332689936415)) (node (lf 8658067517) (lf 9445804919216218685488) (lf 8658067517) (lf 8658067517))) (node (node (lf 123708011454609) (lf 136350985846904) (lf 123708011454609) (lf 123708011454609)) (node (lf 68174016389178) (lf 84670381948954) (lf 68174016389178) (lf 68174016389178)) (node (lf 15638241445) (lf 8560027921910960783380) (lf 15638241445) (lf 15638241445)) (lf 141304224555201)))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1335431) (lf 1335431)) (node (lf 234209173339127812) (lf 1135030261869674592) (lf 234209173339127812) (lf 234209173339127812)) (node (lf 9298010295745849426076) (lf 1112497970618089508) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076843046387410583718) (lf 8781541973183208931348) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 97317584773257) (lf 11543904323) (lf 97317584773257) (lf 97317584773257)) (node (lf 101716168319113) (lf 8855446054063609479208) (lf 101716168319113) (lf 101716168319113)) (node (lf 1876101) (lf 122057803939920) (lf 1876101) (lf 1876101)) (node (lf 139654084813030) (lf 792721502595579936) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 2214797335) (lf 105564660170816) (lf 2214797335) (lf 2214797335)) (node (lf 97318524526761) (lf 8265006138411358617658) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976533143) (lf 7305649318299359805448) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 103361341259818) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615247) (lf 1116987275789402136) (lf 88521357615247) (lf 88521357615247)) (node (lf 2023575) (lf 1112516660436992008) (lf 2023575) (lf 2023575)) (node (lf 1843297) (lf 738668409583337486) (lf 1843297) (lf 1843297)) (node (lf 141304358985919) (lf 9445804925813288452156) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1105927) (lf 3391803) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 1116987276192055326) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819325103) (lf 16576544810) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642281) (lf 720660610022637594) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403111059) (lf 864783491928686632) (lf 10403111059) (lf 10403111059)) (node (lf 477413449425838114) (lf 1008905284121002036) (lf 477413449425838114) (lf 477413449425838114)) (node (lf 7047012361) (lf 127550597431347) (lf 7047012361) (lf 7047012361)) (node (lf 62129722695761) (lf 87968178634784) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720660063086346376) (lf 837768496401563700) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8855301943827497320616) (lf 9372062987713613070400) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 794709) (lf 792708308456046600) (lf 794709) (lf 794709)) (node (lf 2023655) (lf 130849266565162) (lf 2023655) (lf 2023655))) (node (node (lf 8191075032088930599054) (lf 9150593950447406153752) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711622837) (lf 891790799531458574) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 846754800640425998) (lf 8657838113) (lf 8657838113)) (node (lf 70927023808625) (lf 1044957166320730192) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13356032135) (lf 3457381) (lf 13356032135) (lf 13356032135)) (node (lf 11745435815) (lf 1135001675372658728) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288241712) (lf 98418102730800) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1117020816129425576) (lf 846761399589240858) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321931657349) (lf 1008889889079164952) (lf 86321931657349) (lf 86321931657349)) (node (lf 34637770743823) (lf 1008923975818674262) (lf 34637770743823) (lf 34637770743823)) (node (lf 6375989319) (lf 8190993954647226564616) (lf 6375989319) (lf 6375989319)) (node (lf 140753663541480) (lf 8560081973902582349860) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 102265185861787) (lf 1144031962760986710) (lf 102265185861787) (lf 102265185861787)) (node (lf 33538661720085) (lf 9372063005305799114848) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389402715) (lf 999873890375827464) (lf 8389402715) (lf 8389402715)) (node (lf 8389615675) (lf 1044931877553176624) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357598865) (lf 1080956280015552552) (lf 88521357598865) (lf 88521357598865)) (node (lf 138001394393243) (lf 98416223453204) (lf 138001394393243) (lf 138001394393243)) (node (lf 64328745951333) (lf 999877189850349582) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304359002353) (lf 1153052355081388140) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 25840603750407) (lf 3473785) (lf 25840603750407) (lf 25840603750407)) (node (lf 57728185999397) (lf 9297996775047603634216) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197728417) (lf 108859637760070) (lf 141300197728417) (lf 141300197728417)) (node (lf 68177238007908) (lf 1153006175593005082) (lf 68177238007908) (lf 68177238007908))) (node (node (lf 5838725143) (lf 125354795728996) (lf 5838725143) (lf 5838725143)) (node (lf 855780697969049742) (lf 1144050656337707128) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 117661972979858) (lf 7305604282303086018568) (lf 117661972979858) (lf 117661972979858)) (node (lf 2056403) (lf 8560289139485441769508) (lf 2056403) (lf 2056403))) (node (node (lf 18144022421519) (lf 6198817661073102192664) (lf 18144022421519) (lf 18144022421519)) (node (lf 516153) (lf 806232303356608520) (lf 516153) (lf 516153)) (node (lf 52232641437727) (lf 666610815545278478) (lf 52232641437727) (lf 52232641437727)) (node (lf 141304224768189) (lf 891816087560699964) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8265006124671624773776) (lf 1080959578550435886) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472891) (lf 806234503990509600) (lf 139101174472891) (lf 139101174472891)) (node (lf 61029942616135) (lf 81369229508628) (lf 61029942616135) (lf 61029942616135)) (lf 141303419248833))))))
set_option maxRecDepth 524288 in
private def p37396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x58c1aa83e50dfe1d6429280f90716122451c8ad7086a1cd43c8819b112e205e42c8816a243133c853511f899e429c75f511d897a357a816c2cf02ea4362177cca9195a0c6c16790d902ea06d47388453099a0c6c18e815102a60744129842b01660f441d98383205a0bba88dc501223316cc2b35117820a425288ac17d219b16ac85fc12903a53a8e0da90329c2742fc7bf84cf099a3a8c2cf86790ace17642808509094200ec7094ea3a17e3de426d84d91ef63dfc86687731f0613746de8f810616444475150dd900e43743514ea39efe133c2668ea30b6e19e42b385d90a02424425082cd007605cc4f95113872e1222886c125019543fe1aa83e4a1fb0f2c1d050d589863552838c74120e142fe866910f09ba136c26c90bf221a43543bb90fd2222133c87f51118356436a887c77b1f4942fe866830b09ba42fc229831b059e443486c81750b6e442a886c77b1b99442e22981d4a21311cc1d0874d1015441e124836d0741441616489eca1ef3ebc7d384e51f413ebe26d84d91f5d43368668f79219a43da881c7ad0b31440637786fd0f1143fe8538faca1fb133c8538fbaa1f71e8435150f98e3a1e2287bc4cf214e3e9287ac76707c943ce2d98568a1e329fc1f68a74a1df0f0c24450ed8b4a15a2875c139074143962669072a1bb0b3c226831aa1ab133c8538fb8a19f14042b550cd899e137487290d509b243340d590cea19b133c86690dca1d31b5c873c79b0d454336866845321aa05d42de81d4a1ab137426790d521cb19ec6e650e38b5e15a286fc27100e1435626790d521bb19ec7bf50db8b8642ea86ac4d921aa436c86750d5a1aa437a86dd0db0b864372870c7410a49437626d90bb21b9437e8658fbaa1bb432c7dc50db861642fc229831b059e436604a8097009e02aa85fc4cf217d4356267867b21a9435e02780990121435626e8dcd1efe11547bf830b06360c741678271012e005c00f804f1ab209ec77790d387f60d6c1648242a1a3130c6ac50cf899e19ec7d650cd899e19ec75a50cb899e19ea864c7410e7a1672863c7410e7a1652862c3910e0a1872861c29f00ed1d2e3a58708a1830d6c12450bfa14e3ad285ec6db0d4542ee3d08598a17300dc03b50b78efe1e0438450b584fa0c62859c6d72163183434f50af8ad642b62ec90ab8a021282854c2c10679429e3bd867a88e711cc24283a0a14b0d641ab8022a14704ec03950a1850a0c6284fc80b0d36201284ec3d11239426e2d785b10b423f1284ccff30961425e155813900ed425603a8073078e0502849c1a503520e82848c03d0941423e1e38144a11b043429150598e7a110c82c47b18e7a1ec2845c0bb004542260b58510a10f14343845085841240620e3c38b070e071a841c66b09a91d4e39d8752a1030f0403b5063a0c6223282dd05b06c941fe30984b0a02b0f2c80a507d81c605021ecc34d07b106f61c58387037941ee4229079911e223283bd05b08bd41d62ae818f02a141ce0588150a0e313e4292482f90fa20ba837c0c706c920f6447883ca0db111417f506b84c6187a834c1c306c9419e39d86550ea140ae36786c50d723f32801c4470d4120ce14383832006206a0cac195070640ac40a480d901a20ca1b2c34b06c9419639f864520b9418e4478876903f21a440f506186aa1da41f4505f909221ee43e887a86fb0d4c1be487f903e21a443f41c3905a21e20dfc1bf072e070a426c80d109921b639d8723077e1d42407c80f10da1ba282ec5d10c3d416e423882d910e20b282cc7690f6120d640788350705415e38083a0a0ab1d9438450538c1e0e82828c1150741413e1aa873d0ed21c221bbc35306ed0dee1a9837aa09b1d7c1ebc34d07ad412e335867a860b1d943d7430386060e541825049878e41222a0c99f0a822652824c10902851e2e108826e86eb0d4c1ba47878f161bb43c3504787620eac53650458e82042427c8522a0871cec38f89b4a0831c943c4903f8dfa17ea1f1c35507c540de39d9036a07b1c9c3c4503b884a119481cc3832006211254cc73b1531124e39f82670baa18720a3c6ed0dfe144209fc147071604fa247c493070e123a81bc3c90e421d525adcb3516b61f5c5af5035966e2dac3de8b6ca06702ec0ae5031890611c41d04757878a1d5a817c2ed070640b6411902b90fa20e2814c73b07921d5a813c3c1078e0802412c869104918860848144856b098c31042b185620e2415a49b587921d524d8c9b1136a26ec29589be95370f2c3ab4a9987961d52546ca8d15362a842958a94951b2a3454c852f151d2a3629a8541151926c64d789b70a5e26c24d7c5350a8226ba812c26b0ba21872811c71f0e9d4086048809300ea01cc0888445078e3fca80fc13501d94076025901b85b2021280cc02f0445405e33682d70571405638e8752a0270aa403a501180ea01cc807c3c7055d40361e18490a017221c43750098d6219e2803c66b0cf140161c1882b2007223c41a5001853601d27ffc60d09613ff609181d29ff7012c0424ff9854601d27fbc13307413fd62f0867881bf034c06f80229fe71cfc13183a09fe3110c3b483e69fdf10240b9423d845a08f40114fed80aa12c27f5c73d0d3a3fa613586229fcf098c30e4fe583ce05ca7f1c1090a452d46153829507411ce639b873916a13f861d283ed08bd08de11482370045) (ReplayFast.packedGroup 6 0xd12520c5fd0cb928de02983a08b0712ec7c3407b855201e603c801700f513be3bd856887cb04a42d981d6849b02d412683e51ef23e2426f84e10d8a3e147c58f8d222209341f28f7909de137c7c28f1b06160b2487c84cf012a0244167801d11de05bc89b816289df09341f28f89016a3de42708f8b0d8a3e3426f8f85222209341f28f89016a1aa47bc84e11f161b147c684df1f0a1e843608f8718e231b418584ef02ea06ec0da81b90116023472d86a50c1e160c1d049e7897a3de22c1c4cd015641cc70a85778066425a277cf890d823e1c18584ee8aeb0e0c374900b106d13be78d84cf059202ac86c82cf057208141048ee5006a0a8c2fb824687cb02d426b86c71efd093605a83e509de09348a584df1f821b147e2424d816a0f94277852521e6443c126857509be15dc0cf8e610d52409c18582c9213a3c822bbc0b507ca13bc29290f3221e09342ba830b0592242c49585770b06248c3f0892c8aeb457464f8ca313ce067c84986a9204e0c2c164857521a5279e6518c9f22ba025404882fd00ae11cc1d08c9f06160b24495891f21ea15d6189891d12260fb41dd891a849b443c87980b507ca13bc292830b22b2093404681db03c60b244f3424d89be13348ad85690ad615d42bb82c904990a8615083a0849b29044e58a4303ce05943cd89811c361e240638729146d0916126801b0489443e1f280b509de443a8aec05905f6024a4f3c9ed0622279a8adc4cf099a398479083d1225d4566879809907ca02d4277914fa23a3e82879c0b507ca13bc88790f3229d45463928788a1e7137c8798ebaa1a7434c736514f89de443c2668fa11d5e169c2b45149835e0e82887d10f09be1dec7e050d3a1a60fda897c2bd21ef003c0aa5027a26a0f8a292d0f709be13847e144ef89ae13643638fac87cb02d41f284ef0a4a452c26b84e122a21e1c897830b111b0b24495452587ca13bc0d5809100ae016404a85252222170c05a86a9229213846588fcd19661b047e485990b8611cc10087a50f3a0e84884902707961e2437787251fd2196a292c88d09df02d4292914b09ae453c229830b091e0f94277878712ad13be05a85252296135c277452587ca0c2c164852521f306d44f8c16f11dd149687c87a10d021ed41f2830b0a4a43e43d089f122b645748a9c59f0b3143e64f880b521f24522882c2ab074143e62708fcd0ef643cc76049f18f6a0f9405a830b09b6135c36391491d6a1e84292c4530ade01f416488ef02de06d404a82fd0a4920ee1678314894b0e0c427883a87cb02d418583e5013212943c3914b09ae13bc4f882c913f207b456a49f189ae13bc266831308aa359c01380450ad215ac2a18066894b0f9404c81ab016a27c425290db22a542ee40390f9101112960d584a493e30f94446c1ab016a135c252d0db22910f9605a830b094a452c26b84e1229e454422983e489df1ddc3bd8fce87cb123c05583e5036a44121f2c04f091e436417e82c913da05bc0b980330176008c0b1835707ca1e9c2e58598894b42ec277830b111a16440da816f059212944f8488da176167c27784d722b21e8427080b50616436417e888d22bb13342b4488d86160b243da856f00fa456c2298525139627ec4f68735086a1e5c3fe8489111a27dc1d183c1111e1c344e788770c7e1d1a8adc77b1d7d42ee8ac87a1016a1aa485d808d0d4542ee85d915989de138426b8fcd0ef60c2c26784cd0156455e01b9155a15e19f2277c4ef221e3abc879c4cd21e513be27780b4a2a7138425e8d64a2a340ac7e8514f9d7e1b14761514d806a0a8c126514ba2963e943678fbaa2971b143638fa8a29345247d284db1f71452635886c71f4d45160da91449fe30d547f851478a8615aa8a2c15d228700740485141850a0c7289fc509019544f61648af8a27717641245139809e00cc03851358f460bf43514a39887628e40e243e786aa11041f35133886e43ba898c6fd0c3e1a9a890c5b90ad144160b791049c270d541f34a398716122205ace13147202d426b84e31b7e137c7c281ab21ae0bba51cce1309c6135c51c91211bad44be3bd87772265218e43e8862947302d470984df09ae28e40ba81ab033e39b4266815321a70f447964a39816a435c70984d7099e44d470984d709be28e48908fc09473384c05a8a3909ae44bc1859121195632bc18d831d059e09c413d80971df2005c00f805900ae434c3bb8fcf08e644c289bc3cf0575447e00b911e947302d486b8e1309ae133c51c9135a14e358a51cce1309ae137c2678a391c2602d489784d708aa113489890cb226744447e7513189ae1db43bd8fcf0b861e8440386d7097e3f1a897c4e109ae133c8538fcca25b13e438451298dae44a2895c509132944a63a6880285df12f46a340b59c26135c1778f8909c23e2c63584df1f0a138c6df8c6f0616133c266867b0cf21c4c8948175036a396c0a88153016a1d7c0b787731f1a1e8416489fb13ea1e4436b88911f0e221c2ed886f90de1ba2894c4cf1f1219e42ec830b21b20b3c18c82c91e3609c415c820504123b941238017006a02ac04851278bee0922892c4bd1ac5448e00f8246a23f007c12142ef9c26137c26b84cf05de28e68538fc085df384c27184d7099e0bbc8538dd685df384c26b84e3223e114c270830b22420bba292c16f02e6052405d90c90b3a)) (q (ReplayFast.packedGroup 6 0x1334267888f03563e1427284df1f163de433d805b0ee6067c72d817502a2054c00780b3110a0b3c8c54885a3260b247a2819f1cb607246358c6f01263c6c0ed81df03c60ae41e9897713da0b441d78884911f3e2414180fd1b7e21d47a290d71a8e02d402d8097059e0c6413d8ee504e2133c4478678850703f46df828302ea46560cf8e5b1f12409c8b949e7809e4652141cf8901fa36fc8e08f4505063e2c86b8d4713ce409c33d84d50ee622bc7c649e7892a3de402d80971ffe0b3c8508f86850736fc8e08f450392199433d86790ee61de486b8d4705060b3c4f3809685071a4c34890a106320c6c2e6828304f610a4230884910b217a24f3cdbf21ae279c6a351c58aae21528e0d181013a3e2c3328c6b18de19ec33c87710ef2025416786930d223c6c2e682b90576004c21784d50aae1ba42ad884307b121f602d82cf012d03f67c480fd099a133c27484e71f163e148e08f45238a05d40d18e5b02a2002443e8080a38b133c2748f8b09ce3e1433d87732387436c7c651c18cf646d63b991b50b863e3207ed17901f946ae1088022a2f305d47c491ab22f146fe2ad8152a35705d48c49027235546f624386db068946ee4218898a373134c2b4517b82ca45ea07ecf8901fa409c33d40fd9f12409c07e48bd8be217e43844885a072118207ec0fd1f121dcc7c688af117a3d1426a800d110922f607e8f89204e22f28dbc71f0c8e17442fd51b58eda1dcc7c684870db646ce3d08806a36304cc81051af8a12159a45ec30b039231ac63786790cf61c4c3b987711f1a121c36d88af09aa126424b88bd11961ba4213884d08c522be2aa90db1f0903f67c48f8b115e03f28d6d02100f1456e01c915aa35705d48d548af82ea19946358c6f115e3d148c491aba35645cc72d51ab813e31b463881a3034206747c290210aaa135424a8f79235300dc8ccc05500e945ce2ad91a502a103f67c48f8b18d631bc07e8f45115f0b643328257a2e619ec18c831b22ce1a4404280870ee61dc412b8427075a1e5402381918706224a07ecf891f1603f48cc830b0cca07246358c6f0cf219ec38987730ee23e3424385c31f0a155426a8499092e1ba442688af116a064423151a78ab605548d2c01109a9468e2cf85c31f1a46863b9919f8a1215b28cec55b233702c40aa51998b3e3e247c586650cf61dcc7c685c31f0a155426a85670022142483a8e1502ca396a8cbc035232d03f67c480fd1f16199433c867b0bb21db43b98f8d090e07fc0fe809f022e351c013804100ce09c431d8f870dba197440385fd0f1a1a328cbc29b00e103f67c58f890cca19e433d87130ee61dc47c6848701fa027c1008117026a38540b8802d0a12032c056800f02c60f3c15e8f1a81fb31ac6378d472312009c020808505c60b9417391971cb6059407e51978ab6135424c8011092e0554374884307ad03f66358c6f1c2a142409380d100ce032c10e83a706c603f48025195813243ca8c9c09d23230be4049518f859600d403a5179a2f23d128c6c55d20e5462e15c8f1aa313351c8c3c0410105461609781370741460e2f786090bad460604e917f85f202527d7c0411f5e02124f3c05b13cd45f602d8096a2f702ec077517990fa021a8bbc66b22eb0b5415d51738cca0b648b38085010e15f400684d4a2e316648b7c769088643fa8b6c2d91ff545ae0c7907522d3002404151678cca0b643495165859223ba898cf1b0cd6135424a8f7921eb016c7ff50c58bfa12c2810c293054a0e827f0c05b01213ebe1718f1a935f0104042488f8bb23c6c16482b9040a00f41234887810a002c15c4885810a21f616a8f1a90eb027404a809105f2016c7c584e11ef121ce027902090e31bd489847478a9e26ba303c7370c0d181639b86048e671ccc3a347958e6a1e523cbc7350f2d1e4639a87908f331cd43cc47938e6a1e4a254c49509510d861a5836086c70d2c1b1436786960d9a434c4231fc121761aa90f48a4b1494427c4d71f5d210e42788429053213c4144819909e206242ac87d10a90e0e43e838290b321f442e485190b22142275c86909d5217e434885e90df221c43740b7910e02da42dc8871109215e443885a907f221c41f4839911e20e2410c88f1041204e44788128dd321d4374485590e21ba2429c8730dd113ae42b84ea9073214c275483790aa13aa1c1c8390705204641b8382816f204405b4ffb89c63fea80ac73b202941ae39f906aa11b13f484643058e7a0c12833c3c920cd417639f905ca08f0ed48234a9b8e762a6a811c73b20451d5e39d8756936b1cec4da50258e7e409215ac73f05690fa61aa83e88f671cf43d947af8e7a1eba3aac73b0ea91d4639d87508e9f1cec3a740c386b2030a1bcc35306f1187e39f861e9fd31cfc7f446238e7e188a30dc73f0c353f9e39f8fe68c3b1cfc30e421786ae085a7f1c7411fc514863a085208a531d0429445238e82148a293c7410a4d1bee37d90c4a087195482147398e661ce28b1c09f22c301548afc0352001456e1d0813706da03b28acc60b0e11452e15282930342443e0ce83a0a1f3027c02a90f3826a00cc0394325813a04d489c82a50526424c19281f8a1a70bc43c5509d85e20e8284bc5ed0be61c2210dc21b019111be17c86a0864b424c04e846f064a0e8402b808ea04f19ac78d4a3780a228da805c46f05ee) (q (ReplayFast.packedGroup 6 0x2ac78d925b24c63b9292dc0071d4a351c25e8f79000236fc09485b303a605d47f080ab00b6025c1908327007a12c49228205048e17dc92d526782ea025a932c0bd0a3613fa931c20924894986056800f01ea0d6c112525f91061df292ec11703a5496e7f0809701560be481252598466008a421c8430dd1495e1c381c0a4ab05f42ae81508437086c00a5245859e0be47c58f1b246719b415c514980ae01641d049698366452241ac20904490bbe8b78162804b45bc2ce4001800e3a9403e8c6d18e23e241778f79106a01544b480050002000c012802d005e3854772922b1f0a494472d80bb2486008c0b181b7246525a61778f79106a01540038ea50b663e2403e896924aa00cc05d8023040a49140ba81d3022e48c403980771dca029c13882a9203217847c35245840a491292ac0071d4a16cc70a812503a605d49274969906a001c75285b31cb605bc2ad817920e605442b381d31c2a02b42808117006603ba41ac0071d4a16cc7c482ef1ef201f46a380a3004e0104094922b1f0a019c1f281d3098e109c0bf8f87106a021426684e90ad23e2c3b990b31f1920d622683ad04e2001c75285b31f1231ac63782cf04a60c3441a8f45108a0d1422f86dd0ee61e1c2e5896885df3e240038ea505de00140168e1509c6012c00192511cb6490c05d9253a46a058a928c55b02f20542177c0071d4a0bbc02584e3244612ec72d808302ea493c05d903302c63e1c003807d24a23b948fd9242a4a300dc2fb82a32122038c075924b2461493e0038ea502e648ec70a524d815a032a925c01f0491492641a881b0511491e35186450d4d49160b19243879e3c6c920c66b057948fe2ce8597247b1e842e5523b82ba48e6056910d8a12443291bc54703a548d60ba8082a46748c41088139245d48c601a807300ee0a6c053522f82620e82916c05f074148ae2739224a45305e48728082a44f02c40655225830a020a911c04b09c648860bc8082a43f02b40b1521d8882217290dc13f0246234a1e9c3d307aa15d2901c723240501ee04f807aa4330f04157521781764856076822b0045484e076872f01dd0f9e3b383e6a42306ac86b520f8132457484990d6a41b0eec1bb520b804202b4121835b0199482616785fd0d410a0e33682090505481e33684d4a3e7139c8f952058426182c2eb5203877e1d4a900c0bd09fd03de010824681e303dc00c80f0a3ff067c04b51fd8a02460a8fdc2091e3547e604e918105f245740d481a521262d442408344a3ef067c7d751f5887e21728f9c18f0105472601b91c8a3e3026402781d9035206948f7d02100e147b60058084a3d7082480b51e99fee01e28f3c80b101247963b287b2a3c7024c0ed8096a3c3174430e51df85aa3fea8eec9af23b7133c15c51d989d2475e17189aea3ab024402b83a0a3a713e429140fd89d203f28e8c55b02a9473e2aa85669fef04ec7fb51cd8a3e04528c1c555230542ce3d090b2a39713ec06151c980aa01ca8e3c7a10b29470e35491c184e20d128dac76d0cf9468e3b986c50cfd465600e8072a31f082415c51898c1a12b28c1c5a10acd45e61678084a2631cac2fd502780aa008a457c7730d8a19ea44fd045095d21d616a80848ac328dc03840fd8082406a003cf8901fa001c2b0889f1f1621d46df81ab1f0a137c7bc805b23263d143608fff1f0d21d644f8f8b02ea133c26686a909c6139c7bc8f850346396c43a8f4502a21b1436080091f1a3e1c04087a10c1a0b3c352489f89ca13a47c281ab1b7d15867c480fd000e15847c5889f1b7e46047a286c1049a43d47c3489f8ac23e2c26784cd09c6139c7bc8f85113e21d47a2489f8d8a470a43ad1b5113d20a62ec88288ac31ac42748f4510ea36fa003c00702ea45e48ca8dbe800f03f47c48561000e46047a286c50d823e347c388af2261290610991829187027c24381f8800f3e248138006914f121c04f8200800f36fc2b08f8914823de48c78007113f19f486785d905d23e1c414c5e121223b92174cfff002e1282003cf890ac236fc5208f79231e1354003801301fa19d441482e91a8d20a602a80371ffe3e1c3608f45013e01d4138829b04463b92174cf8901fa19d42b08dbf231e135403189af231210c41748f45014a1b0444f88a71f0e17dc16642e998de31ac24b84990ee21de4374884d108620a43b98f8d0022004c34081c9061646d424384631f0a228c461907506620f6445f82bd04a60ba28c7c55b115e396c7c68faf0ee638548c5c5b1233d29067c4856101fa1aa424a804b09aa156c2aa88af1cb63e147c687730d7a1b1433e8f871e8a17647d78e15234612f42cb8d470a260aa452084a89f5f059481945619f1203f47c586650d623d142b0809d012a0244167801d00b63c6c7bc82bb092a0f3c26a855b02c6396a447c09f055204d403c45619b7e03f47c48f8b0d623d143568f8d090e1aac7c386650d52462c2b0867d0bb23ebc6a38055055222147bc82cf111d15863588f450d5a3e3424386650d523ebc6a38055013e3de424a856109a9462e6df80fd1f123e2c3588f450d5a3e3424386ab1f0e1aa47d78d47013e0aa48c78346911f125426a85551f0a170c2cc878d14821a522b0c76d0aaa157c2b08f850b86165c40582010a261d0e3a181170aa5221604f82a906890a0e17182b881fb3e2407e8dbf0506) (ReplayFast.packedGroup 6 0x136c26a53098b5e3bda983d2d321fa391c2ad8f031dee1dec2b485b50b463c1c77f90db1e0a4bc633286af214d4b4e87e8e470ab63c0c77b817525e24b4c0b58ee70ef645cc0a886650ad2002478285b50b46020c7838eff22223682969cef725e243f49698e46a5e3137426c8da103563bfa969c1750ab63c0c77b81510012020c6d081ab25a63bfc04e85a31dbe4bb636384f2a1fb3b647818ef702ca40cc0d192f11dfe15542d1856909e622dc33984d49db34bb42cf8f031dee30ac6148ed90eda1dcc3bd8f071dce4c1c27986a90d5e1b1c25a84c31e0a3b7c7768d230f4211f402a80370d3e1a8c40184af0c320bdc81b851f21fa42e2983ced925da3c0c3b98f070b3e3bdc26684cf09ba136c2b38da11e0a140428487a11bee00ec98286a90d8e1a8c17c8edea60b19e497fc5d909414bee17c90bd8f4242f276cd2ed0b3e3c0c77b92fb1e0e4bfc35486af0d8e3c1476f87a10d460b3c17c8ed91b424c0e335930189ba221a97fcf031dee4bf686584f2a5f74bec3da85caa5f74bb42cf8f031dee170c78386c309e6130c26e8d2324223682976c59f1dee3bfc26c85550b8e159c96d8df7098614b469192ed0b0d4be62618d228b1b155477b8f0309b215a4279867309aa1254776800d0d8e3b7c3578f050d5248ac6d082f900b61a8c04b84af0f1a05d4289858ca5ef1ac433d52f58162159c979c54d01954bc60cf81a31b42139c77f52ef8ab60542976c17521ae3ebc6d0818f1c8d4bae3bd92e98ab615a2973c055095d4b962228300821f043c0828072a5c701cc03a825f201d4b860d18596a5bf00dc43952dd8ab641ca96dc50923054b6609c92d786d603b28f7c09f23dd4b4e96a88ef25a60c8c17c89030d5e3c12969d2d301254b5616388eea5a7013c02d8d2309723bb2968c69904d61872967c655055d4b3601190a504ca0e82965c3cb028910ce2198792a593005c00f824aa58f0bf40d48094a58b0b5c15d52c380aa3ffa81bd043206e12824dac809100e1c744da47e18eca1f843c152c18ec20f6295fc05b01254af63ad8792a5773b343b98ed0a5731ef495bc42908c14ad637686f10b1e148c1cb87b0a567109c23052b18eca1ec2876c55521d94abe2f09018a55b1e8435252ab907e2072418c20d04b20ae240fc81f10613a967529032a3f31b648fc52a98d424a9e1678ffaa54b1ccc82f845ea10f143c84352a38ab6159a950c165034640ca94fc73b0cb54a761048014a53706ac04850c1835607fa066d0c101994a6609380caa52f121c1a352958ab6420a949c6bf252319ac7fa40b7816e2042947c20904454a360d59180a51706ac2cc50c38272430a944c2d51f0a002c80d52878c220e82942c01d00ed4a0e14f828f046e4a0605c83a0a4cf0b3c933527f822e03ca93ec55b249f14542c340d9804603641255245a13a490e0dc8090a43b0074079521584ca085a8fdc04b09c6020a88bc80f24bd44162c38513095d40b616a901b8cd60ae27c5c163079e0af27c4c161243a0572439c055096221cc2574f8589d2406a7bcc7730b7215b27a2c3ab0e653c6e1cd83009dcb11341a24ea58882058272dc95b094e258a42dc85b0ef9385681c845e9b7f13e42884d47874a0e0a2c1c0b1227d093688b8072800f05e48c340018b0600046df824d1a8e38540198219009e12c40038c6f817631ae01189cd84ce175410b4007800236fc6a3804f049a12c42c180071d4a3b9470a80330432396c0b7855b0b66159c1668501094215142e889f70c8e1c7c2fd42c3809e026c84e90211f0909360008dbf1a8e38540198ee51e8a0b0c02780bb004608147bc84951e363e2412692410cd60f3c92742c39cb63de42ad800702de160c7528ee51e8a125410c80011b7e31ac6378f1b0586082480b8f8b139a16cc2b785670ad227cc28185070b961ed43d089fb0eb61e44448886f0cde093426a502587423e1609c9138939b001c2e38f791f0a145475285ab1cb605bc0be8a17139a402608885269f0f19948044ee58b0647ec0008dbf1a8e013c04d9245012531c603a81af03664082636c297220920a639285fa8b07160c0008dbf1a8e013c6388c6d1dca38549218f45204a02ec78d80350046081400384af202e3e2c7ff8f871f1219ac36082b90cf20b3c41490d90a1a06d40d78522a04b001c7528e151a8e40b42d981310272045c72d855b000236fc0278583096231c46368ee503a6159c0ba8501012e09ac84883a10bee0bf4812502d9cb6156c003816f18e231b40008dbf1a8e3b9470a92431e8a00d4027807704e20a8c7c39215015a3e243608319205a0542939c4e509a9490e027809b248649ca84ec091213a024a93dc3bd06f149e621f90fea4ef0084056824906b603222c1c5831dc949d617d82fd074149ce027809b232d49c629881d2a4df025c936c1b903760e82921c091012604e4098909d888a42722c1cf79092a351c01a80011b7e013c7c4858320023d141268e150176008c10292431e3619ac927c4d50aaa058c0da8f849c2b3854016924ea00300d4027809b2001160e0038ea51cb6156c88d8f790b064242935c4fd21c149a62d391cea4c70c3452b524f800e3a942d98e150a1204942b381d30ab605d49278e5a8b0717dc2c1525b8012032a6a3c0011b7e001c7528d47025216cc25e81d31ef205d402d8fe1012e)))) (q (q (ReplayFast.packedGroup 6 0x4d6e01a935aa75310a49d4539d885e4e729f8c10925954b0621792c0a7df068c86d53ed8376111c04b50158fe240529f5c10920e142363a0908ca0cf1c7c83353e98cda0af29f3c6b10d214f969b28022a7c70a8c03c53e182ea058a342c6850b153e6601c8f98a75b00cc05d90f3026a059404f807701da0eec90b82aea6bf00cc09a917aa007400c34f51b1806a4eb28d6c5d10c923f9a80ed18525ad3e7e01c935e9f3b16d42794f9986e246ac8c28ede999717dc8484c4799960d341a79241188d3e3636086789f07059c1ed81a102b53d3e7a78073236201d27a7c05300a23fdc8d64ead8346059c0ae487390e63e326e2c5ab0a2a137c2c34d51826a465a63cc3cb0ea521ce9e68d5118f213047cc8873013e12d47c18055202521ce7a784c11f3221cc6e284dd279a35447ce92f9096a3e0c961901c98f33ab49e68d510b7a12d42608f831f324b0c7ce93431f3d21ce43984b51f0521ce9e68d5109823e649618f9f18f200dc4398f9d01323ab49efc5bd26854f7604d804f202700dc80953db8b7a4dca862c109095d40767cf866505b23e1480e8691007e43147c140d581aa008a9ecc04124554f5e2aa8568a7ab1c843a753d3892a155426f84d4a7a315542b553cf813a37ca882c4e722094f362618000a797061427393c98b4e4f1e2aa8586a78b139c04151db85aa476c43a53c389f214829e0c55524e54efe33286ab0cf14ef6027809b2321101e20391f4a77710bc3b083d723761e4a0e1d3b10386222a9dcc0bb02b546ae02f91aaa76f04240a0527b8e5e03a493d5399885e4e62952c3ad0c7e1c443eb92a4a76b1c5c1b253b38cae40a29d8c71106c54ebe3948376a75b0a6c12353ab8ebe0f629d4c7bd274f1d6c3ca53a588364e8e21f83e8a74310fc35151ef834e06b48f7518789ba461a9cfc75b085220ac4169079108e1e542d38460a1ef0aec15b84d321ed4e763b0879484770eec396823b06f54e663b085790f294e56391939880934e540a84047808e01241c1539b8162033a9ccc3bf0ea94e5e1df872306ed4e562668082a72711140398075021e093409c825f07414e463908a98860f09ac183538f8f4a06b42cc538d878e0e82927c555249d4e2e18c83ad06354e262d784f2a70f09ec18e538586ca1c6c38b856aa70702cc07d81508087010c033538180b6008a9bfc2d506314df62db84f2a6f7019c1868080a6f3114c1f252c58cda4b129bbc05b1fc212bc0ba85130b0d4dd63fa820286eb0ef41ba5373824a074a861c03521854dc610b8022a6df19b4348536d87a219b48d3536b822e075a9b4c51512b54d9e023817f0105448e00b9122a6cb007c24984b08c37174430d53638ab605e40a9502f884a40ba9b0c2d906310556268801107a205520cec0bf033a05729afc37104853a8e0b48ea2a6bb05ac23f8420a6b70a3c1088242a6b302e409880f2a6af025c0f28092a6ab168c9a9c4d909e54d4601b84a0a69f1dec9a6c6650cf54d2e01c8371049200841ab93498422456a9a3c4350f2d181e2e68606a68b103c3c3507f80b641fa9a1c4db26831abc279533f91261e5299ec247048a084c1b98708a6770f440aa800f24814ce62d3855509dd44162aa85a72456061401f9104a66f1db433b531988b64c6299ac4cf0cf12fa65f48e28a66700dc12653318122080402b805908e54cbe27c932d8222148a993c209203513fe06084fe9c5b1c9c2884df383563f826c2c47505320d1a5f4c4dd1b0a135c70f8be9098633e401b8873013638446f986c71c6937ce2618cf909ba361426c8e2d242237cc2de932d264e38d2996c037099a4cae25093298a02159a993c4cf264b176433c4e2d9c46136c71653238eb61e42916c05d24594c860da8162a63f0d7c4f4531d8042006c079531b95da152456d53198b7e075a98bc05b095d4c561cb838702894c4e00b924aa62300e4079930f80420922986d24b00e14876019921d00e14c2609288dca60f1c9c3c140e78962438206bc0e701ae008a97cc6c70d863d3a565c4f1124527ae4f589e907da27b255ec52309652aee55d8ad515860fb45654abb95762b141f88abc95770fbc1f98abaa5a7372c0c78e64a503041c0818022a1fb139c8b5503b89823d527a2c10d004526ee30984b28a6b248c4908535125126de7a2903b136e152c4dd503b8aa215345a74f458a6614e429d89be9e0f0c34129903a933726844ce86751335222e3888f44901b20344454a2590f6219a319c6331449220e41e8882955b18b431e864115593c1626e8db09e0712ec2608c7c9dff1cfc39e869e9dcf01742584edf807203b276cc0b901d926c625d84c1098e354a3a3c9b10e8e3b6429b853116913b665a28543169d1d1e2a487470a7a2d0a742cbcf1ff6323a6fbc03901e203bc1a99280955337dc74286410c6e2aa2742cdf7155e18ec5b34df78c7a190c31c8aa69a4728dc03b458d9dee3c0c6fb8e850b6e163427984cd099e130c6918e47806e36862b385012609163677b8df71d0a16dc2c68eff1db23c0c35486c30d5e1b1c7838f051dbe1e842cc86a302ea0b3c17c8da109ba021a6fbcef70b5e37dc7818ef7099a15542ad84f31dfe391c36186af03463c1c86d8f049bef3b9c8d78df69dcf3b647818ef721fa391c2ad92d3260e3b9c0b593090ad21dcc783847f03fa04d497c530b8cca) (ReplayFast.packedGroup 6 0xbccaa454cb86b2532aaaac1692065554e2348a36aaa31cfc39d8660903f0e9c1b2881f0511553e23e8346aa9b0d4c1ab8242aa9706d4048553188fa54c2aa4c2f70741550e02b843b2a850d065a88340aa8f0a049475545840a3e7aaa1d29f2a85441e01c9477003e015c883553f879e54faaa1c24929870d4ca6150d380b60a3430c90d2aa831bf41f4553f84124902a9ec6dd2a7154ee3a6926c8f1701643c5553988fa0cfaa9bc117288154d624386dd1109543ea878884a9031bac37a873d290154ce0cf81629e173c2c3578efcaa630a7436e8346a2b705948ad552f8eda1062a01c2c1280542a623d90a8aa5b199426a552b8c1a4624773869f2006148c37f87b0aa53139c26a534d8ee64d32a93c09f22bd549637f8782aa472e7c5ce83a0aa4348b428f84b2aa3f283c3e78a28aa3b045c0684d51813e3542a8dc73d0d4954661b583a0a93b0dc4a4e551789a61592a8ad3271e41456e05d915aa93b52747cf55138d5a1994a88c7750cf53b9677283f6a69b1ab49a6550f868211ec16553f385824fcaa79c47b29e55436167950ba64e3cbaa84c73b0e7a2022a83c203020a07faa14c2c1285154163b695038f1a201aa77c6dd0c1a53bc77394ed16a1540633286af0cf553fe33286af0cf153f6167833ea9f70b8c44354ef8dba53baa7cc5d90cf947b68f6901a90bb21748b78806a9ef156c26a54f59fee1582a79c2c1068d53c630692aca9df18347ff86611dce017c3a683a129db0bdc3d186a4a9d70b2c19f51218ee64482a41d25502fa520a39bc7350e6e1a32a20c3712881482e00c920aa96352c4291534b82d64d2aa74d46929cf148437884f928e64d640b58376a9cb17f432f54e39dee4b0c774546d89ca5112938c5ab28d914ae2959270819b003c10280cca9c3169c9eb54df809e02647fc54dd87a243daa04c04f0132502490754db858e248aa6cc2cf264d535e10282b8a92711fc0b381fc886f02e4a4943ff886e0ffc42e54d58ee619eaa69c40f03f9534635886c11f91533e8418f2ea99b084c01154cb86a603caa64cdff264e37d2a59c4db2965531e89a83a0a98b0fbc18d54c387720e82a60c64d0dc152fe26c8fd6a97b1b3c3668fdc9ff300d47fc52e580b612c495f826b25c952ee27294148e971c242fa874aa9730a8412454b7879e1db420d54b58356025aa59c6650d2152c627c80eea95f05d47f054ad8a2605d49e354ab8122007407683b903f152a61b680f0a94f43842ce459b8e821cf42cd54a58ef619fa8f4cc6d23d11d2e1d082a10e96196aa04c03502765022a51c439060152868e98620a93f13e47f180eca93b008476f549b8cca526627084d4a92f04940eb54958c3212caa49c0bb0381188684680f501de0ef43105491882603c2a47c2130bad5236138824890fb21f4885548b8b463452a44c3cf07ed521e8748708a90b1e9c3b5548383a602b493f54818f12200a6e2c5551b8951fe3c686a6a8fb1044124547b8ab64c2a78dc3971e3551e605f802290ff21fc399547786a60d5c124547586e203caa39c033026202e40775471889e061c0ea4519853e0a3c1d042d385a20b4c4084119815e013408c851902010afe1e782bea8df05a40b0546d8a2a5112a35c105074151a609880b90229519e1b89358a677156c99d54658d7e1abc7b754638d7e1b0c7b854618d761b347ed52878aee4a1c258545f887e0c02a1fc66d287d21f618d817510f951760108242a8b706eca2cc2fd22f9515ea2b917d087611244025457888e10e440254518cd651448035143836a450c0b15455840a406aa29d08d00455146947830f231d513e1b88418a89b003c067544b85fa454e0dd809685430a4415046938cca4d0c8a98692a8931e342cc5447817e058a8a9c78d22a51e2e307878aa88b05f42ae858688db11b485b8802a88720fc4085441817605a476f52e59fc24b9495f543f85ae1a42a1ec43b091150ee0ba917ca87316e422b81d4a86f013c01a90a4a4b30bd404a843b06850906120925881ef006407b543586a60d5c125543385320db4122539f809e4e7aa18c173280205ba921c057248550be0da942d812e00740b1542b8e7a1d040d5859ca8530dc40b5847b0841427602c909ca84f027402d8fe1034a4272a12c73f0e82016c2595423813a0bd40d4808ea843136c26b8d5aa27304d489c541f89ae13646aa4d1d8b6a3472765c5a30b6a3b2aa0ed41901364afc17a82f11fc2013c01993f72272429409c82c327fa506e39f84b2a833026c95f82f51fc24ef402782a9054a12c425786fb02223fca919c2092465505e26c94158aba135219dc24525920cec1948092a82734b46af8d6524e715543369272a8070a64a0154118ab615547365245809e026c922540f86b20d540b0540d812206bc84e540b836a02441908096a8130a7c0385407817605a401c837101e94d4e2d69352a80b06ac04a540386d20912a00c0bb02c547569fe84b2a127424c8ea53ff80b612c29fec74102220e8294fc73f253d4fee0b5918503f14fe6818833ea7ef04c489c53f5820a05029f9c37104894e7e04d80929e9f027c7a7538f8f764e7a783c3ad1e0d4a76017929ca42f00e490b52a586264a928b3c6b122cd070e1d581c2a5b3170c9c751cd80664b6202ec05d2399173e24c85ce89ef125c27b535980664d629d8c3ab2761)) (q (ReplayFast.packedGroup 6 0x126400680110ee2203c03380c910560eb41b154c9a00e3c828f8c029024617d4a9d917d059e131c797850901961a56007901a8beb266c04d86250bea33cc6a9802d262e144c09285090b66159c06885530ada13443bd877323e2070a2fac99b0d2a386c5f08bdf00b64c5c25886112afa147c28d81290b66074c0ba8fe122fa0c9c17a832129920e842fb85f52b1f144484854c9859e5322abec99b1c364c5c2898e2309ca169c2aa957d1c561b742c2933929c21e34000876d08fa171c403557d8aaa448234ac02902460c2c03e86952afa15bc2d9850907ca074c2b3856d01a2032c213855b07e61dcc1d280af2b1b066c22f9581902e212aabec99b25b63e82872c175036a4394730557782ea06d48b98e608d2b1a5426685b3235d1a5602d84b10bfa048c33286950d220b3c8be953b82ea54c62d981d2a257169c7e2469580b612c430586110bfa4c5ca1281230cca026c354813f2a62147c28d85b303ae074c22681751fc2025c19382cf05ea0c8434a878d2a7655dc3798511225555de1d0874d0cc6200c1e685f70be642dc1be553b8b962662a98c05b0b66074c0ba8fe1012e0c842e38998a003016ca12903120021d348f3880905ea11248be550b870e479aa74d53b10114cce9e08ef4a19b05d486645f586de17d4122500192d20e8417a80969337026c4cd84bd096a344a4cdc4bd133612d4251809b2666026c6b186650136125480085d929364f4c33e855b1abe1dec6808ea30001400604d803b094214042d98683000249bc8008d20a9770ad430d8493048d50b605d816ea82702f407a526f853a17dc9f940f7807250cc123912301ee0844ac0926e933712d44cd84bd0136358425189b0a48b06d404b499ba48a12d424a809b097a358ca4d809b1a2633cc01685f7007a0a743409413269a156c6b38d010dba06d409f81250b66142493b856d02c605743b68173080a266aa0ec78d100150660da8596a7bb0f7c0b153bd8d5e1acc6b7539f858254c2922c09b248a12d425e8d20a66f176499b4327812e0c9c0485245897a12d404d92451ac54e4e1e78162a66726c46b052ab879e05d490f5245892a526c8f8c09b0cca4f042ad8d5f1a0206d4696913b84124c9c92082cf079e50b2812c1b502bd17062e086b709e5400669684e1092a19b426a95850ab60f3c64b8d009ddb06d40ae4cc7836a500264bc0bb28dd31c61e895849887156c8904c2b8eea55da60fc47d068925e64bb837513d11a0e3bd856c86531ca41be42c38a1225e204dd0010135093689d901a8137093416193bd1966509464b809b009e404c25b8cc685870934a128329183e4e7c1618c3686530ca404d804f202609343418329096e026c0279013049a4e7c1618c428d0712dc6154329849a5094640809b009e404c12684bb194d0b0e1679232849b013c1528329058609349de809b25be013c809858b89823ed2194c2c3049a026c9de92df1f4d0c7e9c980908587093425a809b009e404c9de84bb1f910936027824d054b00dc852424d849a0a9418f82c3283a013c04d832920263eac2608fa086530934152831f283a013c04d83292026162c34184c11d651a0e04d804f2026507419284c11cc90c962d683248b170934152831f06521394a0e8eaf1cc205f412682a5063e50747308f210cda45ca192c55d02fa139492a8011282e162c3419352854b0b0c019941d009e026ca119139064a408415291f129d10c7e12682c30136013c809831f18e212dc18f824d05860ca473684e1092a3cb433694f698e312d47df42c38136490c922838705850c7e19484bb0136013c809831f0ade026c0279013049a50749de8c710b5a00cc03a80730b8e0ad4ac38e5a98e313849388e6e8653093404d804f0652023c0198c70865300cc027809b05e20bd4812957d20410936027824d284600dc7a7431f896a3af2149c17520e50936126829301364b7c9ee84c1096a3bb2149c24d01364f74027831f0526026c96f82cf0982542a18fc4b5049b4f741268ef701364b7c25d8ee885274ccc047424d85260c7c1948037009e026c1264329859e026c96f84bb24663c8218fd3dd1f8d0a4e04d92df27ba013c149858d09823ba4355866509c217fc34882cf01250a4eac5958d0526013c04d80930d5e026c18f8329124d0a4e9ee958d054a4914a0c82930cca013c04d8fa31f7e1254a5d8e6f12d2023c16792aaab1b00dc027809b00e9562e2f093beab1300c4ac44ae7957e295c10e8ae6ab130d7c06455878212149aac2c20927d1560e1af8224ab030bd49664be797ce2f941d0424d849a023aaa6c0352a994fde37b8216957b1c1c37d8abca277081489d5025a7ee4092abfc16302ba059c87f557d826201ca408c86f06ba2042a85d2331e494aae7e3950b1ded2b2e565892685134aac14450578dea415aabdc3f313f155e61e18140829f053c0a9800f09a60af2abbc45707ed55d6ab880f6aa3b104407951978536448c122919706b65472ab9c0ad1d5955c614c828d074155be0bc9169a2d24bbaab6c3fd02c555ae1cd8389028109a6966826907410c261c48308aad30f448974309870e0c22ab3c0bb02ca0582897c4cd099e44baab2c3cf2801558e0b5847b040555860be8d8c97832ef45e08708aabf136c6f0555d859e463aaadc7770ad9556605d816501d9555e354934eaa93) (q (ReplayFast.packedGroup 6 0x2f061f892408677409c19d8c130e0a1c1c3798701230e53a425a8bc0a30f4f24609d1f1230e13740bc8c130105461e8f8817909ba020c01f918706ae0d6401193db00762dea8f8c4b5297647c4a5d84dd299254545c69253007e13741c8838f070a0e4c2db937d26861afc5d48fff2a4554ee1aa835902c5494e1aa835924a554561aa835927c2461aa64cba3230e05d4a6454bb89ba0d541ac8c13010605d4a5d94e980aa0a92a64c35506b2058c5fd54bb82c62fbaa37c20928a700c4ac1544f89862e8aa06cb83098a31029e4c4c316f1304e01f82a4981f13045e54bff82ea500219dd027176a0cec9e48bff0982303a5ffc0370552449c5ff944f281a304aa27d2c3096a300a893c35706a6449aa06c28318014f9614d954ca04f0cec813809b2793130c5bf50278676026c1ab8359204e016c011803b007a130c5bd8b810b7a04940e9817522fa0b3c17c8b8324662ea2813c4c3204d4cde36c860d095e4cce2c986a4a3e3130c5be51a589862e3282dc03b0045409e04d8f0b896a2e3270ac35706b2409a509c35706b200cc8134a09809e0a9245cc3a507da416c434462994260fc4504433b86760d962618b8486770a9402a84b5189d0a6638b875f10922114417883d06ca0f64062814902d909d607783bd01e905ee02d931709624234308937081ef016c98b936528a503269ef80c881b3003498540c99336026c06c80c913623e8a064c0f71336036404d8d53004e31ec63f80c906160a640008ea31cc249bc774934d02520f942d981d302ea05ec0bb833b012e00fc03383ad04ea385219dc2cf2a290a66332803b0ef619f42ec85b3051b42ac34140f79336036406486651f4203dc7d186ab1fea3ba499c8001234a39848f8926881ef00ec4cd8fa10d02149404d8d53004e199407b800124de3ba42aa85a70ace135428091a500264d3473085691f5202ec0b486dd01ea22e41ad8675044903de99c8fa081b303243328681013603645ca80f7053216cc19d8d610d560a347fa8d20851b0b04146433b81363a8c6809425172a156c01d805b262e12c428f8611269a4ba42b38d670eda140436e847d265a12842c7864710050a6607b86650d02026c6af84e500760a646b086ab0b8e0cec8d28d008677169c02d80bb02d2008c50d8493065e12cc0ba851327910a6601d809b00b64c5c25885130c16184419d8d0101763c2a07bc6650136000414c80f70c52358207bc09b01ee34043bd85b325d146d62d986828533026c99c8d5e851b0a349b28f9e851b016ca12828d05324cca800c0ad00453c2ea0680229def55a49b6433b8b4e5112125c0bb07be51ba06cc0c90cca00ec125833b200246d49a780011dee167c2e5847d1e16016c06c812903a605d47f0917d05e20bd4190867b0eda27d44ce80df01c2085caa0841881b30b0402d90a5284a19e44fa85d901b24fcca018211266749b41934ef78b663bdc785c32f02ea42fa77bd1b5269e00043328a1b12ca4f9478584c71ded4c962fc8a98a36b016c33286ab0b6639bc09492e903a61dec0ba80011fc245f419382cf06423cbc8c7901b2a8a3bda800c05b0cca02ec75181b52802008c00083cf040a490479786298d56429a19dc05b00764294a128665262e12c428f8611067618a42e585910b1e1b74818917d064e0bd41d0874d0cc64cdc401462981ee016c25893170a2600ec33286290dba19142d984a10a02400433d81290aa61f3c0eb5001a54639d2314c5b30c513c2e33c8aeb0662104454f821d162918a64b2812903a62bac0ba85f5864245f219dc05b0962184498b851f00764294a1286650d021aa4356833b0b9616442c7903122fa0c9c17a83a10e9a198c40185d923690cee35480f700b612c43058611262e146c28f803b214a509419d926f0bea16cc785812903a605d48be82cf264e3cd22fac47d099742dc996433b80020cec2d992eb1ce90cee02d84b10c224c5c28f90a5284a40c4996876d0cfa1764250903d0f3a53a42cc40f780b612c43058611262e147c01d90a5284a02ec0da940b00460c9c10b85f701ed092e064803b00b6199434085c70b6617d4314944f0d563fd4800833b0966124c01180ad0496391492a8ef484970b041b88f9f235a092a19dc5b30cca144ca5d833b1c8a4ccc77a84cb28890cee33282c106e24c9419d54bb8cca233499993e585822baa800c16f143623f419c89f28c53016c34080bb27c917d606485b30b8e00ec02d931709624234308860b004618a4a0685f48c53016c25886110c1600ec011940d00021a04a899557200218a2a06d26f042d17d62e3803b013605bc31088fd13e6143419085f4a003016c01d80230962182c3089317214a5094800838b072e0444a06917d0656085c937885d02c5513e7378fbf234b157492a84e523494cb640588070e9a1e941d0432f865e3f828f8c501280d4396160944e8c534ce47e240c9a7be0322197c32f22f917d6996917c819317d40648e250136131c67940c98bea266c340809b0192354c6b0802d00b6562c690803d0a17049428480cb015a4f92064c5f50cca266c34091f118fe31ec7d186ab1fea3ba401e934f00020b04a5d80c91f42142c872809701220c9c1978f21200e2bd43148a5aa1cb00a4091803f00ce18eca64450ba1ca55da064c0290246199493485a727825384282850b03ae) (ReplayFast.packedGroup 6 0x3dfe25a8f7ea50f05d40ae4ea79d4e3e6a92cc5e11249483e27384d5001a48aa849d15d258e424a851c6af29653e4e02a92869f23199427293e69f1f1254a4d4f7b89d205e48b94f47896a13047bf8ea7a5863e52463c8c71f253526027920f0132428a463c00124b23e3c6a495a71ef6015400088c71e8e136c809809f26fa3a9a7c7c0010d5e3e42463c001096a35247bd88c72b563e3a463cf910cca35247bd805500021aec18584db0d020b3433d94ff268617649a884b1095e41142af90b909aa530446355ab80aa0a8c2fb90b9113f227c9a84bd597aa4ffa7c9cf931f1f3e3cad4c4c100013e4e7c98d4925863decad3c4b5000149662608f8e8683464402b82f90db249641a04d499a920002ad2c7030bf5568e80182feab43116c43952f78cca4bdaacfc2d92169567638186ef0a21566e25691d39dce474a0fdc1fb03fe0f0c0a14d49898635225a5c59123a526ce4d98551169556667d692db1c39465600c9194ab2f249c49586751249565609a816b03f151f63c685848bff1aac2ff866509c21a425a7d47d048d2d0e5a1853f0a5a15145a752d38d36111c3d74b45a5a63eaa5a1cb430a66152c5a24b498032007403a401b803e006c03a4b43968614e45a4559396de40d45b8cb6f16e11ee63dc903516de564a3dcc7bf0f8e1ee459e4b718fa62dc25b7c7d70f862dbaac9c7bf0f6e2ce25b7c7cf16dd56463db87c11665560e1c987070a4555f62d59372aaef15548d755578d4e1a843d086e4aa9b0f3c962554185aa47b2a18d43102bd539e02a84b1235a01d2a65c2d708b60c6aa5dd54b036a450c02c945f0129513e33286b1214d4f160da8598a367170c8d953b7915e134c890538f8d76136c2795381809e025a981c2670baa187a925d1b90cf9473e0198f4ea397539c2934dbf8e4236fa80fc1f507864eda742c6512045055e0ab8e8516621f1c5af4e858f8a1f6c59f41578fae1f543df8b34820f041408380908217042c0ab80db2395333e3618872999b024c2228090998300d49258076991f1d841eb4c7589fa04340614c4580824f12616c7210ea5300e2608c02985319ac5c14c0398062f9c49c4c118a024242601cbe70676027c8b08c019e062fee25a8c8897cf00f414e912697cb0d541ac819f02ca056a5eac5fd287d2f3e019901e92770d541ac893a974711fc20c4945807e45e24a0c35706b24e0249cc391071e0e141c984c32a4523d66148cc5050631023c9c07d05aa52ec9618c3482971e4c0a58c5f11ea01f449c84c31746385474248f585aa31120a5c14b12723854a27414b86760d4c5e788f502962fec479835306aa24fc38086f302ce31d43c4894507de1ddc4a08487199d052e5e7835306aa23d449f839107261e4c03e893906ae0d64011806117ca30b4647804b092a1374041814b17a92f969f282c118ea0f446224bcf991e0cec04f84b9174523d63c98c8f0096125426e807d12720cec1c8835707260d541ac802300c230045e782c1188a30b4104802f002a020c0ba88d517f602c40a58be502d623d246ac35506b223525e7cc7512720e441c783850726300c5f3835f185a0a6c8938bce980724e419d835306b204d4a6580ed02ca14045fd855b0b5e159a600c79306761c04379835527ca30b46008c75123a0fc43c4892a9803012c24a8391071e0e141c9835506a611ec20b816b02ce2f9c5fd80b117ab4a746224bcf896e33023c9c793179d2ed62618b808f2724e41ab83590046016c504879317452dfeaa08b8d098a322249ecc5d098a2e1249dc1a302c524e601b944e922b0d541ac819f11ab059c0ad47e78b46473a3c9c4b9191d0cee1c8838f070a0e4c19d830b0f261f9c6088a0901562e8c48a90a5007a00ec61682ad17ce04f413d812311a924563f3879314122e8c02d84bd191d1f9e3c98a0906760c2c05586c70f261f9c02d92bf0962429416785fd063252cc48a8699126b249c01e82c6922b00f48c347e786760c2c05587e70d8e1e4c1aa8915180630745c69353098a320c64491430bee2fbc84885b71267156c994491586761b1c26b84b909e616dc5bf47e7896a1f9c3c9833b0616245405592bf2349245650487928fcf1e4c504833b0d8e0b3c18c827b264e2e0a3c9c793122a1f9c497c4b517791f9e26084c30fcd1e4e19d94bb0f25245619d879305aa311436384dd26fa30023f3cbcb25862de23c9c33b0616029c1a98391071e0bfc497891905920b1c1f582190f261aa436786c70d761b346088ccf199a33040e189390b7a24d43fe87e712661a94189864f12291e4e19d831b0f2624ec2db8c11176a4c0c600493b867624ec22d8931176924ee5ea893189ba13ca3c9c33b0616029c1c8838f05fe0d4c497891905920fac1638219126e4e2c18d938f0d020d54498842306321ed436b954d050a555c2db89350fd61fe43f9893d127224ec3ad8793276255a64178892aaaf2dfc25b80351c2a300aaa6ccc117964c0c620538f8dc21b8c31287b5038624e43f787e50ff224ec49e89350e2e4e3c1b154bba9760b5c16c8bb880db01b40358022aa8b13349be5541896e54561c8838f070a0e4c64484b91412548aa64c50310a952ee5e882d518914f2609488d497b712e45ed5253897230728f8cc35096e31028c3cba904f630ba813cc1d096e30a2587c3f307de2c3a609c4d30ad5))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c2c68be3063a293c1af844d083231ca58ed08920f90cde65b821b0e021bcc1aa835327ca0b0419b878500021dd43a28b1d16520fb459e5295892a138c94a549582962e525ded26b07220e3c1c283932a4609f45c047938db21e4c36b8bbca7d312f463e52f986aa0d642ad932117e92ef610d92f9177a315465b8bc527d2133c45753e9aa8230ea5dec365292a4fa425c8bbd09ba550461a53e996f22e3402593e8a9a33e6c5db54959ffe00fc26193e996f22e0c26e8874a5f343d497c8c7d279b12f45ca52f989863c2a967cc4f09722e123c9c793213b0a8c7cd4f4d978a0b5461d4793a5861b5c36c86a9006e1e4c62a8c7d187628248ef8bc48f27086c3c9804f21491e4e49784dd09e61e4c557c5bb1a851e4e25a8c1d186a1e4c993464380a601d231ec63d13c21904514463d8c8618f44ef45738ae63a6a4eecaaf143a277450d4aaf955e28bc3e88a28955f1f545574f4988720cac2484f43887a1ec250aca151436158c5154ccf8df214425b2c7ff0dc9034601680d094471f343dd8afe93b700d4891807492bf0e7484e49258c2212c23fbc7f7091d244648389090f6e2412486c7cd0f7628c231dc9db0c82288a316c6370c76277a2c0cb650c5915e64948639124915ce2d385a31d3115c62c08573122215c448645738ae615e44af4a338f8228ca50fca1d143e1edc5104b6780be5252557c7cd145527763e589dc955b13a44adc66529f516064b5895b0b02243a555cd4d199e0002513c73b0e7a20024eeca2f0faa287a31fcaaf155a18c43218aaa8c67289c31989dd0c56277a319c63f0c65289e4f08a290c5e289a5b2c6310c862772557caad16d218d4557462d93c218d451340e181c205ca313c6270c5a2d8c31e8b648c5b18c43168b668c4f189c31b863916d13a5631d862715552a9632086370c5a2a92130c77b2495023e02c82f1011d03964f989f90ac627ba06ac0e501a90976130825c88671d8441e9079191e0b5c2194e05805236be284929898974f340008c4b2b5a130425a8f491e8600dc02a92c3233253042584c4b989656a47a44c4b80023d346258e951b5e56b46a682cd1c0a249c2e192f89e9b56b415180352332551a702c2cd159536be6d788c718963a54ad690f325b638126d7c0552b4e3d0a69ac3c9259d312e6258000989b15549bb4c4ba7d236bc2db8c4d189634d2626d4d127d236bc2db84b91e8643d47a64c4bab5a3134625803711fe3d366a693431e9953467a494d1098a34d2a68d3e91b5e56b47cc84b71e854fa6a6895af09ba12d47a193e926f943168e48075078e43140a055b5a50e47ea342c1850aaa13742db80870d0a4df2ad6d5ad1b5e4f3400084dd0b5e13cc26084b51e924fa47a155ad800256b4aa355b3a7a656c633994e0ab5b4f34000804f2b5a136c7a68fff2b5f13047a455ada79a000404c8e9526fa4fa47a486bf1a994fa696193e8a79b4f3469a51478ab6451c97455918b6256363b992e8a1db1dcc876555d836a45f2aa3c4b51e8553462618d34a7d34fa46a6538d89ba4bb281ac013203523fe027915d00e601d46668107271923e611a90348e1f241447c88ff0e1e18e439948f9920a126c2a288f884bb09740115469aaba1a8aa32c4db0d664df242dc7a5088a1662388c7111116216c43c42278056019a110c227000a088281fc6ed207d518e2e98216962f2c5c1f68b32a8c3164480454278056551a512c9b50689218e51287328957423401184ab0226149a302c6d510ce218c43d86050dce1cca8f2d4012aaa45c27bac1a7035a14627b8c6a30d3e09ac30f4f6582ea3eba7adc19f21ad350e7b28d43096a3d6c7b88f749a873d942618d429eef109cac64f718b5e13049a18f7125863dda834c2fd012d417e06b8076944b289436a48838ebe1df444183d8a06b0eec9d7446786a60eec1d04463888e47921bfc46706fe118a51fca3f15fe16045714ae58e2241a44454a6588be417c4454a43884a108c5324a3d8ade426a51dca3b15be28f42c08af094772b9451d857114852b962b9857915c92dbe3dc903516de2cea9f4c6c70d5e3d329f3c3890736051299ec05b257e52d405552df806e49de02a8076a4d709ec142858c8f731e343dc478b8f865642148c2910f15498636394d0a4b71b1ca3051678d8e519289cc6c728c504660c081189d9716dc7654d8585823612893d425284d426627491669d4b02ec7524f9b807a449a647c42f191d3e6650492de9f2b0144a344f7f813244e25a5c111169532ae086926a98130cec604421b829632aa018c03104353d2e0b58f9887a70d341e94f47a45a426278fd4772679000e00192609d57006493b4d4d9a9a0002753c27b004e406400580669cbf496c0334e198b5e46ba6e1c0370bee0a8c250824524f642e26a6d3e70986353475585b71efe015401b8ea71e96026c6e184dd1e8e55bc7cd8e5f09823e5415490b9022e074c0ba8f1f1c3205cc016923a9e3f015405d940100460f3c10293e91e3d3a9e2618d4d1efe3a9c26d95af1f353a9e9f38eab098635347bf937d09821aec75354b3833e02747f053e7a7ce3dfc02a94b3118e168c2aa84d9235e3864879809f1e963d1cad655afa58613047ca55ad9f361aec27954b39efe130c6a680550b5e48446e184dd09e613047ca92c31f361aec7a5949b813e404a9f3c4c31a99) (ReplayFast.packedGroup 6 0x215c2f44793866e1d4437086e3039a070c7cd91870986052c33284db06761aa433d876d2686167c78593ff0bfa192c34690a30f1a0b3c402917d03c64afa3a8c1cd03861d443c98b948ea31d4419b8cb1039a086c33284e905b2221c61d4793850a09ec6528f9b1845158e2d7938e88c30d4c1ac8bce86030d541a9847f083507a62d79342839b0cdc62a86e3039a318c978814a839b315419d8c4b08fe07340b3816b17da2f640eec55b1c3107366318c5502960d541a981e883870cdc354835506a61e4c3da81c318c6315419d814b039a312c23f81dd03d3106c3b6950083bb312c0a58665067607245b9834902ce05ac5f68bd90ab619e48cd867b28f61c4c3af8499092e22fc437884706fd073619b81c318aa052c37086250f261c0437983eb0f121dec0ee41c38f260cdc35481cd0dc218940e181e907d60c0410c82cd08c1077649e898903ba2a22230c35506a6294452783ed07e2294c4c481dc860310bc0a58665029619ec49c831c83d30c040f4842f05ae3e6c60b442f9f3630ba0f4c33b060210bc23f81e90432052c1aa8353058e54bc33d442f98ee0b5c6194301885e0c047cd8c1a860310bc19d81c90f6a0e441c7847f06020d541a98a67149a290c53183a5082a118453488490e2e20bc1b1442f87220e3c10c8301058e29320f4c3170295070e312814b066e07a40e183178cd6199462441e986a607a44eb87fb03ba0c5c1f889d283870d544ea814b03861aa434441c38ac60cec3d987f50c4a1ed41aa83530fbe27841d5888b038621e441687ed14a62a2420d842e8fdb0cdc23f87ed18ee21dc559842f14c121de8f58c8e8feb18943da884110f6222c4f087df8ff61fe42d78a848f670d4c4e94563867607243da833706aa0d4c226856314d6108c3d98a7508361d7c63b87df07ae20fc448884708c2411c53987e50ff229dc53785a927511f7e1c8838f06a60b5c1808a628f67108c3da87f30fbe1fbc5378a7714e60ec4230884520f216a49ce4563889a0cec0e4814b0f6a1aa41d2831708461184424882f0ac61a263b6867a8ac70d541a9841b13c6273c217c71706c60864162431786aa27520e6c3370d5232c410d8665039a19ea0f4c35506a6274c1f689d4839b07a4226833719621e4c354835506a61db449c80010836073418b8c09070a0e4c9b08bc514122e540a280ab27910c5e3798707211205ac5ef850925b62a3c2e18c9e839b07a419b86e1043610bc380838f066e1e4c2cf844d0eda20143d9835506a624e4000841b0de60e143838393062e158c8448141039a164c4db456392720004226835506a61db420d831717be167c4028359151a164c0b18bf50162158c0168a950a9e032a0e6c385072630240a081cf039a25fa217c33719621e4c3f2864b085e1a2218bc16b062d1a26332855f0ac623045488a970d121352217c44d06aa0d4c3b689390002106c379870721120c5e2d98c0883d30cdc37087930de60e14383839306aa0d4c0f480010fea1db418b87fb0ff2106c542853f0a9a2a0458e898a862f18943fa80010f6a1aa4379870706aa0d4c2178a6d14f22a1c1d5888b15ca21dc062831715161fac54285630a222a0218bc433062d10be3da835308fe1fb43ff8c09085e293c20689d2885f0d542178a5d081a2782217c88b10ee41e42178a51081a2752217c987081a29842178a56930f27644f2842f8b4e10bc9d347f58002261c3fa8a5f081a278a4c3c00114a62a2420a89d683d31e4c0f4898713131fec3f78a88930f1e4c19b86e103d20fac31287010de607743c48a8883bb0fac3da838f070a0d541a987ed0fea1ffc2448ab314fe29d45588aa31116278c43b81dd20f24e6451a41e987d60e3c1c28a590ff61ffc244835506a626245378a7313a6153c0f4898693130fc453d8a7d13aa07a42a7898894b30d541a98a6d07e229e249ec35506a643c449cc35506a60fbc1f98a6a8f270cdc371475194122f1219bc79314b20cdc6078bc4866f0cdc49c8b7f0ea2477c63e4751866e1aa43c98751127224f45bfc14b16531374aa0493d994a0b5485a8c23006a385249ccc3b0f2613046204751866e29643c986a90ea2052ca4a8ca51e9a42823a8c33714b21e4c3548751194a3d348508b948ea31e4c52c83370ea22f2c26e8be28ea31aa43c98337070a0e4418582b3098a2ca45bf43378f260cdc3a8893d18a91d4619b87930d521b6c10d8751180624e4335940c927324e43bac4c51fea2e023a8cca5187632dc3358ff50eea19ea19bc79318e653a410d8793066e19ac8f88c3a866f1e4c1c286f30db61d4410d86a9191232947fa83371845322660190271fea53546644c7398aa3174a7484b7189d2f8eaa08c4096ff401c5c14b298bb20e441c783850726548c2f08b9d170129665048a5904361e4c5948b7f18ba30c49679293128200f460c4b7f86761e4c17c809d257e2dfa5dec4c5096e2e32594ca5904361e4c3548ca51876315433586db1fea19ec65b877598461dd401e80010cf20b042ec943494b31e4c354821b14121c143798b2914b217ec01e8941177a2e3425b8b94977b12fc2628c7c94b32ca41c2839106160acc52c8b9d807a51da52cc38507220c2c1598bbd058e29642f08c23098a2e02594c38507220c2c159835506a62e746528c410cd619ec3b684b91912250401e803b177a)) (q (ReplayFast.packedGroup 6 0xb3c9938c4086030cec04e92bf2a29056e01e89412a2901160348be7054a001c04580451702056c92942ad833e46020adcbe7067602740a5805b257e464425882cf185e05362fe90a2808b01a4152800701160cec0a5832302b6027402282ad00b64afc8c884b1059e0c0418b85fd09b61abc348404589ae12540a5833b008a4a3418b94f6808b011425c8b82808b135c24a814b041219ac920941709aa2e6c0a6804525390ab6034833b013a07240a5806506920d4c5ba8c35041219ac9939241059e10ac1e883d5280a319c641847b282e0d144518499092e228413883a508ba406442485e310a9056e19d809d02962df45f59327059e4afc25c8bee811732945f38c2318762e5419b815b013a30240458bf5222a327c5f38c23066e086c156809d181201942be9121196232dc3d086a50c1a4fa2045c38f193e086c2be866b196213c40458fff098913c61c78c9f22fa13169e98c7c871f0d541ac932082b72f9c611833702b62e5219bc2cf05f248cc658415ba57e4fa2003c069054a001c19b838f172a2f146528be70436308c49d8c9f0e021bcc1aa835306b231140ba815b11aa0594000878917be1dec262438f89860e3a262c35f05962b0a25bc5550b4615a21c7c14b12760d541a98b9b0aaa168c8768569175e1db43bd84871712059c20d433780d20a94003833700d20e3c23d835506a612dc3b6841b02d6130c5be81dd16f512de2618b7d085f16bc974438f8296130c5be8b8906cb156c3bd90e286af07b459c4337800e2e545fa8ca517ce1c04379821b066e00043c4877b06ae11341fb83d118750d5e000835506a60b2c55d43378ab60d541a9835908f602045ef803b02d6106c07a876d219d02060588e04800f0cec5ca8bc5194a0cdc604833b17ea05e402080650ab6488c63e90fd0102001c64f821b059e13a48908cb129e232da19bc33b178a2e540208065071e0e4ca9d8175038a02048fd8083059e31f42748cb12312183499942a5854a01a2196c17911d50a961968c0305490cb6152814b0d7e1314614877486470d541ac9532855b4be42aa8c9e854b131c5ca4069854a01a47f682ac80d301a460c870507220c8c84e861e86470c8c3068c72864701a460c80350e0a0e4470a8622855b313c62a82ad096e3172156c069213a3062034c06904320b1a152cb85098631520e6c7b92b262d02034c06918ba317c2f082190de61c142fd806518aa1afc579406998be31540328353005e07342ec806904e208743318ac109e21b0c33a8ae71a861fc4561406998be315401781cd043201a4a808c63186219ac993904b059e1b0c6a1836500ca4b0c62786a327a61e8462d40698bb201941c883850eda19d4acb8a5b055a01a415241cd867630c4104866b044a490433e8679039a1b0c6a141cd86aa0d4c3b683f11746312a032c21b00ca0d5c04d855f0df64694032842f0dba1bcc380833707d61e140e683570afa0d541a992bf065a0c8c55d43378df607342af84db00ca0d5c2be86a9066e319c95f93ff059e30cc2fe936e866f1bec03281cd06ae10bc2be855f09b60cec1c78701066e1b743d7866508f6245432b8323257e501464c8bef19061e3c2ae88ab09a91bee25a855f80ca0d5c0e6855f00ca0d5c21786dd039a15f433283370d524d3c000847b122a195c5fa8323257e501463e8525193e1254a0a46578e021bcc1aa83530f061062217c357039a0194217857d813a157e0648c08885f0d5c19b842f0676157ca8a833706ae10bc19d855f00ca0d5c04d8bbc8abf0e4c02d8df3157910be1ab83370df6329421793ff18f910be0328357013612fc5ca4357839a0d5c5e284e90436256c61d435786ae0194217855f17ce2ed22afc42f06ae07340a5866500ca1aa40a58c030eea1632217c357039a052c33283370d5208643ba842f11ea2f2a217c1cd02960d5c9a186a90cca19ec03283370e021bcc1c783850dba1ebc3a9842f09862eba217c7cd0f76288c19c897486af073403286a906ae53a4497814b0cca19ec1419343186a157c7c74357806e052c6019501268638542af8f8f1839073603283370e0a1bcc658833b02960d5c5d4809f039a300c1548333185e33142fd925886af0cdc2618cb0860302744a092bf189200f41679327185d073619b8cb100ca0cec04f803700ea12d402a8c9481b30b1c48c4065866e019418081cd01b10c0632686fa81b3036462a83371962019413886a926c22f120e6c0d927fe31f450493cc81b3019419b86a907220e1419d814b0dc61b84a6086530cae036415681cd06ae4ffc1808ba916f62e345f2849528f62df2180c03d286a2f6c164833702960c5c19d86a902d61a24180435789862ea42178b84839b03141c88065070a1aa419b86e30dc2194c32b80d9055a1bcc383958e8387105410140d98de61c1c06c80c50a224d4206cc14b01b219943da82a30c4a0d5c1a98359006e42940368069058e235c48d89290752429c57240d98386318a032c3370d5207343a886e30f6a019406c81c39412052c5e884dd2a82312206cca0902960d24a7f95010bb2070c0438bb723d62ee2043c4db0cca1cdc16c90991f0a021c18d938b0eb610a406c857d008e4cfa0e1c03528ed019619b87510dc207340e1879300ca2ea4217cb7902964a245c1406584f610bc13d80651f0a53422e6c5cd10c2) (q (ReplayFast.packedGroup 6 0x2aa482e863e915722ac405475f874a1d7a406c3f310191fa63d186a28e1b1c343f44a6f8f3a200a536c515279529ae9178d228fd30ec439990632751123621e83c50fd21232534c38b22250dee9cb816b06f5203638b84b9101a1df2533c169037d2996636866294c70c444c54a6194be3d7c9308fc694bf496c8b38f6c94bb297416c82d71b4d29766d982e31e1d1d7e1f993b485670e2c1cd82b2863f0c7c04944a7894e3e8a1ebc75f08460fbc1eb47498e921c22510d0630e651fd61c987f484771b3c11d43238db60c8a505c3a920dd064e2138192854b125415247e18f8e1f824f2c4df24e117be2f7920485230bec14846938d5e1a4a14cc3f1053125e6a84932c9273169c0e94885826e52aa35cc6b92995016602c91068feb0e2ca9047e18d522dc22e0c4db0b8103260e480c88e4b1ceca4046df831e1bea320c40522dd18a60f985ca83c7024c0f1809689730e9425c461789c655020a7c3d1029d110e08b8860887f190480c43b58ab63e3a1bec72f06f90d661d28a64866716dc498428b801e087a12fc3b505150126007800b009108fe81093f8845f08bc11f802284771b0c35b8f7283eb18a41f683f31415078609a8133022e00dc00e861703d607cc0f081f50b8601d412f823b094213ec0a3959d260e144439080c302be110c1ed843f0b3a0d543928fe70d4628848af833310ee21cc4f6957b12f108ee01b801d00ea08ec8338359018631d437887030b3a1f843d6844308361b7c392c2a905460b3447746df8bb201d42fd86df22be08e44f58d4d18961c9436089f486b30e641ac815f01820f8422183db117a0b2c3c3887710e61ebe4f4957b13d91da625a8f548e4b35346258f871f2d185e00e8135006e185c0d692d9220616642cb843d0886111c6558c7509fa294c258815f0f0e079c03a94e709425674288872f1fce1fd444282c915762b2c0004617a18e0d6400e8135027600dc7fb8f4f127229740f381df03e2165c6558c7509fa12c402f861102be185c3708769209e1ebc39284a127221c9c405472593ca1c944054a5da18e0d6400e8135026604ec01b8075066e3d1c28c8cab25c2030c378870309f617ec2504939a18e0d6409d85990b2a077c49c8caa84bf0d6400e8133027600dc0f980751fe6097c2ce8fed1955296627d851084bf04cc1ac813b006e00740f980751fe6170c09a873d0b1e3fdc7a783370a32097caab8a590f5e40fc2504a598b2e16742e181470f5d294e0b38a518346057a527d16f278901260bc8048927b24f482e869e8f8b293c3e28af10f7e2bb23e2c7c50faa2bfa527caf715f61f045754a4d959229441898ac49487124c8f082488c6b3a54553863516c528d602a826d0c3d28c617b90bc90eb139c43a4a238d624d82510d2b50dca1a8a4f2c71f212e1d524f1d517115d278621c832b03e243ba2a7c7670f1115062a085430a9e2b7243fc5af1d310a2e43f828a93b30144a3c49d5821204142ce44c5878610e426283a1021216724e9c43b0872025210ec3a5043a12e20a1c3c7250201b40a148f9882623e24c5c42508bd26268a48096930f0f143a9497f83e240324adc73f04d60e820dec1bd287924f634f826b0d4524ee335903509a924e602a8075021e3d1a497d303004523d62128253075a4922373c6c70ee616d447a45eb8b72556a2f3c5e70dce17aa43cc6650cd63ca243bc87910ed246616b901706322456102948c91eb432c97648ed8982340a46acb5716b21f3c59748c18e1222fe1ee841a91571a5c40248a38e821cfc25648a18bae007c258488b96be2d843e78b3490f321e456a87b715a521e63e187bd15f921de5808ad70f9e2bfa430d51d01dd215e1d58ae486f31ca41bc4849872a0e1c15947f58c9a3f9a3f8c5550ac91fb61f4841a8fbf1b64154809f20160cda3e6c66509ba53ea3ddc5a309e51ece04c8f988f271034246478f89823b323c2c6cd1d99186630c8a310f92287230cc7c30fb2288202fc05f0c3212c2383c5af25d91bee3838cfb1c761e1471e8e3f0b5e4d0c25a86fa8f0b130471d4775a50205023a8c11701a11cde33590a68e4711f44014707898638ea37dce3925863902348c0bf2ae9195e17c82910db20a748c88095068a005c00f95428afb23b4481831311ed157e1a58427200a12e2278c7dd25611316222946a89731c5c1f9836288bb1c8463c4385806e097485c4193839603ec0c9437b8e460efc1bd411382263d121aac4f901cd0d4e1549198869303bc079837102dd0cde19b805300a247a219bc07300ea0a5c7fb4323890e46ca18bc555060316842b442a58cda52620adc0b124a1052e33284e909a9022e14e8244800f01a40038045808a022c19d94e9111e3002045c0450136052c5fa808b1875052e5e2803706aa385463e8bff23f5022e01b8e1501362f142ad8c7d092a138c26a866b043501160a58045194a1bcc1c287550e0a0e44a74861f00ca1c14379863f0c4e0a6c2fd40458116052c1548bdf01362f1401b838507260d541ac809f1812050496f807718fa00fc8fd92290089022e10d814b17ce308c1548385072601e40a08c3b29b2022a0a5c09b0676052c60194e91e062fec04582cf02b619ac1529301176d0a96993814a82b712d461a408b8552027c032950e808b4f845fa4007854a01a4003808b029601140ad858d0602) (ReplayFast.packedGroup 6 0x457434c91d49623267457b853d15c12c3e09a927692b3256458b8b2492b325641f983f1163d256658683ef16211efe4a989550f7e25621f6cb0f16360fb45934b6f889211143514b5b8e4e415259fc7a10b8620223f0c15716b62d5c3e18b2e80bb06c402e41cd8f7207345b787e10f962cfa81ad31d26b243aa813d3fd245a12ba68ec5b71a3940762db948aa01b082416a91dca017017c6395005923a0fb448f4ff39ebe131c69c4f9d82d64072647c777191d3e6e02d92bf23fe02aa7a2c05b23253c2e3bb943908ae05d49c983f69e0713046704ed989b2161428991889d73130c69b4eb79aaa4fbc6ae4eb580824892641c5b70d9e320a759c5c70a8e14b40eb8585089a540a702d2c31c093ac62d98e97a46e4a8a74ac35f0a122d7a745c4c11b2d3a06019908a98df00cc637443f841224c431b843e9c832fb418a4e3fa4d206142a38938821f00cc0878f949c7b13047924e3ba40626da145c35f051538e68228e31a5be0abc1c585228fcf1f9c7a94e1589823eaa702d1c92352017c8074dc3805e14246e14df789b213746e44a2585ee1e8c2388a24825f00e41b8816b025e3b626f9c507299137be96d8f2c9b870d7ca26945284bb0974157428b8516033a5c2c5151709368e017802d1be928463ea8a109b2712d466246df830a1b7a3b7c5b90ede15a264cc4b519313446089852699f7067c5444cc9835a440a662c4bd1a59326625e8d38992b12ec7af4c8f8b624ba2644c4bd1ac1320e22d831b24ce075263cc41529a531cead186a0954b12d425d8dd48c6b2a9431a4281850231cc6b04c77807203cca168bb898e70a0469c827d1a410a069358f5f05023b72633c39520ba400a631cbcb1ed9317e35f86af1c61317605d830b000e00f41608371186653342f892c898b709a44c449db8bee276a61ac29b1869312609a8c4898ab171c47e4c4f8b6e3002624c07716e6448c1648c4186e205ac76f4be38a2636fc5f14ab18bee2ac261ac09f215130ce1259087280d186630c8a0c90e304d4a2045df8f4e21c21a7c7790bbe19da1a6c34f0699091ea4d801f048e01ea1efc16707be057a618c019261d30be283850310dd30a6693809b1b45308e4da9296983b11248344c1b813a430260cc5c32661305e2e28964981f3fdc8284c05a39a28da601c17522e530063bd868317b2492a5fdc1d7022e348a153c295054e2af2444c6d911112fd610582248fbf1b641858007055200dcaa887de91130be456291f88efb013c04c877c90bf1dec60990a68efb333419b46f98e5e1442061c037009e3d6c86b8099141235244f381a522ba01cc03a86f70df2030c10b806c8ec7536487d45e584120adc8c7876309a619bc2b485670e2a141442a88531112217c3be85e528dd2fbe289947c97db09c4189936b00ed2fae3678f9c97cf0f3c9204be5879e487a54ac6cf15290656057819497c753942544bdfa2f22e125edc5b525d92f662ec8a7a970b12a42c285fd17092f463d686a2979f1e7484b4bcb8d7e1acc7b94bc18b6e207a5dec04b23e52ee6a548df6976f1eb40d6859c833b06748ad4bb58ef621ca5d7c6db25592e8e4ea8d2297370b246e140259d46331c0da8024971b044c7ca4211809e0842066c00501992e2610282be970b1e343524b83858e2baa5c0c64f200631b25a0cb411a86115c6254b7f8d864df25bec50d0496425a18fc04f063d2dee0079452869b0d3415e4b7985ae406a5bac405067d2dce00c928496e3134c15c4b6386be03425afc12501a12d0622995a0903f130440f4b358d862a562dd8930903f130c25a8d11166a3acc04d8d9309ba3ad42d78a951d6e1b645af86c31d72207c6f792db235e3ac42698e8b1682221a40fc4b51d6a3acc2d784c31a222cd45af86c31d722a5475b86d90552301419d881f1d0217dc579926f16c32d841908ab1a246370a40fc0c5096a3ad475985af0986344459a809b16be1b0c75c8a951d6e1b641548d930616301419d8ab116c21764745802f0cd608248c782db0cfa406411287790ef6207a5b0d3510cba14342878609290d2d7e25a8b350986344404d89311b252a5625a84c31a222cd404d8a951b252d0616790fa966b130c25a8d11006e3a5c75a86c70b5e4bb4596c4cd099e368258ec2c12a9d2c0616095388653241c19488f295ff0f3c57f4247855200dc2fb824726a20924160927a95ff058c37d4afd8e7e1cec32f48c18d4602342cc47fba8c6044a108c037054601dc2fb935101c615dc06b850f0a1a04c407482110426091431182c90cba197c371873b0ff61fbc46083a095e700dc2fb82a31ff24f8c9a8801b262603a41de877495cf1e842e34ae5aada057256bc6bf1fe92b562e5859695a70b3c85e47858d8e1e1232bc5f70cad2b262ad82a4958b1cfca8d4ac3a47a16723f1c43d0fc64ac2560c7a112792af6936898895671b1c35d8ed295630b3c9938e8a954f19f45e08224952f05d40da92dd0df52a563e68e8a9523028c4774a8f848e0914109872f0e112a2e05d905a88c71a742314a8982ca4ee2223c34f06a20052182c4470d3a0c12209c413275d1926131864920b92a1e2608d68950b1cac8964a81a7fe182c0bd4a7f8b8e259253ec4f3099a159a53dc50126a129e62d08fa094ef077c9fa4a7594ea2cc42998b2c94eb152c29c8b2a84db099c136802294e7)))) (q (q (ReplayFast.packedGroup 6 0x24d4316494982061b1c4a48a398b8e16bc59d4949820600dc3168919ab562a02316c6c7103e2f041fdcb2d26f9095e358866505b213a412b43d7a5d6042e29f856a820718b47e2810302163f0c7e086651eba1ac41eb8d5f0cf61db407e8dd307f63bd401e84bd1f424c5c9ff84ab040a405c79643fb993e09ec18c82cf097a3e8402d93ff0c2245f49ab81a503520d421ebcfc11eba1ac48278211a9be0264837410b9f823d74316906721ea030c8a741039f823d7431681030216374c05380fd22da288c6af8fa104e246a2085cfc11eba513c0008f870bb21ac40858ef5007a084405589271206104448c8f2c842300f43408f5d193e56ac151804f042201dc8488e23022e3cb428080cd202d042e7ae92f70ef21dc4a2780011f0e176433286b10d02327465091eb0bba042c6af80ab04f64e1c49388a912060c6420282cf12924afc1eb85251082471426a410b9d7600dc25085010b8e042c2d98aea82173aec64e8ca10b8e16cc88c8a1b0aae10342028855165e2c8c42083d682073d7475d862d1f8a3f0c08188c708a6042c05383fb15e60f946af43fb814e3d7475d88c708a63f043bd83f7079e0fec77a82cd06be27c48028e23017628e40b1410b9eba231c7e0810b0e6e3cb2081cfc31eba3f043168fc50206042c833cdd31e5a185c7d0900b8c1a402a54ec6171e59042e87a8fa102163bd488e85f7007a3aec151804f2122171c28085b30ada2fb433a8a9c821743d47d0802f223a3aec01b804f1e5a19aca28918f0bb20b3c25090e9012e05d4350860920cd040e7e18fc10c5a3f14081810b014e41ba085cfc10206042c055906f858e249a833cca3193e421c71185b326e5042e02780371dea3f0479682c70cd6401c8c789f50bb20b3c2508097021631ac35041039eba00f42fb81031ba6029c57989031abe010479691db05aa081418c810584e22d3a081cf5d21ea3e84796904b0eda447414885f7007a3aec6518c9f0546013c03b8663094244d42e3874d0a0216cc86e83a122322bac50d8641020a040c0b19410a0c74d9425547138cd6412c16a94c522e918b63898fc10cca3d747df86c12b163bd431690a7118d413e6e984e92a823cb2316cfbf1eba4efc2ec8f2d007a1b0416b8b79063208141388b4f0c591c4e389904f1f81416ea5290ad10bd4156a528bd910bd414636090a709a616cc277504f8eda3d747df86c120963cb2389cfc31f7e3f143898fc1118e1dec7ae86c122791c4e7e08f5d1f7e1c4c80ad0151de91c4e389859f1f823d747df86c10b8e3cb48238d5f097e42847d082cf05aa374c02d9356a08f328c5058dd30c2e55047d084cd00aa46bc2578e23211a409e09a8c408e273f047ae8fbf0d82409c389847f100e1e6c3d18f2d208e357c25f90a11f420b3c16a8dd322fa4afc02d8f9b02ea076c73683e925de107420d80ad045d411e01e8ca3193e282c8238dd30c2e3e82823c8070f46202c81b83688e273efc7e08f5d1d7608643608c9d19423cb4803904b0e26176c3b885b314362bac2d983eb081a10142088b2f16462c5422784b9105620f440793ab0a064a8a80ac5e12029409e7e08fbf1dea17847ae901584fa42147964f4d8b8a1f1276fc2d7063517d62fa8fe09677029c4b24937860624da508c7770ad11f863188af68f93150450847c18a8e26ca0abc1570fc21f043ec87c916d91f063f0815716761f0459b4ecb82ce057a6fbd09b0b8a1f82631c16b026a52725e8c2fd17a11dbe2ac876e9797459c6314a738c4a29ca54bc1ab152d14a600c852890db408c4364b5b8e7a2d6a4edc2a313b52ac61518ab08187537c0614a858d9a2f2a4afc74115091c363e1870c87230e444af4a279e9a001a505d437281123d636d94ec8e37135c6fb46938e36282a043c6b1010d18ae26d869286a3289c884434980720d2205bc351016d18163158604861b0c3447a455f874a157a1c2c0530709257e1cd895e9d5f4b6c70d4b5d9bee3e842738dc683d707bc0f5807883f307e480a81fe967b05bc4f54b39853e28dc94146f99862037437c4b27903e3aba592c1ab294d28766188ede8fcf1f9c7a8452989fa044c29447c780b61f1a508d31b133128365068ecb0b4a16e475d49578dbe55846ca436980aa2c6c02f8ff700ed04ee14f836908ee04ec1e64955836a2b924a9c1130e8d1f2e4a987cb0fa61f5c4b947cb92aa1f2c4ab486d90da40a412247d58fa21f52506cecb22563b0a3edca0d0fb628a43ec8a0e8fb71f6c5084a0d943a286c3eb8a0c9643067c0ae4b17888251622b9c5b70ae525c64b689710f6e25ba589cb3f1012560c3d18ff695df27ac0004ae790162b9c4014ac79256246c1f8891c92eb0064a2e47c78122333458b47bf8f7e2b1c3eb87c712e92b1e4b687c312e1254e4b7896d0f9e254a2f3c86710b2179a1f6c3ed16422c4c1f88b388c77017c813462d8c5a18ea503cc750045280e2cf81fc93fb068481347d58faa1f6c59e49d796de51624e8c9d106220c3c4eb49d193a20c4c4fe4a01a2de4e841f148d591aa28045ae87d7166528063e987d10f962cc20fac1f51402281c1f78a02957f15444944a3395de2bb43e78ace943f2bbc55f83f1158d243650f890d146628ba58fc0212691222e01c80bb2356456a0d9c1b320d11e2e445878b16ba1ef45984b1b8e82506a58bc065257e) (ReplayFast.packedGroup 6 0x40c21c83bf097a3ba453c855509de00040b584450bb247f4254c03b0941111613d82211d4e0d6c08b91fd01e10efe6a983bf27a510e600d8103087212f47574439a5b633ca1dfc66b19890c46aa08d2c821f006c08180ab021e0c442fb85c70b5625944b0867527ad0c46081801b021e02ac2d385c729b507160df8957121d043e68980eb897a2c9a028ca0d12c9006e02885f70546006c01b810301d6537c96d8c491afe22b46ff40eb8bee4d4428082a3173a56ac01b80eb15e6029c02780770e4204c42aa92db223237c2028c01b0d62040c02892c31df6043c3d981159bb2139c0e2410f8d624b0c760810f220a3762087c5ab00aa00dc98b93ff095608142aa856917da19d480c4051821e045402881350206006c29a80c31b6a3abc26f851520de012c042830f058e2952087c1030036045429a80c3088a014409981350ae21dd475740518206006c08a8535018611142b8810f006e01dc0288053007e36d418890670a2a0efc69182c714aa0c3c1898ab508722b321dfc077007e137c25485fd0cc21d341df8ddb2ab247cc73a4311818615c46da84451d5e137c28a906f095202142fe8311061e198432e8a830be611cc4c34571958a2f249538c80888b2f1463e8a271ff5043e08181151b6a006c29a8571021e31b432a844508921a9432786490c1226dc9a8908721d2171232acc6d170226dc2e287a3058e28fc29c8551132d043e14b80c3021e3e540f286548ae30454081801b0a6a15c4757477589be31b4837851500963fec25482cf0bfa1a943d1904e8ae3030c83784e70a2a012c7fd9209095114d635885250a6a04d483e45358d6200dc0398dd9038b55047994073809e02640394115822a561c2e381c5014e0b1c490853312450716081801b022a03ac0e295512b0e00dc504804f0a6a1c842b883130eea171c0a083c3079629d2390d5510cba4d44331860f0e420f2ca6387528ae300dc08a810300360714075804f0a6a2824aa885710eeb15dc93a90d90d422dbc8294571806e14d42e3958702820f2c24d8a8c8a6b0e6c9409463139a19720e2c0eb00d601bcac380370b8e14d48528571073e07122b8c0372b0e01bc2e3853505560a5c3ba8a59028231b48018b6f0c1215c43d4908694b34a04098959d042d1dd614b80370eea128229aca0911fe0b1c39d8534822b006c081811501d600dc053807300a2149c03c80530b8e19564db864f18e5045650480eb006e013c03980770b8e19549e189b70e76193c3908b810d42023408a8f9514b1195601b804f00ee0a5c250865528c6008c294874681d71ac40754399801e40620e2c3990e7a07142b847758c9231ca075cec12b663e9a00dc10300361dd4a6f80eb026a41bc6f7c4e72a822e0a456c4e72a8103ae2fb93512b564f0c15194df198222b42739541170603ac50c853b12f92e0e6f78dfe915b371c837851501d628623bac775115a288e25892df11a2411497348d1806e12848db8fec8963015432784b0915b1dd497387752586006c01b8103115a04d482284a10bb23e1c83e48ad8eea4b0c5c18037020649dc13888ad0aaa1f04273954114463cca3e0c7c11bb122b6456855111a142768378a2320fb4b6c714506fa5b635fa3bac10300362e0c6da87750a2a419e6e38b5d96ba55047904db5ab0636d2827d2db1c552d4e28a89b9937215445a94f67858e2c426dac0370e82561c9e18527211a12841c5839700a217648e58d23004609c4102901925b637d25c1c01b006e040c3d98099009e01ccac389e70f663abc4aec5150eeb0b1c57043fb9706257200dc03702060fec2fb82a326a2198c6da80a71ff24f8c00d9313079603a43ba4db58bee4d4428095ab009e171c2aa821122322c9a5c1c53912d91e7e3cf88088f831394a9643fb820616842e38b82842300dc2d08515169a561c9e18077137a128432a87c08207040c1fd82111b693c4639b8f109b6b13047b34c9f858e296a608d4a510be176460843fb87f6130408143fb82060fec1088c9e87f7040c1fd82111c2a12d42608db49e6f27342554db59f561ecc6da43fb820608441fd8e1589823f4a1fdc10304220fec2608c9e9b6b377426e95411e6d327e2618d6887f7040c10883fa81ef00dc07b4c9d84fa4aba1fdc4c107f63b1259dd04526a10fee2de80370d8e0fea316c4b51c29084610881030c5a3da459d8db5193a12d47a992c31ed61abc6504b3b896a3d4c3d98c9c92934234a58484f8c1a474c8c442118206084459d884f020608448338949209e402c64f5067a1ea419c64f4f1bab0617dc84884f90a460e2c1cb81a51e362622833c4db0e0d327e2618d6c909f040c42782118206084425a8fad2586158c7eb4211820618b464f8210a09f288c13882d91f0e17640a6865c993f1ecc9618c9f200b16bc9c64ca18b5e24c264fc6c71bc2136c9c44211820618b436384b5042228e638d8a391b912dee5bd95889647171c2d789648c5b040c3168f69164636d425a8f531d3613749be86af1ed64b0c64ec4c31a752c8e74d84b51ea63da402d8fff27be3daa316c1030c5a3b1c5918ddf09ba12d47d6937d0d763f5c9618b3b898635aa591cec7096a3eb487a8fd709b61aec9be4a39aa823c8a4a4c4c319bd213e25a90d48c5b040c3638a3902062524055862d25ca1b1c4278935a6fa207a316c6c721ea)) (q (ReplayFast.packedGroup 6 0x10e42aa81150c360c44000461b80b6329c652803d08fe0dc40b580f50b422d9c4dd8c331cde4ba48c1876d0a02106c0788b17230910e63608642822b375408a8f2e838f0ad402981d10036040c21c81c700020c5e3bd83168623168427741c78622131c0e3444581ea4c5a188c3eb007a08640e48d6708fe0c4402d92db0b4233cc1b8816b1a5a03d425985fd088a359450d8a05141e4d5c1d2869d06c228b44168847256d1116272943e81eb4234a4f80f48873006c0298608838f3f2c2aa84451f46190c2d084ef00020dc423f816b038e10e41678f2f0cd6412c253d4b7057510e602d935714350ad602981d10036040c15a86c11f961b042c682b10aaa190c2d084ef000211fc0b586c12a1a274215ac01b00a60a041588c9e80a7074400d810300a60ad43609261194e282c0e342b5a4c210e402a805f056a12ba21cc6c11f46145426f92610d8215542d084391cde3d6c6ea804b17bd10e69e9867325d10dee293838b2395071e6ea84e7038d014e0e8801b0206014c1898055006e0dec9a884af211a411496f9037046e2bdc2a8899c86f7015425785f90be2015401b8741211a08f48d492df208a07cc54c81f11fda46ac011861d0caa2c4c51e431380aa00dc2578fed211a09b415ac2b509f201ac9a842b59fc638c211cce6126763c820e3d5411e5d01ae37895a480a7074400d810300d6071c02993512786187c66093950871014e081801b03a201ac0e380530bf22a6409a86430c7e1cfc30d8a0b1bde0c4a029c03700e601dc02985f111521dd20e3c037206e071cac3813504724d44ace906b0c4e190a11cd0370472192457a8af715c218c425341c7806e40dc0e39351278621d4313873f20d60ad4382959d130e09c45888b390f461a8c1678318838f40dc11c822d0c92344443a87e115e901ae01b81d10036040c1bd935100d6071c30fc13527222aa432141c7a786040c03b8b7300a6071c30f87030dde1bf4ace8439272a1d541e2955901da0e1c5014439955221d20e3c1030c6a2572035c01b03a200dc4ab810304e2071c09a806b00de403c97182630d41071e00d8037206e040c1bd9351278607444ab85010aaa21d4313906b04c6567415783bb07822c44aac82cd038e05ac3d8437b8036040c21c87030dde1744290896106f62a6431f895d92ba3e8a1bdc01b12c210e438185210ba21bbc0e8810300f22dcc4d893950eaa0f141c385d10dde1c0c81f803706f65674aac80ed1407422481e8001059a384c55d49b18c7e21d65a98fa286f700dc03983130bb226c49af80f301de21d41bd81ef02d607b4820880a93633abc7c392a920f90c4e1898dd4930f2d4c7d449618872174400d803703a2040c4b0801b006e40dc21c87030a423d9a3d8ca030acd10e600d903f006e074408191310bf620a4378872d0e3e14844c389b1026a10e431f86428873186c21c8c67127a07c40f9880b0f6126c601b88a916e618fc0798642930f040c3248f6712c309c44ab813500d601bc97186a18d4242724abc04f01324b8c04948ad83420f6c76548a9946a41ac85c48759f52376c5de8e748eeb176463990071f0e3cca304c9b10c111a3625e8fa28a7312ec59343bf8a722712189c4bb1b8d09062e385a112c9074600d8103077e090405581e30d823af46b0802727b2375402d80931fc20b3c0ba8f2f20364c9c005800f040a163492a803d1cde422c712812300ce0c4c0e841e38b42078a120c01b077e015401b81030d1a1b049308ca5194e3af402f84af24d2169c7f68501220a12846ea85d917da275c321908d0956081481a901904821632346c3bf0036040c34685c70b421c8602a896515d6029c98b80f7208a13e4846805f25be08dc71c468d877e015401b810309423fb425785c70956168432acb4715d608c48db854516ad18266448fa2877f040c00d860913623e8c24a84df0caa12fc1df46558aaa533a304c01b020618249e185a10aaa14042e386550d822d349348515164d195688c8ebc8c13171c00d81030c121684346865515d62d1c164837126b2149c2968b4c8d1b040c2d085c7058e2bac32ac6c11f4611162228f2e8c874b6c71246099d5e4f4c33586090a1237fa304d269164e3a34222c66b27a510e682e86490c85088e20b8aee822b010443a401b8206045400d41e3815629fa08ac5f723fa4242087c8a30bee42444278f1b262d006e222810f0036040c30481e3014a10e4805811483c7009c98b93ff21ea144c84685fd03c63bec2aa92db0b4209ec71484ef00760004255816b040a088c10f85d906b6527c25041e380b61ac4272866525ee3e44346876d059e1e348be8f9b03c64d5c0ba9411100e426c2c34609821e006c08185a10c120c4666e84e70621182698b93ff21ea144c2fe8d651f221394167943b278d1116087801b088a040a2b8c2c711ad111605585c7088a15c402f90f50c1a31ca2b8c4391df63b042d5812929c2259433a8ea6888b02ac68985ab0aaa4b6c88c892311fa33cc28082cd082205a401d94831a0110e6358866511524f02087c1030036043c21c83bf097a3ea463e8c8114f2155496d84ef1c3600040b5837108fe3c842228525148230cc73092e9296e44ba29ac3cf0835111627780011e4219ac1b88c8118fa24ec26a82d700263e9c9208a41079e30cc20d8e610eda4ba221cc10f0036) (q (ReplayFast.packedGroup 6 0x3dc3d8801b00e6350a108c47f2b2a067c7bf804f02d6457416382af01260dac9ae84170efe4e8a039c21100e601548798385038b472402a80372586118c2574073806e001c136813500e60712108c007042209b41c292c326aa1abc96d8e10870b4d5435f92db1c1909b625a87e70a12381a108c09902d6071410895ab2586288c12084d90b4609b487e93411b7509b66c487751cb1090609a816b08fe187c0f295548423015401b82410625071625a8c511b62043c87e8e50821f05ac09a887101760dec7c191cd070a28dc8878c0e81ef043c081801b1a861ec407b80ab1a723a642aa93d91b661c8410840f781ee3a642d385c725b623f470481691ca607140be8f99121e3d44804936881ef3a642aa85a70b8e222c07b95ab2586288c7b184e50cca49a426a8545119d03de01b8e99014e171c4459317211a3fb413684ab25b6382462c800701ee0c4c1b892690a0244d481a488ba5b638242d380371ea2145442389e51ca5211e0b480bb142e561c9e180ee87330e64977410f80361ec408188471a724b6c704816b1fe6043c6d9804123e6394c43ac0bb250e3112408d22d1249043e96d8e09007620447a8810f1501211e00d87b10206211c3d98db3109256ac9618edd1ec60a0c78748498b4215548d78e09026a1ecc6d98313204e510405690751ca5211e7a888118aaa1c8626f84950e411ec600d87b102051f8625a8eb8842308447a847b1862e312a3c2c6ab269d1dd635789308ebb15542d184ee8e43420c7874715919a4c2a382c51906d11a8629b8a188d1b4b0c7ef4655a5863f1a18ec6c1063912b61519276887b12b47738948856b202c21e880084171404430401b8caa040c00d820b056a086c26c84b51f76168c2aa84f30d763ee4346881f24d253843b68eb28d1b12d42aa85a3192600dc6a48dcd2b3243f4733932926bd19c625a866f89823eca32ac2b50416006c321c4b521a118d667b81251a31186e2608634856b040c00d820b0c86168c30d82b5258656ac02a803726aa1aec5598f09005e15542b3850126a22fb42ec928f1e7d190e30d82b50036082c08187b3258656ac9aa86bb14464b6c71a81351bd20b1c1818f3f05aa263c2a88ab88c3f20248f3844903f90ad600d861f0c36015401b81030b464d543c284af1fda171c84684ab056a0c4a30fc61b0036082c08187b300aa13642d193550d9a496c6f1805f095e144c96d8e2f275a39dc0c793c68c37187c321861b0036082c08186bb0aaa130c6ba860d0d3e1e3476c46438036082c30f86cd0c6b130c6b7461f8036040c26c84f30c37006c2d481028b0f1bac6674463a9ce2cea21cc9bd0aa22d5a120c37101eb03d42574221a62e52b48be419d9d4a0672105c01b0206078e3639354838f202c2318808830f13e4973411985aa3cc200dc10300363f3c0c381c703c609047d284df1d7e3be42aa85a724d215a4280876d26a2176408c82710b8e145496d8dc513ca4f2c2c28e2702ea39c46eb878d01765554027880702c644cc85c42078bb24d4208cc5550b4e15a49e9875d24d21c5426f8cad19524064110800b001e0814103820b244a49546eb8e71009e2a2c713850528e2046440841e383c6090675f8ef90aaa169c93485690a021db4120805511a24d44257851308724b0c7e684e50b8e50742c244398bb23f1c13e90851e61090675f8d6301564f646eb8211a19a3f820e3c01b030e040c0e38fa503c64b6c71389e703d5078e8928fa4838f3be40e381e325863f348f58f3083c71ecc6eb84e700aa15547e385a125b6389c0f186b51f9a12bc02f8513275a161c0c78e7083c7168477c8fc704fa139c02a855506324d841678fcd095e2fbc35141c79df2358c0e38dd7201a3cc20e8c2b11225071e77c8d6304f615542d092db1c4e00ec98b93ff0956081480c85d92655061e00d81c71d7e040c0e88fa5097a358c0c385f726a2140493441878036078c7e386b50206071c75f81d11f4a137c2d38555195a32a4798926927a619c433794e10a2a37146f98585030e224c95e41e38036040c0e381d11f4a12f46b18241009e0a3c2e3821083a33afc2d3803d03a2078c02a84af1fda171c84684ab056b49a4280935117da08f41188a5683c73afc2d38d6301564f649348dd70a02016c7f08ccd02ea3ff488581d31c4e353408b843728e907460f181d10483029c12041d1ab563afc2d3803d262e4ffc2e384ab15d61c841189350838f040c00d81c703a23e9425e8d63056a17dc8fe9350856b07447d284bd1ac632bc7e386b51f9a282c0f5c2b31bad07460e895ab056907467e386b51f9a07ac02a87b300be375c96d81d11c4d07ae2638d62838f006c08181c70bee10e4ad582a326a23e949e185150b422d340f58a188873071c6b182b5097a3e9215acd630bee086c6579091021e375c02091f31ce24b6c713959b1f5e0594ab38611088206720e3c1c7051d0ace8ef8f30851f3e9425d8fc6838f071c02a87b31bae4b6c713813525be0a3c0e8d3ad21fa39c20e3cfc71ac6071c25f8fa4838f3f1c6b18285043632bc0e38dd7014a01048f989171ce22124159888b00a5071e7e3803d00a6016c6b1821b195e4284167917d1f36478c0ba81a9034a39c458f8115a0024bba029d2db1c4d006e081801b03a2014c15a81c70d823f2c3608d610d1a1b046b092610d82) (ReplayFast.packedGroup 6 0x45a20c6c5c302d60632346c05525be3e4c257859313690636363818c89ef156c2d7897d04c7151c2b3418d8b5e286a03cc13501ee063443984b50f0e098c8e480791f75098e25a82631f7616bc260938f0d1a3f72131c6c70ef628ac0f785af16b1063607b807309ee086c6a685c3254204d43d880551fda4b7c2578b1b04c6147c390847325b231b492d8fe7220206323d8c4b51cce156c2d784c10ace3ecc280854719960b344cc44f781ee1b1c03985c3026a00cc3d8805525be13dc5cd90370b5e10e227bc6c70b860b3427b47b18d8e02d438347498d8e415203cc77b0d8e00cc853892712de134c2b58501232a01e447c80f28aeb16bc4f944f78b5e2baa1f6cd8b1cce2ca47254297895e4d9450342398c161d220c6c80710163fc49ca83ec81ef01cc11c8d4301ee48446d98f6309d23d8433285c318a6315c14b80550f6211fc3ee8e090a121a842578e530a2602c42ad802d09d219948b984d509ee06340c48499001a033c065856b010a0ea438b877105ca15d23eec135254205ac7298c0303f91ec67b08f630cca316403480010ef61e147af92e70cfa3fb428f85d90c224b641d0874d14c90a5e9088db31ec613a433285c31ea2125414b86a129ee394a350c5c30d410a5e9088db31ea2012c7b184e90cca00043bd80370ed2394c95087851ebe19f42ec84a125c256745f18dbf052e188c32c4769892a53da07bcc5900d203dc390c5c306a2017c6648ff681ef4fbc729855b0b8648446d98f5101ee11fc8d9876d0e423824284856a8e4304d40b5872103f903de9f78e531ec203dc00046a19d5a068c0f0949286a34b0c3d080550b864b7c257805f136a147c239423980e6484411c8ddb1f9e32d465c82571fa20d44350805525863f2c36080370e2638ac2848769115a06b48818e750b3e4a8a3b4cfcf25863f2c36092111bb632dc1b4827126fe3cd2389c13502d601dc4be90290aa228a2350c0730472484438a4351847232d403992111bb63f3c65c82571fa2000438a92c31f961b043898f34847301cc11c83511f9a48443f34351847201cc1a8876886c700cc5874351a4221ec46ec835106c514de0d1816703fd0d8e000847f0d6248445e18bc70b8615bc0e492f71f0e1db43bc8771100e202c3ee8d8d0ab61a846bf802d0a1202c496e919d235e033c065842d075214dc08d819909ee205441788550bba0d8a350c13502d607f44be8a1b0b261a823eed2a102ce4b846df8a148f630d44000847f0b861ec43ee92f72a0a42623eec351000211fc2e18e730ab61f74714802d0a124bd2258c4b1206d1f766588055163604d40b581fd02ea069c0d692ef1f2602b40078fc91882327477d47b194a6068c1e7859922ee1e3484c8f3286a31deca2783511ce6156c2b585010a1238a409a8fed26a246b496f4351a89e32c43bd80551636170c0d192a125c24b642cc8e290a3e142442f856b24c2134c33e8fed0bb2184453287dd06a11da63b485c324221ec446686b10fc11ec623f87b10fc123360b383030fc229744ff48a99f4e31ec63f82568ed3484429fc76900010ace853885f09a614fc277423980e61e842e1823925860acc23f8b3f236626d43c088a8856701cc11c92c300aa4fbc3d085c3218e0004159821b1ce212bc28f805f08e60b245008f31136a0f4452648a995324b7a159c0010ef601cc9f7823925860acc1ebc55b07ad0ace7268e6f0d82412a11cd2110472375c1598fa484734fbc11c847f23661db4454888b1cc2156c8a3856b0a02142470d813502d652444bb48a988fe46cc3b693ef242236342ad8da70cd6455a11cd3ef000208e4000877b27de48444458d8d0ab60b245008da707a2466c6bf8135228e2642445d1fb108f05d486d46b58d6a29823f3cdd702f63cc23b4c7690fc33f347d38dd90c2e3cca3d8d2f70eda201c3c690991b8e1dd61da8d8c8ed3513c6eb916d1f491c860ba91fa8e2b350c7e78fa91e6a185c6ed461f8ab6155473145ad89821da2120c4dd2abd05ee16c84e90cda221a081cdd91ce643f47e14073803601cc7b082411d3e12d47ab81030b5a13642aa817b1a7e02ac75a93771b7105ee039801b04823a7c7b084b51eae040c2d684d925b6383c30f93170a2605eca228e568c3f3a7c71f8db882f712d47ab817b06ef13047b6417b80aa2a2c9ff85d5006656ac0bd424180e6006c7b08d43020616a412084c31a7d09062d18555235e383c3d98db9048243f472b424180aa00ec09a807721e6059405d95592426485c1dd837706264b0c51182408b533d8425a8f56887b32547a8438589823dba136c6370cf903de99d8f0e80e701cc08180f7003609b405587e1070a10f459186af0d7e130c231cd4121ea34f221ec4c3220a335a1c2c4c31a1909b6081801b0f6203dc039826d070a00dc48c85c7087a4c5c28985a909b20c4c23186bf0aaa49a4a2291af0a023954a038e0c88c7171c9a9843d8b5215542608e9d25863a843578714870b207c01b85a90b8e12d42aa91af1c0e1364934852d288a211c728426d814e09b40e28b230d7e36dc8828e9c84db12d42d4881f1b6206142e38555235e243c7038a6711f901ce136807301ee040c3d8801b0b4615540038385098646bc6774385898600ec0b58b87098234f49aa86af1a82183402f843d20064612136c07301ee006c3f040738206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7e961854307ce0d5c2334187853e0154257908d1636017c01b89fd047a12840c381470a460e5cabf40e580aa12bc01b92df23520da40f981f103ce077c8228fe308960394378854e88cf137401b905b0f7638521f3cfed00aa2c6c257805f258600dc18982cd0b864fbc28f859902e24b64239836908ce12c44f583e71155150e02a8135217209c41ba87130993015409a90b916361a321bac055026a42e4258805f25864eb48798fed06260b3490c82af0b86166445583bb03b60f9c4f543638962201208cc001018e0154251807900c6046437086e30c4a2e6c3da82cd0a7e4b7c8d4836306ea07c40f389e9139e088c4f683f3074e13244fc88510fde153c44089f70e161cca29fc64d1fd9046600080c700aa00dc03c80650d524b0c02f84af0dca2c6c08c90551c4e4b6c7e0851f27de4b641ab817106d2119c166931f1df10d5e02a84af0a3e4b6432a411980f2031c02a86a9026a42e4138835702320c621abc07900021aa482a40c780f2031c35480b527110a3e25a85631f71031e29f80c7051e01e436b86a9016a1f2c25a874917d63eea063c54300f20a3c00086a905660d5c71385b10a12031a48bc5b10fcf429c26984ee8a870a3c00080790dae00dc3f386a920b6150a3f3c13525424d7caac93c30b8a38ea2a1c357191e39c2147c0790dc20a3c25a85431b7a35345948f188a8712d43a4866e851f000403c86e50d520a3c42f90a70ef6140426984ef0a8616843f385091c4635fc4458e1a8fcf01e43728135059215043f789a08f9721cc5ed8d4c83d707ac7dd47138e924d546ef937f1e711c1626b8f048d1b3dd486d424189b2090232ac055163600d438245fd826a17f208cc1191bad16ee381821688d70b244f744558fe64dd21fdcb67211a46aa1abc6d71f9d031eaad800080f301e434680c71ec216d41ab87b31b720ddc961823b12610d5e34685a9018f01e43468357018e1b3c3d985bb08aa4b0c1fd44558f662a54207c4c11bc50fee49884f309b637a21abc3fb00f21a34063840f0f66375c02a80370f6a0d5c22e85b10e26389c79891af05aa1334269888687f701e434680c707f6103e81586cb0ca90fee3468ef9018e1ecc6eb83fb25863f3416c92331e610fee063868d1df201e42d887b31bae32bc02a821b006e3f1c18990b52b3e0b3c7e684af0d46017c3d6858f1fee0da42588438818f01e406386cf0d1a1ed41fd81eb242216ec60b43fb813207ae25a8a951b99031e3468079018e1b2c7e38fa52056030c0f540c78d1a3e94346803700f21ed4063845d1f8e1d1448b891312d90d5e34680790f6a35343c3877708aa0d5a063c68d195e086c01b80790f6a3be43f385b1122e031c19b838708d60fec61687530e3e4d421fdc0790f961db43da896512de0fec207858f0b89031e03c868d0f6a3f1c13e874512da2a6c901902927aa4874538898d1526031c7134917813207aa3f3c7b51a9a1ddc3f347bf8e8a3df2207c927081e1efa489ca9b240640a4811930c88bb0a8c2fb8ccb0cc6480c22e8cc091f31b0c25a8b351b624d549088f528d1b1a3447c80790f6a2abc390c6c30ee64bf2346c8f900f2244c34686ad0d7a1c847b1491391f23d4403c85b10ee64d34ac88f631ca63d6c6d984e30096021416789131eba4a842b685091c11244e2aa8b848d1b23e403c87730d190efe4dc853b077d12c601b84b091f301e4467c5b1119b1dcc362867b09a615945ec91a28fcf0b343c38af88fbb1dcc60994d48e434b0c7af468da0963c3a2fec371143913de813837118620a8c79744cb8b6253541c2c4d3235d0d5e4b7835714550c1e36686c71f6503de16c86bb063209c403b803f1f0901e607b8073060e350c034807918c212d47ab80551fda12bc96c851f06a20dda03cc30700f203dc03980691a8648440ee805516363fb425792d90a3e0d441c284c11b6d0e160ee806900aa2c6c39084af0a3e3fb496c8351070a1f342608f1283bb12d49088e071b6207747ac87cd1e19077625a93ef03ba3942183c07901ee01cc265821b2422069c18384f71bd50c1e02a84af0a3e3fb42fe8b1b24221c8496c830706a2496c9b2868d1bd2136ca1f8daa8d1b496c2e180370d1a1ec62608fda834f12d401b92111f7638746498dcd0b8613741b286bb0d9a3ee47d987a125b2166419b8175034e077c0418c6d007e42e2346c2d9160a008c2a681e1134d132e07b86c700f201cc908900509960d946c344cb80e603dc03c900508ee4b6402a84af0a3e2c6c7f686c72422132c1a883650982360a265c365176111de25a86c7242235f41b2c5090b5e29f21a8c61118da3fdc96f4087896a021c3508bf104ae39a2043c4b51f02319404392f6831b5424265407981ee01cc03c8d43031a04d42e1847f02d607f40d681a702ea542403492a124221a3425a8db10f6239420c6c07900d2350c03992a1026a00cc07b818d18c2395c25a855b1eae3fb496f8351235a16bc995418d80f201cc07b8d43254204d425a8c4b0ef601a4a80818d00aa2c6c1a883651cb106361b28e5080f303dc0398079031a12d490884771bd63eec27bc4dd00aa16bc27986bb0d9a3f7c7ff8fdc88ef1b1c0b592a1026a484480284f71b1d118623b846b0741063609a85c302d611fc0fe81ad034e05d4a848461254248440c6868d096a399c6e687b189ba) (ReplayFast.packedGroup 6 0x31c061813300f2019435481030dc6021c3da8313034d021e35085c308fe12d490883eb026a05ac0fe8175010e158c6e740878f6a00dc26e828f22d203dc5fe80868207014c09980e5096a030c90880790d521b5c0f584b519421b9c6e840e581864844072805302663e9403c810f0dae233c7d440e580a6030c90880c700f2039402980c3242204cc8b687e123be030c03c80530dae3cc49088053026600dc03c86a90206176425085010fba1c52081d1a30e2903966eb81870dae1a843ba8dd8818701e402980e50266030c38d86a92711030e063805300f2039409980c3054617dc0ec862502063d7496d8e08820709f408191df03c507660b585fc820713dc5c140c380a604cc03c86a9018614949c4807900a6030c072813302063d447b08f631eba19949e940e5806e019404c804f01c9040e02980c30266043c08181e322da07620f1d06f1ba5076683e8fc2821f3e944548dc68207014c0638079018604cc03284950206374c6eb85550f81040e0ec810f22da040a0ecc731196632bc5bb82568187014c061813303b21c6c03c86d70d52078a0ecc07900a61b5c2e280c30266031c01b81d91eba36d496d8e09026a05ac10841d9849a061c14f81d8849b171401b813502d60dec108c9b72766480c5b980ec83c713cc25a85b50b463ec20eccfa51f423ea42d288cc830f375c4678dda80a701e4370805300f21b9406380650d52061c0ec81e300aa12bc1ab908d204e4d541b28e0a83bb07742d441e384220766029818700f21b9406380650d52076402a87b3095e0d5c846902703c64d5470a41e3a6aa078c59483651b01078e1b28e0083b3014c25a818703b2078c9088a0b17ba4b6c64341e383b2014c25a80790dca1ed403281e3034e11dc5948e3c83c701e402984b50d521c6c0f187bb1f59078e02984b503c628e20ecc187018e01e4372847f026a05ac1b8887103b202649638a0b08aa1bd43f641d980f2031c372818700a612d48138cab015a21c41f681d90b86471a0ecc4b525de13045a24187818e01e4372818703b208462d68052830f015458d818683b301e401b86a90422026402782c70126435c47782cf03b2437c18c421180a612d406380790dca1aa410885c30cde0934189cca108ed09360b582c70ae9084638d87bb0c59061e7f686130d2e0154257847f006e019418985c30a36166485b8cc90c7622ac1e4836880a701e43708053030e1ecc9088fa11902026403c86e5018e3d6c50590d71cc208440ba918d1c35061e03c86e1030e01e437280531ea20194126835700a63d4406388491eb9093602981871ea23fb403c86971ec23d7c6d986e50d523b7418985c327de16647fa8e5302ea133c8b4418780f21b841a88053018e01e4372847f006e019435481870b861e841ab8dc71f4a3c8482582d50eda0c644028271272a09348034187818e01e402983510dca11fc01b86a904fa01542578fed0d2e061c8468fc11e5a409c825866b208e1db42cf8679100a17646df84a0830f014c03c80c706a209f402a84af00ca061c846902720de2e0c273954122d639c20c3c03710e23abc02a84af030e42347c1836886a30d4402980c700f21b9423f803700ca0dd42e187a106c60f9c02a84af1c0a3fb458d86130a36273485b8599100a008c0ef84b116e50f9e7d28ee91e420eee1048c9c86c701e437287a10b86014c063847f006e01947d18ca700aa12bc7f6851b0c26332485b836306d10d46029856f062609f66e38b5d1f49014e03c86e1192a01e437280c704fa02649088f5b21ae05d40298ca31cda504450590730422388a029c27d1eb6484424a84df2822014c5058c3f210632ba029d2111eb65044027809901260b3c03c86e5018e08445c1893b00a509f606380790dca09f41a883bb07ce222c6c68d7f0ab6211c83943bb8d420f9a1a8c27d0ade41bc14fd1df170509f625180c700f21b9423f813502d60a7c1dd83e70b861e840fe817504fa409c655859484fb0d444458dd71b3e36342f0827d07310d466ea84e306a10f9e7e08a9d1ba50eee350887106eb3f0480a8fbe853f0a7c26f84bb1baa45ac73743519baa45a4737429f818e01e403284bb0ade128c653810e81cb279c03a86530942161c3be40c7818e0b2404c8f5b01ca05c447740e593ce031e07280c702674b0c09940c780f21b8403c86e501ca031c62580650d523fb434b829f06ea0f9c1ab835086eb3fb434b8c4b00ca1aa41ba84c906a3312c9aa8f111ed10a7e0638c4b006e01e4354905b1ec1046633d84d3215e19fa072c0c71896039408c80790d5216a42d7829e82333d8c7b0866500f21aa485340e5818e01e407286d71a86046455780c700f21aa42d4829f8fce312a08cc5b11ec2312c03c86a90fcd039606385ad087a031e0638133018e0a7c08c807900ca1aa496186e51fda1a5c34c835107760f9c1ab82c901c90eee1b28d7a81cb1c4c13880e486a34b0c1dd84c906ea0d421ddc055026a42e413892c30e260d462608dc0853f031c14f8133806e01e403286e10dc614fc96f81331fda1cfc322835109424b9c96c9044853f0464063807900ca1aa496186e51fda1a5c14f8d4d07762ca41b28dfa877735341dd84c903c6231a1ddc055026a42e4138805f25864eb4879803706260abc2e18599077605d40ed831901da0b5405692ef1c91)) (q (ReplayFast.packedGroup 6 0x130c02e8007029a009406185af020616bc134855b268646bc67b40c3800e0174061814d284a00ec0aa8d071a36156c2db823906fe35d4699866b0ace14049749121260a1db46bc86a90d7e11f46b8808b27fe128484b91b714dd08e668d805d1ada0a7c6ba4155818605340aa85af04d2156c11c42698df603246824239a84a136c1bf803b268613cc35486b7277a35dc233847d27fe4c5c08986110c16063485b85670b1e200c2808647094105560a6901d268635ac68283251a31040e6838cf901ef156c8d740c3829a16bc0618d071a9e156c2778d748187136c06180c901ed030e682855b0205009600384c300ba053402d802507d61154061940b2a9606d42d7813f22fa0c9c19581551a3633e41b281250a12074c0688993130a265498b8427254a36fc4cf4155a2fa0b3c2d7862b09b633dc5d28ba11a3234c427b85c10d664ef404585e51a49030e02e800708aa030c2ba8d6c8187053422a901d018635acabb8cf68187032468a92db19d100960a680251a36030c0b98cf9005a0554108c1b52475055696d8d6c8187016c54582050186331c1e78d33248235d2061c5a91a9d00960a6802502e6084406181b5027e45f4a1882f521fe051c67b86350585030e0a6802502e635ac69892730652030c44e4025829a016ca12803b01762a2c0aa940b2a9606d46638351065e45f48b791f50dfa0f8401282f106564f1490a851f0b9609a4401836d28660f2c24d8c7682ab05340aa82118d5e03249a78d0e82ab053480e805b1516136c6b58d190aaa4df42b393bd0a02332c1f3414d813a52cc7f0817502aa053467c92dd1a0d0536a59809d1fc205d40aa92bf04220b3c0a693fe8423341496e8cf682ab016ca119127279e10f2081cd311a9a3414336815509a903de6878d0b26761bea02ec0070992040c11c80a3094a077407b82110d7e1b0c68b8ce11ae616dc26e805d2ade340a02ec47d03ba345c5cf86a91a5e19ac0878d690a8616341608d8518ba0d0caa4813f017e01722a1c66b0d5200bc104918f24820b3c1e78345192e09c467a928f0a1219d42b640f78a8616b46698ce101ee3354160892726fa1b6c266912119cd16b626e85ad0bc64df468482c1124e1b6c68e84f28bc703dc7fa866b1a1516b69be8d16894b028c0818bab174e33946ba8d1b09ba16dc19986a90d7e1b0c6b88d7908fa4e7c693802f26ce55bc6838d3304124c9c92082cf05b60b7c1e78345192e09c467c9085043e19d42f185dd06ba15a425285570ab21ba2217d5b1021d08e600384c9020616b411c81dd0bde0774354847b0bfa1afc3618d730c3635a49f791b31a061db4217461b8d7e137430d916b1a05186e2aa81671a5e19ac30d858d058222cca94461b8cd6155426e820921060af400683cf010605d47654239975a33946ba84dd0d7e1b0c6b88d790c3608e42e18d070b5e156c8b48567235e05d4280837b19f1186e26e8d6d0c3645ac683461b9ada155496d8cf91f5e05d46998083001a420a2d6c007099216b40ee8ca11e0517f60ee862c8b5b328467241038b5a028c30d85fd0c9a1dec35f810303ba345c2db924b0d061764280909109420b2c01d81731521040e3bd8d1b1ae216dc92586830bb2140466584a11a4e00ec0b9810319f119361088d748c37186c66c83331a1d186e2a190a7099e19ac9be8d0a8bdf338c35f8ce08b5b16b42fe85ef0c36077431686bf0d8635cc9f785af25d6340a316c4c11add186e5d68d750d7e1b0c2d78d711af213bc11c855b1a0d17f66a68d4f0d7e07746a545ef8b52077410886bf0eba35a22d6cca119b20acc67145a99aea1d746b64575a5b633e22a1cce3066634621b4c499092e0da229fc4c11a2d13262d784c92686338a264c4db2686132227bd37d1a31132669884778cda53ea233c08b07cd115602d942518ba0f9c545443d87120e2c02d9425262e461401d908d0a46008c381850d042e0db498e43ed807652821f3c9cd27fd0dfe286926486f700ec2509265179e166211cc1a304710dd63b98bb486d3203c465884506fd0d8e8c2933086af06ac048801d2486450cabf916f0dfe2c9214fc5b70ade13642aa9353065212dc14f85c70ce60c8446284d486a306d46638ea324f245f2194c5a309b20882189c13706d605acab180f116964c5a14fc4d90b463132147c4d90b464f1a13ecf2526763df2045c5ef0bee0a7457e8ccb058249bc0459123028e12bc397912c8473170c36e92e125b2166428f851b16a21e7484b866304721972108c61b03bb08440ee4257966a3eda126c66b15a6221a0eec8a303b9084636c91890c1a228c28f851b0d3e400c3d38b51212e19720f5c3df018222f40f1c2c1115a1a4475641dd8db253bca9541d9858252720d3c5b50e4104ce36c8132830f555416541338c1a17dc14e865c821f1554907410384320d7c19440f78d7e178499a937c818f1dc49d58499092e210a061c3211165021e16791c280a31b942e4805080f33fb402a8c6e80a703dc04380c300a604cc03c81030dc6077406180c700f2014c08186e30d42170c23f8133010e484407b8705026a05ac0fe8175096a36c48b48e508207021c07b807900a61b5c6a1813311f216a207bc087018648440298133018e00dc03c86a91ea23d846d9849502321dcc6a186d70d423d8c72980e58ab6052a043c0e500a6) (q (ReplayFast.packedGroup 6 0x3419d81e9029a0e1c35485b71fda273402a84af0a36147c58d9013055242e408b81d303ae05d422684631f26124c06b88d08927198c2ec909724961eac3b68599100618a2231c00d00aa3fb44e684af006e281a1c3c00d1fda273402a8e81070e00bc0168df8870f00347f689cd00aa00dc01180ad1d021b0c354833b0612443462f43099fda273402a8037004602b474084af0a3e0aa485c8117028208fc89f8e36829b16dc27984cd099e053211fc2a91fda182c3088055095e146c28f8b1b070e0c243a6823f0cc60b2c84b90b70f3a1c8a1f6c00d26a20154257851b0a263fb401b829b22c2090c37c833900460d642494243801a0154257851f1fda0cec01b829b24620a4c2e885f726ca1874121838901aa0502149c055095e146c58d803726a22a3c12280e9028d040e11d800d0136040c01283ed001a026c2b984f28207003404d823b0206133426784db1d42003404d85bd27fe015401b9119029a14048b38ccb0525040e11d8463001a026c081934288c7003404d823b1d42003404d85bd262e144c9ff8055006e4df4354916705260d6601b82a30bee332c25686630a021d0a149c09b1e2e3b8c4e6932700460b3c0569381248a05d49778e58838b071437080510f6a01ca135d3551d9108ee38384ed0e0e133c26686c7029b391c006c5af098612d411d84dd029a336ca0f84cf001a09ac00b803d296a347c167918f1a550036261800d096a08ec26e814d19b6507c266830b015609ac00b803b2a960244678829319fd053611d84ed047613640a684c306b2118c87a8a8686b308ec26e800d0986150c363835906ca334401d826a86b300342a186c706164cf4167836504d6130c2a1803b007a0d62135c23b099e133400685430d8e368211dc5af0c5505362d7814d001a150c26186c70b8105360a6862b09865084006830b09b613646b6933d03562ea45d684cf0a861b1c260931727fe35c428f851b04d6182c1b288af17d208ec6bc414d801a150c0a684cd25d90536006830b0156130c31584db2842346c7f08175029918ae00692ed0a85187e33588ae84fb3edc7d593ef04f9186e4d1870d133d09f613e8e648b5b16b455b46078dae01ca2fec76d225117362e686068bc700fc11345438c86130c2a18ce3001a0c2c54a8d770bc635d431685ef8c1a1b5c21e80728bc7158c00645c1801a13cc9c784dd19c9150e00684c300b634c42a18d751ffe18b22d6d263159d16a603987b50b8a37dc95888d48aeb05b446941d186160b1c93581d08a87136c35d8bd4849b0b3c99e423b8476093229fc30b0d521b3c00d44f784e2197a264c01d007e48d40ae44a9978215a2252c45310f911ce26e956e88cf06d47f0446389ba136466f445587a2488400582bc887b1e8436b869e87db136c26c8f6a87c30274a02437b85f2016c99b917c86d30b3ca6b435999d64c9c67643578bb24efa1a8c4db297d0d0e3ce8806865337a435b8dea864b37a43598de285e33c24359858c85874a7c8ac865c801b130c00682f105861a0425a8d370982118a161c2c319fa34fc66b84b51a6e0c941a18ca0864b43f469d42c3864a34fc34084b51a6e118c35f8d290cd64d548538d3b0586312a192cd3f19ae137425a8d37064a0ca4686937d06871aa436186bf1a8634f43d090b086530c9469f93ef034e350a192cd3f1a7605549aa42f1801a130c6a081e91a7d0b0e751836519dd0a7e756835684d322f478f423980b64afc8be91e3034a077c11c426388fe42dc20e424d8b8611cc1bd897916b6166211dc60b0dc6170c1bd90870f3a166211cc03b1291055635486c300e5040e2db887e80bb02142c282cf28fd0096354823b00e500362618025096a0034003805d05f23564081881f1782055411c8cff049a507c62190bd1ab9093617c8155047233fc6ac84f30d521b0c6ae8d2b0cd645cc0be90fb1aa908e66a28239099a507c75191af19e108e66ac8d451a560be49be8b7f0d521afc6ae8d570472347c14e8b00847335643358149171e2e2c104918f24820f3c215942f1aaa155425b9083018f1de4063415582aa3562081cd59172202748c99181251a2224849801d02ea067c30f8d5719fe34ac335933b20e62b5c6a28cf11a3e04dc620405d801a001ca108d5b00ba33fc11c81c902060fac23d8d59049a347c160855b28f622cc0b58e1919e1093633286af171e2e2c126867b0ef21dcc3b8836928f5093656b867b1aae1dcc36e8d5c820735149b68d2a80bb356c02e81030473207c0648d5882072e4404e819f02ce11ec04791451aaa4b6c67880bb1f064fea02ecd5b1a8a4bc46ac400d80ba003425a8cdb0b5e33fc26e8d590206355427986c31aba0934695410389ba45aa006c4b500ba00342da8bc10b463ada006c05d1ab2336c49886a90d7e1b0c6ab8d5d001a207c05181031aaa34ac0aa8d45273e11f468f802f04124c9c92082cf05be0f3c5d78345192e09c43278cf1027e087c09288e506b2236a0aac77b0d06492c28085090bb212a467841039ab21554695866b241d00366ac89310d86357426e93ef1aaa4b6c2aa8cf11a5619aca948faf001a48d202ec4b51ab6336c6ac87cd1a55009626180250206017487a8f450a7e16bc02d82f9012e05d474b88ec829b098c0e9410380ba016c17c809721ea06d41948a86818727341f684b2804b) (ReplayFast.packedGroup 6 0x142434142418046078425541e9813e0a6c3ef86db27de121c2e191bd218e289417991cf1fee05c410141c78db6121c3d085c31845035e36d8b1c80ff045c4534025896a035c012800d00fe026c029881f1eb23ee40e2c6c70299035e25a802500fe003404d80d709b6003404d8053126906062fb914c81af1aec3578f5680ff009403f881f001a014c25a80d71b9e3ee426e84b5001a2cd47de858b29362514a9a40d7896a00940f48dcd096a136c0e2407f80fe16dc01284b501ae3d646e7938d1f7101fe06b8025096a373c7dc8025096a003426e8c4f1f0216dc19986a90d7e1b0c7da8fbd0552060403f8ef0830317dc66581810cb901fe794956f1cd221e47c08209110e49041e78c971c3e071c01f807f047f497485c41c7841249041e7802f2ade39a404181752472058a06bc0d70d5e136c01284b51b9a071623b8f26831b1134238848317f506069378b012b3a3fa2081c4752aa5035e26d937c804b00940c080d7031a040c7638e9f1da6168c9c740258302035c0c6810306a200949be418d8302035c081818d1d3e158c769418d8302040c06b800d06760154257851f031a07140068f730b6e0154257851319063f7c2608fdb038e332c1ac85010d5255142b341c79fda184402a84af0a3e2c6c01b89cd1e12008c01780ad221a38d42bb8f9300f249b49f68e7d22fa4a8c97494a30a021db49a888d10c8a200a0e2cf730b6e003401b8fed0676015458d80a71bd247248d494e7212a04e425894c126a203147a380e901c63a944798903120a39f48158a8510ae05e4885418d8302040c06b833b0b6e063426d81c526fa1acc52f41c589b616dc0068055095e147c2898fed163600dc0e2937d0d520d620e2c4db001a01544e6802326fa02b435d8ee11e2a00bc919910d059e383c9c081bb1f2506360068055095e147c01b8fed06762c6c05391c92352539c84a813929824d447a380e31d4a240c47e86bb0b2236e41968e5681af035c0c08103031a3b4c006809b1bd244147eb418d831a003404d80d704820604081826a831b003404d80d704820604081818d038a0c949be41c5801a026c120937d0d661a147e9418d8b6e003404d80d70482060408180552b560aa485c8117031a377c9be84b70d520ca43b681d724d2113428088d10b8e202a0c6c00d01ae015415490b9047656ac04d82410302040c19d8b1b006e06342bb81310b8e288c7f6861126fa1adc0e281c71fb243f473f41c7874219142f985ed20620ad40e3879f067e104c84390970f121054a0941c5801a026c12095ab26fa01542bb8b1b055242e40988fed0c220e8411d86470d52003404d8037038a273481880230f3e030484b418d8302040c006809b01ae0904ad5937d0d6e1aa402a82a92172171c51186610c2206347f192e6831b0cec0068055163612bc882851d1fb240c4a85814081af06340c081031da616dc0c08103031a003402a84af0a26026c06b916104860ce41ac87b081af003404d8181020606346f484dd0b6e0154257851b0a260cec58d937d1e1213047ed80d70552425cab790b90eb239f408b807903ae38d474a850901a2154c2b687d70e2106360068055095e144c04d8181020606348b08243067208fc2d783590f1d08fe0c0800d01360634121810322c20ce416080552462045c26d85b726fa074ca32817505e20c9479e823f0cda0b8c89b943085e30154257851306b106360c08103031a136c135c00d0136366423b8e90831b136c0068055095e147c7f6809b0302040c9be86b301ae46b485c818d26ca47841c481411d0208fe192956f1ced063600680551fda136c9be86b301ae46b485c84af0a36060419d8b1b0be6425c323800d1fda18443548055095e147c04d818102060cec58d818d038b1adc26d832908ee3d0206bd37d0d52003404d81810206015401b80d7064a0bc49b2802f004602b4ab7910d1cee422c71740d7a6a201542578fed0552198c85c8dbf139a035a0c6d0310f3a08fc40181410efe153c03c8d4d05964ebc59e4181801a015458d803700a6526c022809f1e9e43cc8d483951fda47847f3959d26a1040e081818d0302055405381c5001906060068103031a07a40c095ab07da3b3c35f826a87db060400695ab07d906066238241001a01540c08d9b1d92305474485a30aaa13bc49890fd0d7e3b3c15490b90476176474980c78cd608244439241210619f416f80c6830306041f6c14d0d7e3f542178de4830318940068055055242e408b823b0bb216dc6238241001a018c0a6924b0ce6074c0eb83ed030a06046d68bd318524214186932687db311c6f08cbd1e023cec9b39085061a221a1c3c055006e3fb483184ae8477015444f418d831a003402a84af0a3e3fb4081823b006e48c41c380a72352539c84a8ff929824d440718bcb12050e1e0f4800d00aa12bc289810322c2090c19c8387098216bc1ac8ece870f040c12181e9058200340a686bf070e313c7cb43878b6e040c2fb83ec831b003402a84af0a3e3fb40818037139a063405391c929ce425406b9350831b07a40068055095e146c28f8fed0676040c58d83871b363a4c74484dd0cd608242d7888712622cd421f82cf0d523b547679241047e184430582a9079e0e8481887a5067e112c165859103190e1e0f48103029a1afc1c384631cf211cc6f244638206)))) (q (q (ReplayFast.packedGroup 6 0x4409d9231022e009496184dd000a0c2c3408d4d0982330c65f8f3d26fa4d9c0e981d70306115c22886d110ce011c1c1825f85b6021212bc025000a004400680d7047f4b0c3c7413b847e16dc09d83eb001a035c0128fed258600dc02a84dd000a13042c6937d2ade39dc79e89cd0412422c12f8e2e847f003406b8025258600440028e871d9a16bc11f413b801a035c0128fed0022001409d423f887e3a4209dcd4d001a015496184dd0f1e13042c68e951c5e55bc6378e7681af004425a8005001a01140128037103e324c09d829b01ae1b6422e85f71996198c32e85010e9a49a47d687a121f628c45d1895a827712d40028eef0276004412b8f2704120fac00682a909ba207cab78e67178213cc12f8e1d02d255542648175047d097e0928509235e4f6c0eb856d01a2134c0c187d30e2e220c15e4257801a009425a80051dde04ec15484dd0022207cab78e67178213cc3548c93008a00dc6a68e95034e38747d68f27059602ec7858fbb031a0c8419f832d059e1db48dc918e834f0614934852b051d04ee00284b500222f047d9843f1e4d035e0028670802300340128241096a003401287df0cde001600680450136009400280d700220a6c160813b034e077493785f719960604891850106b612d491887511af9069e0068025008a001406b801102760b0414d84c101362f346cb84b5029a372c3618055095e4b7c6f38fed05264c94178413b85361f7c04f813b0d5253ca008c0d70982003404d8025006e004402a92c3095e16346d48fed0cd608244e681a71bce0ae40118113059e13f416f4011801a026c06b800507d6095c40f84b51b3a2efc5dd8da50cd6082415c92410856097c38d8dc90aaa12dc26a8771093200443bc849710aa495442093aa84bf003404d80d704ae207c25a8da51b3a082433582b9059e05343618dd1217a009212bc00d0136035c26080250fbe36a46e5866b04ae379c36194d484af035c00684c1004a1f7c00284d708f6003404f809b0b5e070c6ee92db1b06493c0ba959483871b6c23d8323167e070c3c08a9881af1304002800d008a0c2c012806309ba095c10c829b0582035c02a92c3095e2c6c8b0824125be3fb414985d90bf22a64178862905ee16dc5bf924b15da295c3bc825e85ef3b4495d85b524950bc630986db08fa0bc4a9c40d7800a095c160800d053612d426e84c1008a009417b866b01ae207c5bf814d0d520ce422e85f72a7a0da48d8433985823edca9c82cf110d035e3ef80d685ef001412b82c1096a1304012800d1e4a1f7c9378ccb0302207c6fe850105130d6c5af425789ba1304002800d004a00dc12b8055258612bc120858d1fda00bc4e68b350046044c05684fd051208249939241059e0f3c16f8ed12ade39ec64b910d1c650b7e02a82f7095d0a2602a8e8f2ade393c845910d1c05095e25a8257103e0ce4335834d029a1374ab793670d862f04002830b05123bcc7358c9b04124c9c92082df05b60f3c64b8e210a120494068835d03ae40e4434428984ae207c01284b5029a1aa400684c10d8610bc19c835105525544335834d09ba55bc9b38bc1000a0fac022803700c611f414485d924961db4573874d0c8e23d4691811703ae0d649939085059e0c345d78c8486b300341549551065a3baa144c6a90616018c9a885010ace15b42ac867506b200bc1049327210a490411282df05b60e9c14483d886b30aa4aa88e4306423baa1a8c58d1f6e1d8c7d5433984ae207c01284b5029a10bc26e956f0d861aa45e084c1000a00340228f25186e3cac7258f2308fa0c842ec832d0eda492a196c0250f42003401b82a9008a2b9c8948647175e23d417995490653348ca31928086430aa401b86630cba1d344e690fb13b2552212bc025096a1374260800d008a1f7c6458f250cd6221c12b82cf0db600dc3f48f4e85e31a7440482f115cd0bde36d90fb0a45090602a805f095e3fb4309824085270a4c11d427d82f2074a09dc2c10536026c01b809f186a318c19482f705e6244c09d94f517ae132c5d940d7813e00dc14d8c3501ae0b3c17b82f3122604eca7a91ed186d0016006809b004a09f402a92c300be12bc7f686130982090400283211b810016260800d004a09f4961809b00be01542578fed0c26090401b84dd06423c74754866b0b6e053488286a91556231c3d0956f1cba0cb4918811703a605d4a1883cf248200140078205221a422c70b432da8d21632190c00d004a4b0c3bd8c4f1d1e19ac33e85af0bb229ec2b642b395a60aea120c055006e027ca9391c9042e090213ec00d0136009425a833904fa36f46e587df189e207a13ec339096a0034012832d04fa3df43ef86d908ba2bcc5588ccb103e0c842809269217a231a13ec00d067212d40128c4f0eba0acc40f86c30fbe09f2196c4dd067212d40068045004a00dc165832d0d521b0c1a88f7d18d23c6455587df055219ac40f8bc1110e0634a7e4351804a0034627875d103e1f7c04f8fb7038e3eaa19cc4b5001a026c35f83391b7a1cdc6d243398d7e189425a800d008a009401b84dd065a0acc9aa937d118e207c0f4809f12261e1c43987bf0ee625ca196c4dd001a0b2c9be881f013e249c36d878706ea24aa194c6db252d0c9685b8ae68387071c23d83230b86070a178d0b70a36171a15ac3cb25bd09ae00e8c048487) (ReplayFast.packedGroup 6 0x1a360028fc48d0b001475d4673800a357a338c0051bfd19be0028e228cbb00147144655800a33ca326c0051c55191e0028be08c8700146f84635800a3822316c0051f8518ae0028d648c5300147e84609800a3d722f9c0051d3117b60028e6e8bcb001476145c1800a2dda2dec005187d16de0028dec8b6b001472645af800a36322d1c0051ce1162e0028e728ae700147224563800a39b22a9c0051ce9150e0028d008a7f0014730452b800a394a28ec0051ebd13ce0028d6089db00147df44dd800a3af226dc0051f9513660028ca689af001469644cf800a30e2261c0051e1d13060028f20896f001479644b5800a3cba256c0051e6912a60028e8c894b00146d34493800a3cca241c005187911ce0028fa688e300147d0446d800a386a235c0051aa5118e0028ee888a300147d1443f800a3d42219c005190110be0028fa8882700146b3440f800a344a1f6c0051a710f1e0028b9686ef001477a4375800a3b721b4c0051df90d960028d2086b300147414351800a3b5a1a6c0051be90cee0028efa867300146134333800a35fa196c0051bb10c960028d94864300146e94307800a375217bc0051b3d0bc60028bc485bf00145e142b5800a371a149c00519b90a3e0028dd684d700146ed4155800a36ca0a6c4c7000a34e469091eb1a590456002860881af00140298e98816b517c0b1404782ea5592012c11704f900460928b7a801b0c2c0038033008900160068025008e004400292c31c2a004406b80b50a7e4d4a06bc005022a0092002c011016a14fc00284b5008e0034029881f26a63eb205ac00d000a12d4008804700a6009474f8f571ed24b0c26c8f6d26fa004400286a90d9201ca008c14d0022003405a8055000a014c19d8025095e147c58d805f01ae512c1d090c32586011c26083651c5d05360128047000a05540a685b7016a0034008805306760154257851f1636035ca25851925be045c12b8d4d00be0e841e192c3051e3fb4309851b0d520c94a5e40d7816a003401292c3008e035c2074011898205540a685b7001a02d401292c3000a014c19d8055095e147c58d805f096a0044a2583a1051e3fb43098047006e320c7ee87a1038a3534229910b094a05d45f6883b22f9071628d90b708f22014401859104d5055600680b5004a4b0c002804706ed053601280b5022b00349618005008e014c3c740b5816a003401280d7000a12d40238dcd009e014c5e084c11f66332c151850121724a8c9f5813b1ccd02d60128047000a12d400680d71b9a013c029881f1eae320c7dd87a11dde2f0401b84c11f661b5c7938209016a2fb484285d926a214043518567059e2dc205ac025000a12d40238eef001a035c6e6804f00a6207c7ab8c831f761e842608fb30dae3c9c10482c726fa2bec26684cf016a4464254918f057a0fac283875b0866497a008c04701ae00446e64047800a011c0aa9355000a00340298115004a011c0a681c525861304762414d800a011c0aa814d001a014c9aa8e9a834f3fb401b80551e6e12ba023c00d008e1b1c01b85af165a13ca023c00d022a0094961800500a60cec02a84af0a3e2c6c02f81a728960e84147851b1f323fb430980470526146486192df0786053435486bf22722b9c70690b71c5a14247f2846a852700140068115004a4b0c14986a90d7e44e42c690fb059e4c9c7894293801a045401292c3000a0534023c00d00a6011a147c037206e0ad2135d2d122f9069e0d381c5001a04540028053004a4b0c06b8e8a847f37cc44941a7801a0454012800500a64b0c06b8db7034e364208ac00d000a014c40f81c5001a08fc0028053103e16dc06b84b51b62013c012803704d61aa40aa86c31a861e8408a8ccb0546140485c92a327d604ec72841159e1a3b6c99382cf012e491435281751ca2273408a426b800a0034029814d103d08fe00284b5001a014c40f8f55034f1afc0a6413b836a2b0ca0c40d7801a04ec02a8b1b000a014c19d807d0022009425792310212029c8d48519022e08fc0d38fed0c264b0c06b85bd09623284354853f297a146c3d6825708da353212bc45303ad08fe06b800d000a014c012823f0275069e006813b004a001496180d706ed04ee06b800d000a014c40f84b500fa029c6488c8d1eae13742de813b0d521b3c36683071f762bcc77781a72ade399c79382c705aa23bc2f281691c39069e2de80051a9a0b342298acb123e075c3fe8abe8277003400280530666207a06bc00d000a014c03e80a7034e47248d483c700aa0094257810909620cec58d805f07423fb430992c301ae04ec12b86a902aa44e428d87ad08d9095e0a680d6834f035c0e2800d000a014c03e80a7096a069c579903a834f035c25a800504ae0fac006805300fa029c26e80251db64df459a81a702aa350c3d0956f058e3c34496820924824b048dd939c84af035c09dc005001a07146278c4a81af00340028053103e009496184dd0b5e003402992ed008f130474e4011804a00340028053014e3812002c0250022003404d8005096a3734961840e808b027c23d959502d604d40d6826b23dd0046002800d008a026c01280370022035c02a92c3095e2c6c7f6813b05364584918811704ae16dc882804705820a4c2fc8a9905e218a42608fd30a3609a43d3859902ea074a023c2570b6e003404d80d700aa)) (q (ReplayFast.packedGroup 6 0x140414d807d155a0e1c0c08ab122460d6c93792310ea219c21c3c2c106a31a0c0004187830e13a4141c4770d8d061e14d80350fe21a043328aad1ef612d435590a700020b041da8671024a1424068835b09764d6c5218fed0981004630e88a91066004444f88330d9a00463f884e90cca3dec9a68351005e0a0c2da84ad0dba16f42d982a90616001c01b818d002201e42608ffb23f60b3c0ba8187067d00462d98671024a443400881d3015a00240ba815d02c6021420294fc802300041c390ad002120ce465858c8feb114491185ec8c3b18743f887f50c4a1a04419805526ca2a2c44086cd113f0a0c36348818cca562c7bd85728c3b18940228681106600dc3fa8fed10fe4b7cab591e10c3921fe7f391ad10fd1fd625d87f48c3b187443fd59d094120ce367958b06c91fd646784628fe3011444042bf801e0afc0b1478b898e17b23b4c4c70e191be625e846c89f726644d085cb0fe62672268c4c709b90e3662e9441073e0e340a244cfa2e25002241c5092611119e33780810ac5006e354902b00350fe699d876909810fd62f09426874f0d340408572808b072403e8044838b1cfc0e2405d89ce017214fc467053d0e46097934a805300a494c42e789be493a00dc30b00350b961c4839085c70e5c3fa419d82ca067214bc4fb0df106562d8878a808b0114029819509d20a2e3f789ae832b0fb40bdc17b09ad03f626386d081cb131c28e404581fa011427480e50082065414b926f0002020c0ba91d90d8e07847d785b4832b009c02084e90a12049c96d808301a20d2c8ec89af00ce0204065848305ca0b9c1d3819481cb091c367824705150116072830b000e03f402282e303110ed62de8c5d0b690d7e32a8331a5b619ca171c28b098e476425a429789d2475c338428b8cca13a4a7d84d683d71c340f1d2db09d90626368814d898e1b3a022c03d013e45843648451008a11c496d846d1aa2007481387850001011621986c9029a11b495080450a7e000499d84c0829b114436486ab013e00b4284878500020b0426090070bb2465a072c30b000e03f40a6824701ca12f436740e5848e12f4665850101ca19cc2d092db0fe219543bd926f000103966658501048e12f426b85f7053a2bf43328495007a13a4072865525421da42a140e585c6199407281e300020ae4341854d0199053625d86d10cca13a4a7d84b4829707ac75640fd910213a40a5805308ee130c07e84d682970a2c0a6829709d20ed423d816b06be010414184830d8e133c9a689af010605d40a595550b69052e2ad8189029622cc44e88b506623c1c45843b5a1f200bc274800105060ed44d782cf0d8e1dec9a783390d5209c444f43b580761b3c332877b0cfa1764250850127a215ac33984d1254203921afd0f9115103960728542852f0a5c14184c10506364c44784b4852f12ec14b428b86a21b320a6c14d06b20a0c25440898c86142401787150e2200040b9835f05160e1c9cd80cf02361bec056800902c205741e7817507f20fd404487771e0d05360a68053076a0a0c41980fd098520ce14183d780a6135a1dac37501fa0d920a6c14d10fe0d3219cc04100ce151c2a6856c83c31dec1eb414d8616001c41b814d03c20ce41b482830a12135c093808125b616d425b924d1d590da6284800106be4b6c1c3939b019e049c2a180ad0d9e19cc3bd81a327260fe219cc28300f6027c154803723522d242de86c709823d3c7c183b50b6901ee284807a83c30c2c31284e90e261c6c28481e106ca010409380d1135e019c06582e505ce0e9c057883283c3027c15483390d9a00dc8d483371692118c0f08f83076a15ca0f0c6cd013e0aa40009513269e0da435482cb252d01ee1c3811700f505360f08053029a147407e84f283c30c2c00381e0852f0a0c26041e1852e078414188cd898e12d20f0c681119a0784367958b09e5078604f81e0919b233422888cfab161b22466c4bb11970a0c25a42978b1a131c1b283390d021b343c280010976118c01b80551e9e22b414b438796c600020f0d1a923924d941c381e100d9231e8f584d6915313a423b84d6913f00041659513067e121c256488b9b2613021a8c66509d253ec1a8488391fa152c482488189d211dc254487f850619c243ec4bb0d9121e625d846c88ab150c22a84d690e704a4092865487df26844c983ef132121a60c2856290cf12ec15a4863897610fa428c4b5109312ec260483b84e2089a41cc7f50741088e64c843e800b00141114281800a0a0241bc0051b45207e00294108fdf001452e4605800a18123f6c00510c51fa600294e289d7001427547e1800a20e23e6c005106d1f2e0028bf68f8300145f947bf800a2e4a3ddc00517291ece0028cac8f6300147e647a5800a3f223cfc00517311e3e0028bf88efb00146574001800a00023bac00518fd1d8e0028c7c8ebb00147604749800a32da3a1c00518751cde0028cb08e6700145e34731800a32a2390c00518f51c6e0028c208e2b00146034713800a3092388c00518151c360028e248e0f001465d4705800a32ca374c00519451b9e0028c0c8dc700145e446d5800a1b52369c0050da51b460028fc68d9f00146b146cd800a3be2364c0051f491b1e0028f308d8700147e046bf800a3f3a35dc0051d7d1ade0028e268d6700147b046af800a3d8a348c00518b1) (q (ReplayFast.packedGroup 6 0xaf2095c46308da130496d8509264e11c47bc82cf01b342f421740878022197423981250a1244348fd8ffb1ef202b40ba82cf0c52057406c953c809320dc0ee865d25b614243168f790c521b7418440478062001c02380490d661b44043829b0256168c2d9922304fa1b24099c11725bd04ae00887b110fa1df462e800101760a6c01980552356441496f90c30d8604c41d08f0b14621afa043c0870b4605e475840878da201e443e4049808e00c4024807d010e029c095852b0b66488c13e843f022e4722095c51d00fa029c01980bb10c6147402a91a9206e08dc11e8578810f001c043812b031a16cc14d87f50266000416083711f3e061413e92a3022e140498e418d8b660a6c019805516364b7c02f90c3022e04c41d09549220a09f42b1837f0f5a074c0eb808502ea1134000844b05820f74134418984da412a043c29b0b66021c0c481330001062662e81690e7e1cec2c041338fce18dc130408789b2021a095c29b002204ac012c58b002216cc9118473004a4b7a095c0110e0a021e62e80868093011c018801100fa012435780a70a3a38144314049826600cc0628085000204ac0bf87f5009215cc9118462809316cc2f0924b0ee61de40248185897614fa0bfc0551fda12bc4e68023095602b492885730b6a17b433593271fea0b3c35e90bd0aa504ae05d816900f2214409595b508c504ce00887a50676178406280110b66492c13087730ef20004024858b092604ae104924101070f3c64b4049805e05e49b1804903aa22e411240478062001c00880470f621acc3be86d9055216cc0418103a4de2bcc2fb8b6108b9020e96186c92446168c05d804b09c60aa436c877d0066020c0ba95551ff600041678f0b0d7e0634a754047806201f402380b785460d442fb80a727e6021e0428000808f00c400880470d5e4b0c21f922309c6012c2958083010a05d4aaa8c4a808f00c40038047022e04ac08f8033055201dc01f9277010e1b64aa88b730c4a03142d980850002040c099849509c6488c7fd91fb02ea060caaa85b50f9615cc16d929d210613d405b413380661fa42608209264e490416783cf067e325c43089330a7d021e008847309c6488c2c584c9010a05a40004047808e4b0c31280c500c616cc042827d03a6075c0008175030605fcaaa853f0b6a1f2c2b987c1092a138c0258ffb04120b6c0179083002a0c342ab821f074a02da042c5b31801011e00885b303a609f40ba858b2aaa30040004031808e00c404280e510e601f4051813f11a605cc16088d6810b00c410c804710e604fc03e80a30022189404287b10d661b642fb88e311c2179c369408580fa028c439813f0022021c31583ed0caa04cc36c85f7053a00b423588e311c2138c025922323f619d4042854302ea239c75582cf02c60ffc1a240878022010404383f10d5d021e439813f00fa028c0c28001273e11da018c047006203940c48873027e01f405182d90caa13cc1b285e111a6235c5bd8001081a135c8039327010e421216cc83710e604fc03e80a30082235c263870d2452234c06c85ec8063011c439813f00fa028c0038571106e21cc09f807d01460044018862b0caa0774235922311a6235c2a180d985b24432018c87300fa028c09f8031002212f406c86d908e500c6020889b0022077432e833b11a6235c91482270b1600c416cc0ad056716cc0b981d3080a4f82023c07d0146011c16c80e508aa1b3c008862b09ae19ac2d9810f0ce60acc2a392a30d06150c1c680008567135c0e9827d02ea0acc2a1445581fa04a422a80410b6648ac26384ed096a19ac13e81d30bda05d4159c0bb02c6555426783cf0566172a22ac011098e1e9216cc01105b21abc35983ed00820fc691582230c12332c85985011ef2350a16cc011053a0b6431586cf02661b6493784d708d6000433584e323f61dec22a888702ea02ec0b182cf079e3b9216cc01124de00040c287b10266061e25e86c8830b332c28091b4808f01f40518185008e039607283ec808f01f405180470d9e13cc1b284d70bc200bc104866b210a3fd413886a90d7a19f411293272482104c1f882cf183e0002023c1290b66131c25a86d10b1a082413e81d32482011c2f64185800e00440c286af07da04a425e843f0c1a4f642d983e50c1209f40e9843d0a5605d4aaa8b40830b061436c81dd01b2488c25e86cf0a860d9426b820923f6011c92040d9898211ac2318209008204a41f291dd089a0b3c06c41858b6600443d8862b0676124c094820924820f3c13e81d317fe162a06cc83b06890116536866e802300440c3868100fa011405382d901b218720bdc8790e1903660088185030e05ec16c807d008a029c3408af301b11ad62298e4106351876370893709d31a0435a43518bee332c1518ff927c603a4989428b80fa171c0df890f02f221a2141c3eb059a27c206cc30301b1061e00886b3155a130a0c2c01109d201f4145408b830a55f2008c011030e0a0c3674011a3b2131c3f88011096a0c2c00385b3097a332c26086c70a02022c1a840118c3a004426388328c3b187400891d90d8d18763f88aad002204a40138041030e0114274807d014626bc16785b303ae4d3422684ad0dba470403344778b960ed62d988de830f018c0c3801085072ab400884d7030f1fc402285b3030e13a414185f72122) (ReplayFast.packedGroup 6 0x155427385a10d761b9c60484dd09762c9c2778001037a1bec36f9168837b01b403c417980aa45848e484af047601ac7f140d38d7a544205bc5f32a8212a2050c6bd0bc9011e30b84a8804b011c012801100fa034c22680a10f620004087865d0ef616cc18580a707ca1f9c23b862b24c202dc166410f8b66049412b40d3804a02840008453061601f405380d28143004402380a10b16004402385b3004a0c2c03e80a7244609f40878473022e472431540a18022011c3d885b3004a0c2c03e80a7011619740508492826740b424940d386160c22054d06d0d49022e05d816902ba23bc0ba82c72a6e074a023c025008e000422980d308aa011c012830b00fa034c054800108a616cc3bd82c908ed011e06985b3037a0ed401280d3061601f405481bd008e0a2c2d9830b042605e49db810f08260d942f784f3050204ca023c1bd004a022c1cc85b301a6022c012804704270c2c2a193b7098e154c2f785ec837b009404580d30b660c2c03e80a9002205a41099441037a4c549f386c705fe0a0e16a88f08427009404580d3061601f40b482c7152106f60b483eb061602a4062821906e223f41b085c681a7022c10980d300020094185807d014e05bc14181bd06a223ac0bc85a320a217b2069c213004a0c2c03e80a70b66034c2d1827d2446045c8e486c881a70094109830b00fa029c04580d31c0a0a2e2d9830b058e112c491817912165184490855b0b6609f4298911881a70c2c03e80a70b660a2c00880d307330e6430b92230b690e662d9853f008f05e42ad827d25de011c88c43618ade23cc47e85cb0f6a1e84484839911ee116422783612ad21e5a1ccc7b50ffe1ff448189050d82215a069cfed00aa46a48e4837f0e7e184c25884af0732034c071823d21210e661b882190ade0fac47988fd120a284c2e5858f27621ed485b89091056241c83c932284270094185807d014e084c00084530b6613240eb811723920e62264c00108a60c2c03e80a70ef611dc18582c888ef247c49187f71255084e012830b00fa029c04580bb02d2503c109877d00da3814ada86c884270094045830b00fa029c0b4940f04260c2c96a421380da1cfc2de8fed0c2e10ca036c0bb007630cc1b894410be2084c036824888ab0f94367444b8a7e477c2da4071806604e41e48070888f236c4a78531129906f61858001037a114c47b43b58b46043c36743098592247a113c6bf085e185c256415b84f6089a045c08b0d6e0094185807d014e4edc326830908da0a642f787690ca9022e045802502b6168c1c3c5090b6604948d780d10062156410c931903ae20342b6434581ce1672045c02501160e1c1a2888a870f0094092808b027e0c2c03e80a90b66237c2e580a10f6a135c26385ef0969022e0458025024a0c2c008807d014e0a642d9825700020e1c46f88d30b961ed43d0834511d24eec46c840511ad0e1e1a285090b6613048fd838702ea1e8425d859d0b3227542b684b5203e17f40a043458b6602868d784cd2a81022e050808b0d8502860128345027e0494185807d01420d262e383b4868b0094185807d014e0a641a4808b06890ffe25e84c087e3233426b43998d92477c3634387824a00b40659319001e00248ed84ac8693022c23843458c2e12da186d01b001e4432184c6170ce1040e14d86d902050b6e02a84af0a3e3fb485e8a3112b6408409c92de85b30a6c01b86d9199617dc22e86630f4236fc3a68a310b3a4fd46914299806e0154862425f89da082e2638672830712f4239417f815a082a099c5e10731043e094827c808f045c05685010691011600381dc804b011c01286b70f66011410c810f0d8d04ae43e86d0821f00b409285b30a1246bc06884cd26ce44340e981d70ada002412f855e808b1adc018815b0b4500c636686b7005a04942d991af0d8e134c10482db2219009601280470062011410c85b3021e18d42db829b244609f4099846c808b009410c80470062001c08780450c69043e2d981250a1203440eb81d304863de42b683a50972060c83b40458b660114323870d0ce219ac087866f10f20a6c2d9803500aa4b7c2578085022e042428d800103a605041608175077a09a44ba93dc808b0a6c2fb8ccb0a020a5c1c38ab113b606048919403217229dc0ae840302c5009602388370062004403e80250d5e029c31a8e05087e488c8fd852b02ea060c09285b30a12090c88681d71ef215b406880ad001e130c1d2845f02ba0a6492040258062011c02282d9004a04ac91181850bd9009601b8fed02fe00dc43f802485b30aa4312883700c616cc0b6802525861b64095849509c6012c9118ffb088e4d9c2db87cb0ae60494284910d03ae15b4007830d203219d44ef412b88da056c29f402580220092024c34d041219c2022c0070062011c024801102560b641848ffb008a0b3c25d870d217a14247bc84da861320dc2d9846308da13040928509019619ac10482db857a4aac0e942d9802209b63d284bb08e504ae41b803700aa3fb4257812b00be184c10b8023095602b4886834d0ce21c342f09327200e0b3c35486bd21f61932095c50b0cb9021e056818c80930aa441b801100fa02140008049010e1b6409591fb1ff605d41678045031a32ac85e8ad4831b05740b18ae516e9011641b91fb02ea29b402284b706ee4434335820917ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5e4069c02500a64a849f7822301a61b143b985b12096467c33840d3897a10ba054c05d001a0124012805300fa0294050862509463ffc306805f1146034c05481c3038e06dcac881e10e9200040b580e51202400c25686a90cd64034825900710621de42e641c78a5656446a141c3837a16dc0c78552837b0204ac8864c836f154c30f85b481531b5c3d080a921b5034e7ff801d27de3ab400087870ef62232050c02500a6068406987bb0f3e46247ff860d00be147c00b843d08261b143b985b120b6467c000865508c20282072c017003a3e7491640a182d623dc47e89070b1e164448481f90f862412024c00d00ba009418580450142012425e853f0ab6564421783230eda03920bcc4bd021711b4040853e8093009495081a327de432402480010ef61be425e919f0b6210ba024c0252542009c0a58ead14a602b41e78daf0ce2012492040a1804a1f7c05084130ee616c48cf8655254256442a140a1a7de0c8c2a1876d0215003602e807d001a018c05080a502f2131c28e84db0d8a1dcc33d866b096905e60138041004a170c9f784c70a3a17b404081e10e1a000423f816b040607fc47b811702ea4dea095c6f12a49028609581b702f202820dbc12b00ba0094950817909b61c340c7c773231505e6263800c8297068c1858007029504ae006805d004a4fbc191876d098e17b4085c55b01cb042c974400d804a039400680530342034e235861709ad0036072811500ba009407e80d3001a000409585ed267612d2095c05d004a03f4069800d000204ac35e89168257154c99d84ac801b0034050c4db2b2217b2006c025014200340b586eb0dea1cec38387830ee61d1451740a1814219ac0de817881a7009402e80fd254204ac00080d309b61c3428485b10d05034e06980a1895a028433840d38cd6034c0bcc4bb085d04ae0d190c9006e0c2c00388ad1e9d03f604f830b000e071c0e181e90595039602e802501ca014c0d084f30d8203f42a195910826211c02981a125de003c81684d681fb4a849f786550996104a072c02500ba039407e82410a86564420940fd81ca121c36d85c306461e8459f824109ae1db44da93950e3a13cc2a1866b1532156c33e856b0bb21784280850906ca4c4432a40e5a5424fbc12084f30caa104c050c5090475017607280a1030e03f4050805d0d8503f607280a101f9039605080250d9e014c3ef81790255028605080e5036e040c0c741b7836e0284072820b097a139caa084c08417018c11141b789ce02840db954107ae00920dbc0250343014c1f6418f804a0616029867281cb0284072884f05d2176402e8609234617bc346405da3123ffc01f85130c1a15542d0805c81cb0094050805304be139c050802500a60394aa083f0816f19ac0de40a1804a0c2c00380a103ba1f7c05b8471097a19ca05bc0250fbe0c2c00381dd0aaa168405b8185008247cc277800124de063c0cec4bd0a7d063e0128c45097a05d423184c12a7e2a220c2c0250fbe0c2c00381dd08d6135c24a855509ce420a0bdd08309ad02de05b80c7a5b61be205bd2db0ca9028605080b709da00940bc820a8143028402091f30f16028496d80250ed23d9462240a18b42155401280c7022a027c05085c525b605ec09a9563031d028601284870b42139c04f92db014205ec0ce959502ea0614228927d0bd906160c28848833b15540c7c4ef000106160ce818f0309067633584e7097645cc29f40a1804a4b6c01b86db02f60674050813502ca230c36d8487034202ec09a809f0616001c8a58561068e011c165419d826a059446181a1090e0c2c00391cf10e21c92063c02525b605e4279865509ce031c8b58542818f16842aa84ef0f7e1e7c1e384e7004a0c2c0038149033a0d9426b85e1018d05e604f8178833b00ec1fd819c820712f423840eb898e13b205bc4ed097611c2050c4d9097610ca044c4cd135d021e3b985b113c5011e0b592d6804b004401280470eb9012e3b986bd0ced011e012804b008e12a42f986bb0c2e19ac59388af0bde1792023c04b008e00942078c0903ba03aa025c025008e13442074047804a1aec02585f3010e4b0c0238b26810f009402585f30d76137436084a90be601f405386bb0c2e0b5459391a904e20c62025c087004a1aec3738c0901124b0c0818b2706b21254271804b005e47ec0ba84a90412420c00a92410ab602b457f4089804a137404380b70a721aec254866b09ba1b9c604808906b23fd416d80a081130154257851f00be12a435d86e71812430c1d080890df6564416d85e4811301b454581b7286208145f3408780fa00946048643005a1424043840f027e028c02084c7024e12f446e84dd164e56740a391890c1a257c6df84f700cd021e012807d010e029c2f98299164e477c2544087804a02dc35d86e71812084c0ee82d90db20aa4593835909c63fec8fd8089059e05d4254804b092a4a5494e80870df508ee35e87dc8427009426e80b700fa1aec3738c09095219ac0de85e50db61e8425d8b2700aa3fb4257805f0c26146c28f903104260d64569918e84270a6c9188141079618f440190b702e506f635e94d4816f01f401285c70d0a16842738555016e028c45282130d7502de012868509ce1aec05b80250d0a155427386bb181206f40ee8b27092a084e84184a8837b009434292db0c86) (ReplayFast.packedGroup 6 0x2c48cd92dd1f1e032c067842d08d6046c8be8199059e205418c831b105e0872069c0d301a9042e056802881a7034c32e850925b618b404080292ae6162a069c0d304320fac02981c90216052408c86650d6219ec3bc87710ee63e1c09183ff05ae406c76f92c52142083c21183d90bd2216442041239f0e1994358867b09463e6c16790a106320c6c9c582790b9a1a3c7c884290f2a41ec95c41198d6e1b1c96d86c32a9a294a085c17901ea042c2db85090052003c5bc85b48217128c07a8f870cca1ac433d877901a6086402981bd0102042c0d5933d0b860b3c18c90a104f21734a24868e8217119c072867081eb168c04086b681a7034c06ac6350a124b6c3048081005255cc29540d3804e034c19d865d04f6049c2848e5e81a7014c069819f025e035416782d722fa0ffa06acf870cca1ac433d87730ee21de425e90a106364e2c18c827904f6173438d8713069a1a3c7c88509005210a43ca80af0321034e25e810b01a6168c2b985b70d6209ec96d8319049a158a069c081074e1adc13d86b106320b3c99e811908cd002e8fb805300160fb4315816b01aa135c36783710a861ac416b8edf089a43dca5b92f68017014c0b580d506e200ec0e18493097a11cc02d800b01a603d2005c6af0f6219ac01d805b088a4cf416781a10572002c10281230045070e8fb81c30d66014c0b580d5098619941b8803b0a56156c7c7843f00b603d499e82cf0572002c1028023098e048c28e41c3a3ee05ac06a8371038e156c0e181d903c219947c792f72b221354260876d085e44bc23f853483c31b2415286c683b3004c24a86c916f213020e3c5a30b6a199435882d71dbe19ec22684a68387509402d805302d603541b8803b088a4cf416781c30d623e1c97b8319063617643b68271089a4e9445f839083871b1c80b800b040a008c09184e921421b42091c0270bee424414b850104e24a8c2a6806681ab014c06a836507da231c31540d581aa0cec357827b0f6212f4239805302464cf416793270925068693090a10f49048e02d801b063212bc167823881ab05ac06a83750d6619949a68d4308fe0b1c26193272b0a0f3c67d841d0a561db42ad867b11661a1c84140d5a3ee05ac029812301aa0ffc8f585731592118a06ac2c7007605ac029805b284a25049ff9317139a184430581130956008c230837f267a517c20b8263083a037406a92030eda150497b92e90b45048e3708281056213a44ef411989ca168411040b58232000402981230c561ec401e81a10cba142496d84bd010200a43168473016a162a0d0c13323ee162a099d33b0925048e00081230266068431a86b30a121dec96d919f0c12167c0408029035614ac05682ef278904ce091800100a604cc029944f0d6e00f428492db097a020401486c30d92168c05ac0ad03564cf48d580b48247000409186b3269e1aa43568073254214ac77b84c28267513c36741238002513c09191f70b45048ea2781230d8d046608c8053106e04cc19d83690cb904ce41b800100a604cca27837506d218d2099c8370d6e0da436641198002014c01d81330c561abc3d8877b097a11cc08c801b25424cf42c582cf03135374249413382660dd4359934f2a261aa403992a10a5631c42614133a89e04be36691eb0d8d048e16b94dc81cb13942aa92070026405a066c66b03110226091845b03ad01fe72d896312ce18c4228407da0961302025d12109a6012a03dc6c9015210fa020c30b000e05ac23d812f03b207f40d69570804b1dcc217401188a61dec1fb400d80f60034012801100fa1ec4315807f014a1abc0668001008219740f0858b254218b400d85a10fcd0106008800d098e1e940138041024e019c13d833b19961404608877b061e02242b540cd8022003431586af019a1974012816b001a0044357807d06060a0c24940cd8022003426387a5004e0104093806704e209ec19d803d199617dc28080cd026501fe008800d00f618ac3d8802500fe1974072800103c2162c95083170c590396008800d0e6e1c14012847b01ca18b4950858b2b2218a42e184c70f4a1b740a68183036f1b7401d837f212e1284287908725b20b0c30582e316a105363bf834281cb00940b58041001a00448f988750b1501fe008800d00f618ac01387b1004a049c96d85090c5a0204065858b015a003c0d18163079e4904249407b801a0094008805300f6197444790f904d901ee008800d01ca0cec01787b1004a014c03f858b029a000403d8dc30bc21e9203fc50900a6156c058959125ba159c065862902ea167c03f414d80a611ec96d862d013e14dc350859f234218a2072c00d002200940299163048e09b2069d2a10b1502a635486c500e501763da860680931f7c029400d80ba009403e800d009202a402980a50d9e034c2d180810d6e061c2ad821b0efa3ffc306805f087a1afc2d88c8f0ad2159c000876d0a0205ac07282e90f5a400c742891081a74a849f786b70d7e12f428485b10d923ffc00e856d1d5a1ddc00040a9801a012410d80250fbe0774050c1870d9d012600680250da20124029814c809300343688025098e1b3c120887c801b0174012807d001a012402980a5014202a406981b70386071c0ce9591044d071e01380250dae12f429f81e1000211fc0b591b30afa1db41388338838700940298222836f)) (q (ReplayFast.packedGroup 6 0x16842aa84e509de00040b484a9116e420a067c6bb00761bec2ad95910bca033c1bf810b000211f4097917d024612a4167859f0ad24c9c87b876d06b20f3c872412f88fa156c01d86bb0cca016c0ba9173237e05441e780ad001e008c254901b0d0e19ec3b690e507cd048e23e942500b60c2c00385f5065e45f419384a9029a0b3c134932706b1042e33281038ef64552067c6bb0df6156c33285c70d0a16842728c030d7617d425488c52105031e04d862b133611aa05ac75d13362c9a047c129069101a62d990be8027026c04e801300d2023ca59819f02ce45141af86f90a120f7c456810b2afd023e04d808f07c24f3c167812f018e142405a80810b46406c0078028818f19742db8671159211b2047c09b06be023c37c92db08cd023e04e8fe102ea119c96d865d0d6e16dc33284e522e501a600980692966023c04d835f018e040a047c09d07c24a6c17a801d053d01a6009800102e2027404d806907c206ac92182cf03f6023c2cf85c3019e53742db85530eee467a067c671016b02042da406980d2026c292888b016a197496d862c816b4db42db92db0ac501a604e93cf257e0b3c03480ce811f150ca6e84d680d302d403492db0b6d01a6272936d25b619c2009c09d0616001c04d806908f6004ca59819f15120f6c04793fb0f3e12f4219401380d200ec1858007024605ac23d80c5013a072418580070136004c1f081ab2486306c172888505ea170c1d087070e0a4d343be40138a4a004c0c1862a8027207c00984d7054a11aa009c187103e04cc25e80130a7d04ce23884b7092a420a009c1870cca009c18585a1097a0ffc390877521064a8c00988b5116e22cc28385c50582469c8b987b508c60ae445c818b1e0e087a091c09d224e0c4c7f04069a3ee027403483e103564f3c92182e5059e0bd40918000825f18ac2a184d7159211aa091c0cf0616001c09185a30f1e4d3c1d091850d5a120410085c30aa5048ea6e86c70982199427083f880d3000404e809b00d218ac2a184d70ce613949b6406980d2149409187b10266162a091c3ff26da0672034c81f1fc24afc0ba82cf016a01a4067c1890b1502d625b94dd0ac501a627285a100d213bc2d14069a6da1b1c33291728037186450b868d0a2a10ba005c00b00361acc03486350be6033c02785b30a1200b4951852b2306182492282cf221a003c80d84c280d31acc357812300d214ac75185c71d4618240b485f30b66199445b93c080d317cc2d980cf009e156c01d869100d21abc2b385011f1e10fc97493171fda1db425085130bb246b4a3693bf00ee182428e813106fe3e4c84b83dd0f561daa00dc00b016a048c00d815b02be013c07b812f0cba00b496d862d0926491488682cf0d2904be00581230036056c0af80b5006e03dc09781250d6216cc027802d25b6074c0ba910d015a003c0ae816316f20acc25b81a1248a55aca2f412f8d62199433882d723d60c641a682710cf2405c96285d9002608141e793c1169e409433740f7870e1ada05ac1230036056c0af85b3016a197407b858a816b006c091815b02be064401b85b3037a142409281c30b6a04bc068835b0169070e2d980f6837b071c2db41918b661adc07b85a282bf013c3ae86bb0c8619943588037032219e496d85d90d0a2a5c92282cf063209c425491eb202e4b141ac8205079e2d3c0af41918c861bec0588509005a4bcc951415b8036048c09f815b10e606420d0c999133a13ec2e585c70dc21ffc3f587f90ade189430d8992832302ac0de81a1228a064446b415b803604fc0918643081e049c05592db11ae234c0c886848037048c0ad804f1412070c2d981d90926078400d858a83c31ec42d992a30a02078419d8ccb24c2401c2ec909083c300bc103945083b3056c09181c30b66282402781d900373a8c00d85c71d0202ec0b489f314360b1c11b86e100da08c457e41d98b660fac0ec80331f0e17640f48371016a07842da41e9825e078685592a283b316cc3d987310b461b1c35c855b05ae159c87b85030a0e405c1ea92e9041e445a0e3c55b0ace14041038f868387056c091875d0d7612a401991eb06b20dc405a415b8246070c2d980ab02b63a8c0b48c5482b702ac01d81230386056c1b885b3038e18ac09481d302ea3f840c141c7838e1b3c05a84d6838f16cc09484bd03a605d47f086c9016a13020adc0ab038e18ac094815a838f02ac2d981c702b61b3c2a1855b03a605d47c78fe108d5056e2d984bd03a605d47f0809108c600fc0ad41c78b6604a42a185472545070e3ae86bb00761ac420780ab03860d641b880b50951070e13d8319097a0b3c95f8b26819f17cc2d983ed015604a425e80ce837b02ac2ba41a181560d220c8c405228605b2097c5b523d615ca091c001025e048c2f986b30c6a16cc12141238002048c2d98453292e1974a2786b6825f000409785f30d6600ec0bcc5b304c21764146412f8002048c2d99379221605d40978033009e16cc0699380825f1b3ca27862a82471d74a2786ba823718d401685b325b646bc304855b042214aa08cc0ab027e234c439840f01ab049c32140d3859e1ad2067c43f295e074a05ac2d70d623e1c18c90170bb22452005c0b500a6072400580d30d9e0fb4315865525b619cc0d580cf0a86294caa684d6819f4b6c33286b10cf200b433d85090ab6) (q (ReplayFast.packedGroup 6 0x49fa085c00d0526042c08cd1110155042e0068103a5f60a4a07cc00d0f421b3c149800109ae19ac07c90a70d524cec2a192a10d460be405540f9801a1b3c000877b05261e7c3dd80e5081e16cc97580f90a860fb40da917e81f3000418582c908a611da072d15d0356170c9638362819f003420985b10d9e0a4c26b80cf07da4a342e5958d0a8606d48f240cf8d9e19ac4578412818f05b49d281f5000102d60b6811881070efc05a9071022203949e180f90872163c04180cf018d03e62a5854d1389039652585511305033e00680b5077e4f0c2c780830e6a1cbc393872b0dde1c2c2b7907107360e5c1c580f9086a033c3dc80e50aa22c645b5834b07521d6c08187990d02188c32c862716d21a2c585810b033220541c1860308a1042e0e48f4912e1040e0068897102e066457b81c90f2628a2072c9c70f6e2712067c435019e26ac4e389c513864e9c1d586391441033e00684350aa22dac9d38897102e066457b81c9039628a43c98b36818f003421a93c30b1e15bc838839301f213e43a085110b96004c01d81c90d02044c0cc869f0baa206438488990eb21e6205ac9b30a8a151c4e2408396da15444e4407981de03c405c951880ab155c2ac885280631b8403940298b661792009c00900160cb400183330a12004c0148031064a0494147805505ee0b0414d80d106b606041228357060d015601685090b66049495183eb0e660b7c8cf910d01a202bc1ae84a5264e561416e82e128864eaa018c0290026002c001833300121b8c196828f00aa15542ad83210b5e052c01882f680ab027c01b805505ee30d48b08247059e0ad42ff830680ab562c18383531f1e0ad2014c01307d6002c0018333005a1424004830b0526049c0148325014604fc2d983e525464b6c06888df074a172c3da910d1ffa02bc7bb40298016004c001833300121b8c19680290b5e00c417b814b25b60c82018d2db0642294c1e79585094900a614980810665004e005800306660024196800100260c942d98243051d004e000833305e21b8c147877b0f0a544c8cf92db060e09ac2cf83210026027c01b953510b60cda009c33300020a3c96d83210ef614242b5855b0b5e068c1498029015a003c0b18be70949000e00580090dc60cb400180130002317417b84a501065612009c00b002600ec14781790649000e0058013064a16cc004832d0b5e000c018828f00aa0c1cac582f705360d5c9f94055851e19942ad926f254614049a88f8f0bb24d3433e82b51fda4b9c135876d11a2191423e880b0e46163c2e340318016004c2d7855b064a16cc00084ef051d000e2ad83250b66028c149812907ca15a4226876d097a44540e992a3056a0c840ba850100620a3c3b9826b0006131c183400386fe0a4c013803b05e21b8c00186dd0942425c3ce876b1006167420293f111ad00c600092eb051d004e004800b002600c4149401380160cb400992a1064215542d0800905e21b8c14784bd056a13bc0008c5d094a0bdc02a83070d564a4202ac0bb1f06092c02a908716fa182c450405582ca02ec01d917b04ea20448c240138016002419680130063223c87c8867060d004e2d7855b00760bc43718293004e0a3c009800108f605ac018830700061404951859f0b4216c4190826b1f1e1b7415a814d036d00c633286ab2b160bdc3449428800700ec00980010cca49bc17b84a10bb219f4001876d23a20f3c20d835b106a1292009c6650ab6040a004c00b02aa0cb40048013056a00c405383250b66015414786b10cca429c045800080ab002c196800900260ad402a85ae80630554018805589c212542ad92070949002600581550e660b7c19683330a1200b402a83250b66049496d91af254603442ab8559221a074c0eb856d001e002405784270336116438b8815105e0e0c42a87ef097209cc300825a80ab0ccc284815500a60a4c96d8321010200a42d780ad1d5a0004a27828e8027002c0aa803b0026029c19280b50b5e031c14980551d024d947fc8078818f02ec2d9812907ca114c00081d302d24a1a05ac55b016a0a4ca73911b26a102d62d98129098e4a8c18385010942332c2ec8ea705ed004e0058155065a014c14980a5002600c62d792a106420394252401380760bc437184c7060e0a3c3588665289e4bdc3b98f87000209ac2ec816b08fe128444e89030a024f0495183210b3e14cc96c82032a0e220c47d81370c9648b41aa400b8016004c01880b5018e12f423980c90d9100c602d800b0026026c067813f024616cc0858873004e074c0ba85f522fa0c9c167812f0062032432e830d092500c63d886b700621b1c284910d241619b415f412f82da25da091c00b0136004c067813f0eba190c091812f036a4b6c342412f8d76048c0a4809b081e049c02d830b0bea3f84197917d064e0cac4c292db1302264c4ce83ad084e1ab42329581032d048e04d840f01021bea067c05b019e16cc08583e5025211340e981750bea45f419382cf024604bc3d8849328aa2a2a097c0c90d8e2a2c33694d68247048c00081330f62162c24992e90cd64c9c3b6812f067504ce06485a30d8e4ba4336876d025e48cc366412f9f3e2e24872412382460324975858a8247168ca6e86c68217026c36780c90c55033e009875d0d76033c02d8a8b040a042c66383cf248212a2085c5c70d0a) (ReplayFast.packedGroup 6 0x26c029869901c2039c91f40e18b8e1f22045c3a1055e01363298efe8093003400880370136014c1cd8049002601340dc84a10ff648fa026c0110092038401b809b00a6069c2e3808b0e8e03e4008804900990386083806f0099022e1cd81130b761482026c39f07360e5c1c58a09006e0ca42504049801a004404d80090022026c0298049037248fc0088a09009e0424086839f072e0e2c01b84a1047a348a024c04919960e2c01b87550bf21282024c011006e026c02985c7009a044c024404d806e1284008809b00a628242e3804d19960e7c1cd838b006e013c119822d11fe4d6403b81eb14ee042404b93170d3629ca026c0110136014c6658037009a06bc4ec80bf288e0574045935902e63fbc1fe8805141a1b9446a807281170e5c201822b21fe05cc07092df0dfe14847ca404d8022026c0298ccb072e0e2c045848905920f8c0b78005009a51cc37283791009022e008809b00a6332c1cf839b141200dc027946702da4d4447f808b00ee042497381eb20ba1602045c06f045a254a026c7db00e501269408746805f00bc36886c50a3900be36586bd0d650046006804900a6055419280a7002616cc340828f276e09ac008800f0b5e156c95192e9235e14043b88037066602142b787a1011600bc47789090f22224c43d804d089a116438787f90afa03e682184a0809b075c47b8117081603c2017c00d0092014c05383250b66004c3408155051e4edc008800f0b5e4ba42ad91af0ee202142b7826b0f42022c19980372546140401781d7022e15248e4804d081a21846558446809b247c3fe8928805f0034024815500a60c94009828f276e09ac053800f010a1e842b785b30b5e156c8d7833325d21dc495180110d021ccc16f804d125a1e44448882d185e1d7c48d837105ee00bc2ee8bf4809b0034024815500a60c94009828f276e09ac053800f010a1e842b785b30b5e4ba43b892a30a06141c2ad91af00220fac340873305be1014208804d0ebe24fc4a393bb0f2219ac44882c7185e2bcc18385db1f190136006844f08b220ac416883d20f2203c99184990cce252c26a904d0fc2083c80d82d3016605dc28b811f009a0402045c8fd124625ac208840d0f22250c4a88891105a1d7a042c00d0b5e0c942d983210b8e06fc0be890e801f003419285b30022029c00685b301160ccc0168125235e44340e984a509a602b400781751f150046006832502aa0a3c000910b00224bac0ba83cf286216ba025c00d09490126006828f001a012c17b829b0092021419980f90bb2042c07e8289262503f6006810b00960bdc04280f90bb212940248333005a033c14d81c90206008410282bd079e03f491380d10b5e0d6c12282c102e60582085c00d010a14241994103801a012c17b8035004600340248085066603e42ec802d00960bdc14d81251d5503e600680850666033c02486790cfa03e413587d30fa2075c07ec125009103e600680cf0cfa19e43bd8001094a0034354804b05ee0a6c58082cf00920214199802d06190216006804b05ee033c14d84a5010a000416093f31f3e1764102867d0cf2406c3b986a9059e2c041354085810a0122025c00d0092012c000877b26720c8402a832d01ca09ac2f591210a02134ca7c935081cb003485e94d90949015600686810025012e0068013001a1294006804b060e4b0c15a83eb00921ccc16f866b0412406c9e99241059e0c8421590bd04d61dcc62191210ede3de433e83d90aae1c642ee8842809700341f58049094a19ac00685e1005e19f43b887790cf2562c196804b04d60c2c39982df04124a3c80d8225248209fc13b862f059e10ac17685cf217a208c412832124d220bc42a80550a0a4e12067c00d0cd6129204fc66b04122a9a024c00d064a012417b9163056a2a94006804905ee091c1924049801a0c9404f828f001a09ac00680cf060e012400940cf8ee6178435e867e813f0034192809f001a0ccc00987df25b603f4190409f801a1ccc16f809f0b86004c1908681051e090404a82b4813f003409a8487013e558c4538203000205d40b285af029e129205ac5b3103e159a049c0b50caa024c19840b5801a0a4c0498013016a016c7ff84f30d9e19cc2d0803b0aaa033c0ba80e5081e171c07c81d30ace14c42c481d50ad243b43c6844d0eda104c36d880681f305d402d80ab2232333449181d30a0210dc22182c881cb0034149805b0d9e00ec3cf87bb034a06a40cf854301ca424c8ae84d701f24cec00040f9826e00ec0b5846100f2080c5a584ae81cb05d40f281db03be13bc977856713e605fc00040cf801a1b3c33985550f3e0a4c3dd8fe122fa516416782f905f613bc1f680a90156000485a816b230a0d949948bb8816b1b3c339855508d6125426f817a812b137c28a85a10aaa4f4c17385850cce19a48c190ed0ad210d411f92bc812700340098093001a195414980b50826025408c800d0caa02d40818412816b063c3674095801a195401685090d9e0a4c3cf87bb25f6025416784d72036003c88680cb081e2a5c08b8c18812b0254a0281b50169024e006879f05261eec01d80cf01f2042c072800d081e16cc149915d24863a8c2a1855b0d9e1e7c1e387bb22321404281850701260b3c93a84d7074643dc80d800f041a083c977817707a5024e04a809302ea49b400e81d306d6)))) (q (q (ReplayFast.packedGroup 6 0x3fb498b90f5034e12ac2918fe32186044496f8755012e08a434c869d0f8a01ca01ac0350125034ea128432806b00d401980e90026002428092690bd6043c08d86a9236a004402786bf0b66034c87d411b88a600242808011009e0c6c42f82cf248a16cc95185a2821f00242808011013601cc36186a910bd03a600485010022026c8da86b2806b00d41f581c902e6004404d83eb22c900d61f581c9002205cc04d811b07d607240b9803501d20724008809b07d6114c4f6848f0f6a01cc3ff815c81d3004404d83eb059100d622983eb039205cc074810f02b600d4008815513d9056e008809b05910556027809b02aa01dc4f0915321dd055613883c1062a0554244410f869a004404d810f06e903a6049801101360fac10c82c502b6072407485c702e605762d989f282b703a410c801101360fac1668009034e4f0c0e485c70b6627cc56f80e30a762662074c013039205742e587a1002200dc027809b001208641f582cd02be03a439387f3207a153c0a38cc70d3e05bc4e689eb01ba008a074c2190022026c1f582cd009e512c0e480370012056c287816102de1ebc074920d00ed0586027908b198e491487f86fd2429057e027944b006e026c1f5815e82bb004c008804f2896072401b809b07d605740afc48921de42020aec1c90022004c04d800904320fac0af87870e4e40f43cd854f028e4f14166816f13e627b40ae89ea82bf0724008809b00120fac0ad816107d6072410c82cd02de057a0b0ca4f198d057e3d789ed13e6057607481cf12ed056e008809b001208641f5837d02e60b343d74155859e454a0a8d4cd00461c241028be72909041644e84d4801b406c1029007063217640824003801a000a005c00d0015004e0068012829f0034817414d801a064a0a5c00d09d5050600687cc826b00343994133801a1b8a097c00d0335048e0068196823f00341764119801a066208bc00d0b5d043600682ea821700341994107801a0cb2081c00d06490406006832081f3003418340f7801a0bda06fc00d05e1035e00682de818f003415a4075801a0a4a037c00d051d0136006826a809300340aa4009809a332c02486d126a2176400490070969002602693510bb2332c00880490136014c26e851d0da24edc26d80090d5201bc03a4049806e4bfc024408b87d2031a03ac7b5158201ca024c037094201bc0088009009a332c0248a090136014c027808b0d521b9406f80f700ea025caab86a70a4e30743cd81c109fe22f203ac04d0012004404d80530092332c03780370942022c35480f70dca013c0808a0905fa1a6c93a8519218601dcabc807501ae19fc3b68805200e19e42cf83850ce103de2de90070ef9037e008809b009a332c01b84a10be20024029804f0c9224bc83292d10d2e01dc0568cab072a55ac04b8117017610dc0ba85950b3e074c97786fa8117013c08085f1141200dc77f8f7118ce146403b863f14e63fac497956b012e02f421b87a7117901be0088009009a332c0248a09006e026c029804f1f324c5c7f6942500be184c250810100de275c28c83a100ee430cabc83bd0116146c45e87a71182172c57381c50ece0b240b9800480df184c02f80110136014c02786a90dca4b4434b809700de16442e3406f8022509404d8053009e01bc28c83a100ee430cabc88050eda01d433f80d78d7603dc0c840758022026c3599007098501be0ba80110136014c02781bb0876515c84684ab0eda08f41188077022e035c2d6867f0d76169c3614009801a004404d800880d71e8402e404d801a03e40378011141200dc0278013094201ac923808d11fe013403a406b801a00dc008809b00260b1c25080f900de28240278101020601ac35386a3034e4c5c83f945b00be1b942c893fd10521f241e188aa80d70034008803700de004c081804f09420404035903f01360b1c07c804900a624f48708b4301fa171c0da8b6528960fa406f4103809e026c04682fb2021040601b90370e3e2a6403b40fd81fa265c571854915b103f607e89950a7a2b7207ec5310a5e267a038c73b00e20e8207cc0110092026c16380f9034e149c008809b00a6171c07e87b500e61f945a140d78022026ca9880d681fb426c56f852d15b503e6006801100de00dc009873d141223fc046809b058e1284224804900a6013c0da85930f4e1e84830931701c201dc4bf80df212e48040a0816d077a001206fc0110136014c02795570ba2417498185fb2ad61cb406f800481c3004404d8c6d0c92555a037c00d0022026c00480370942004404d82c7009e025c17d94630022013c01b802300de025c83480491412026c029807701c243d407c955124ea0f0c1e58cab247e022a07cc011009e024404b90690136014c36b86510d36172c4bf85990a52283451d8af115da2b3c3e1868c81c300440278097059e026c029806b01c21aa434c869b068a3f8c07c85c7147503e630484ed216a0dda070c011009e025c04890690136014c77f927507860f2c04580f9247d022e008809b00a601cc2d487b5141901be008804f012e0bec04890690092282401b809b00a601bc2508d3501160aac1e0806b01c203f403987b5005e17245068aea81fb00440278091012e026c029923f006e128402480f980d6004404d8053009e039c34e85d1118220a457385ca81c3004402780970092) (ReplayFast.packedGroup 6 0x8403282c7059200340fb81ef08350036017803d2406020c20d81e70146049c31a86710d6e1b1400640a38b6227043b980f481070f143ab8c2d1995019603281ed078a107c24540659576106400040218e3a1e0a002d29b004244440958e2d000a07dc0f893450f910016946929b0032444401080670f061ca437786f30dd604ac71687870eda022ca5a82fb289600142cf80da800b48440d58005058e105463c85990b2e0c14969810920921f6c3a5863309b5001600281e70f9100860d594b505f6512c90880210b861e8484f859b1002121403286990dae20e408a4021803248440498021005f1934040855280434a6ca5a802103ee07b44ee869b1219008694d80190356019c045928d296a008434d8877058e0b24017841b03de0652017c22f18ea1672010c019251a0084164817113ee27d43eb89ec8043019c00c808b2536008420e81ef14661f5456887d915ed0086a5a81cd0d3a06ac864929b0032019c045928d05f6512c163803d214a00842fb865b046a106c0f785b111a9008694d81ab01ba00bc0f781e7082200841e688390105008611b8c750b2d0066033929b296a0bec0d5944b071e55fc05f942b003207b423090ff14a10066a15838f296a06aca2580672afe02fc93a93ef25364844049928d003207bc94585970d3a4ffc6554019874655fc0608021003202fc0a4856f14a243fc05382c70802101c45e824907920a8405180dd8dca00bca8f8a2a814f0fac0e489ed1396109c0918815102e20bc42592b3014e1e0c3948e2d0e3a27a44f789f70d261f644bb81f313e5029e4f6842113f2480c3e789f680cf06ac946929b0f4e444494581f703de019c52883df0ece000416489f913f627b43bd87bd0d7d019e033929b0f4e4a2c0fb859f03564844049859d22224a34a5a8c75014e008c01e803e814f0b3c10280a70eda036e8cf92e90b6d029e37687a7290a0f3c05390f5056e0ffa053c6e50e9e0734051406780ce4a6c3d3928b03de07cc88887010dea52d417d944b23ee00ec03c878707c65212033d29b0f4e4a2c0f781f703e6167c0d587010dea1bfc376859d22221bf494694b5059e140424d849d0a2247dc03386e50e9e1a7c7b8851f24ea029c1e682710dca036c01781cd06321db4359904b0985036e9518552814f0db406e8c6a80cf0bec87a907119560e2c08980ed185a085c115865f0d32198a01fc0a7251a014c25e82230d9210bc23180270d8a09ec18c82cf296a00fc0338547010d029e94681ab00a645f49ff907f21ea4b4414082b1058e296c01780a3898e136a012c0250d9101fe053807f01450346209801b00a6179205ac13f090502be4aa8a6880a701fc02940ad88e2169c5934095830a01fc339408d80c604fa045d3a307d2110404b407f8136004203bc4bd018d006e049801b0026004402780770366072401b8a0900121404ace81470b0e022c35b92690cde06d409d92450ce213e44af82cf2276144403f834c8117072401680092b3a01dc0a48011006e1404027809b24d204942d9910d01a2074c0eb919f015a02bc0ba8427025e008c86c8815242a20bc10c84b880ff1cbc03840778012051c004850100ee16dc2d992a280ef072400880090a02013c04d812501a20d6c2d991af03a615b40eb881f02ea1db4226944b01164362038c66b0576406c1e78205288e146412440358cd600cc85286c11f1a412c2ec807e803716cc00980930022002428080350002006c751807700e20024008850f009e00cc852850d0a0201dca2585670ab616d42d1856d093601fe3b681510172146414b4077a5461e3a038c01b012600240e480110a1a013c01990a5013600d40008071210e1e9c18f807f071204e42bb8077206e025404686a70bbe1a8c98b81c50dc902561c5859d294e16641aa81c50b9501fe0088033009e429418f807f05f6023493a8217171901fe0048011009e00cc85290870f4e512c04d90d90d4e2af431d860f20d6099c82f407181260024008850f009e00cc85280350002006c751944b0dfa01c401180dd01b602e404a807f24da49d430a8fed0bae0384137407f806a00040498011009e00cc004850f00363a8c37e80710046037406d944b01360b1c1f4807e812b026c9c093a324ea0b1c03fc417083e11e43c140718dfa024c00481c90022143c02780330036512c01085d30baa08547f68071270201fc9668131012a10f42e587530b324b4c32c40958022013c04d825d00ed01fe004838b20e248fa038c0111fda026c1638009009e00cc852944b037249b483881390aee555c046892100e2235c29e89288037024c00481c9002214340278033214a140401a80010b8e03a4290801b016a05a405d8e81049606cc8e6807f012a25a410a9086812b0e749fb407f809e3a0405d8033214a025c7ca8c5b0dee485200dc09300120724008850d0b8e03a4290850f009e00cc852809b00fe0a8c2bb805d0bee29041488afd00ee11743a990870262038c32f90570d2e41a421d801a80ff024c00481c9002214342e380e90a42143c027809b00fe43640ba90c30eaa49744db407f812607242e380e900220bf400481c90a1a14842e3850f0d02013c01990a50136430c3aa810f0f6a01cc34c807f0e7202347ca92750efa170406980950dd1043e37284910b5103a6004850f0a1a0044019804f0136)) (q (ReplayFast.packedGroup 6 0x1fc58286d510ca21ac409884d029a117c04089a480ff003c213809b061601dc03f811f104e208440b8845029a262c4de80818746051203fc00f084e026c185838104a6117c54f8845211e204c0a689bc80f3003c038847d07d600ac030806700261b6c17c86810b8e1ed41858a49148e2914212804100ef1b54432886b1042213408f838114c501c600781750616001c00986db05f22b14030809b012601c425e94ef00d22c9a03ac87301a901c6007806102ea026c049806f898e01ae03484dc80cf16cc2d0868480c3003c02cc19f2302002a026c00f07160e5c0d7898880973ff435b4049801e25a44c44045a62e003a020c00f01360102021c00502da00de015802f006d00f6106855e806f52ec0074033898e006a017c00f000a04ec01581b521920e3c86c82cf05fa00bc01980ab1fc20452019c063006e002400d84f90d7612a426e85f30cd61b047fa90a706b20004aaa81470a2222f41b98070805f003c0158005036a436409d90c9071e43d46558eed02c600bc01985cb278a47943208dbf001202ac49185b1005100ce00782fd000a01ac36b874d24ea490c4ea80ab006e1a7c3278d22805f003c002802b036a436409d90f519563bb40b1803305f60bf4864838f005e4f142e586d7100613145728489077202bc0b99071007603ca019c40923e900be0078005027600ac87a8cab1dda06d40b190d905f6163c320869b0d3a479432c86610936127c2fb946302861f22015c00f0056016c04d8115001e00ac02b805b000a002c09d90e10dfe0be400e86d917a2003c0da816321920e3c153818d21fd00ae007924505f2004a013c03314d5004603181d0801f00bc009806f00b20134025800f01ee0fd407c8011020200ac02e401180260164026804b00de00bc00780f707ea03e436b9327059e1e84352860d00ed003e0138011007a01fc0078101010a4b6c0b4810a804f00bc01e810307ca004c02c804d0f4215bc037804b0cd60044017803d020601fc013800f0d02035c09a804505820124227845900c2031c85980f9050a1b047c68043209642841a785db05a61dc4168886f0706125c2ab81412105018625e802e808b086402283eb125a24742148761273a2244416883f07b205242ad816d018a0dc448d83a5270901162028403081224b448d892b275255a425c4011809600f4081807f002204042d38c548023004401e810300fe227402c804d002601bc340802f0ade1e8448484bd00d205d49a388950296420c2ad9033022d0046008802f007a040c03f921b021500f6009802f007a001402c8067009900f6025800502021554007803d008a042ca14876d0601011600292db020100f6002810101ee00ae009806f0cd60c2c01793d307ea031c02280f8801f012c037800100f24cec08b800f000a059408092db0215003e0078011002600ac025806f00f2000499d8117019e1dec01e8059009a037c081817329c2040485e82cf05e60ae415d8205079e0334845943101f206c40ee80608057004c000800f00de1dec02c804d01ee00ac08194e101ca0402007c059009a004c03a80f900ba001403c800f02dd01d6024806f000200bc14280750206114c18e40798022012c0008075020601bc3bd807f120e4cec08b8f89017603040858e2d016900ae002810100de1dec9e885010096004c037802f005619ac1fa809f27a603e42ec82e9018d01d6000800502021554188806e80cf017426380f880b301640818005020216942aa806f0ee615a202cc01300de037c01793b70092012c05b80f903ba01da021c11d0085015625e80928083131c049403f836a4f148b79430805f004403a400580a6001403a80df01ae04cc09a856f009600bc02480a500de19ac457804d0b8600fc08b855b2676000423f8055020e1e84040810b02d607fc082820311de23dc4848175035a44bc8c282c708461e5c977824f06e2224c0598d4711e500be002802f022e00fe00292a10216004c9f7806f031e0132017c053000a01d40178081021500be002802f01f2014c03a804b0266004c03783f52676564407b8001009a50a423d85c30db62cfc3c08a99008100be002804b002601bc99d95910002013493780e501ed006607d8118801b003459883b7135900361d783b1137d0016009800500b600749469211001a4444049802f00322c840f792c7053d00be0d5928d22224844049800d000a016c00e85990f4e1eb4abf801980321acc6a1818f0c69006607a802f0c3e0ffa006d42b2222001402b801900ce00fc2fb8059001a0a82033c00500ae016c00b801d03564b1c8818bb703e607bc83880ee807f48440499111007d0066908800500b60452006c0070e86086c30f8748800b019c946929b296a0beca258005254200ec04590a52222003400c81f303ee07bc078920301060b1c051807900021e1c1f789f70a9227ba051c74101f9020e0788bb906e21d0416480fc803300348888005007642940d580672542022c946929b296a0beca25859b230a00645dc81ed02d6000416487870f92480c55d401980760bec00c40658e0602f49b8401989421664a3185970d3a008c08984fd01cd00368888005007642940d592110126019ca5a850d093650ac843907f007e5334a4780b90d3a529a002d29b035648440498067296a0b3ca25928d0032022c00290db2406) (q (ReplayFast.packedGroup 6 0x12434c869d1e9601cc02087b510da3d32018c0530229009e018802700ab12f400d4035800a029433d403180a60152013c055004e002626e800900261aec60486e700620d64254866b00961b04286850f0a020084853800100da1bec2ad856700ce027c01a40318d76012c1dd84a8804f002400986bb0a02012c0138359010e179402e86d721f60b3c99384a8804f00842bb8009002614043738c090546027403680790df6009c2ad8567013e019a007c0d3001d001e003803080f7001c03d405d800e0172052c0070151028e11c800e80a3001c0284073800e01ca050c7c7001d027ea25800e813b001c5cd409b952e003a04cc9d3001d025e00390ee8123003c003933c811725040074085801e001c86c4083999a003a040d243001d01fe7cc800e80f30a440074077a57e003a038d0f5001d01ae83f800e80c33f84007405b800e02aa02cc097001d015e02b800e809f001c31a404d800e1822025c0070be5012617e800e808f001c28e4041800e0b2201fc007087d0086027800e803b026400740178122003a005c05b001d001e009800f002e007400286e90096002c2b1809d0616001c04d809323262224963918122ba015c25b84ed02ea0fd41bb95710042207c01f8000803b003c024801d164e004c87a804109b90076009801d0092011c007801708e20be40258c4301b1011e007809b05f243d4035401d801e012c064809b0126012400b800b0ac6162c29f837b0f15005e007809b012612f400b804d00b2018459340178026003c04e804d00b2157418580070136024c8c99181003a005c0ba8071007e463400084bd001e034c2369093026e011a038c00f009a026c445404d801e0134009800f013643d402c809309a20186007809b222a024a02cc00f0096002c024853f00b6016437d80c90b56162c17c809702ea003c00586fb013642fc0494059801e002c024853f009b3d14009404b8026003c02590f500821b42025c00f0136028201fc3d102a5008600782f90582464419e911f08d2530a006c38b24ad002e0078059001e012c030800b0b3e00fc506400b801e012c000800b00c2026c049800d009a032401084db0c5213bc25f82f90aaa10bcaae868c80430034025800100c2002c0268457185607541e7817528610036025800100c21aec35f80210aaa0034361404d8bca137435e87e68097003c00982ad001e012c00580788097003c00982f900c2026c049805b22fa49140ba804b00e2003c185800705f25094026805b248a026c1c680c3151501c60078061141a172404d813f00e2179432191a10d75012e506816900ee012c35d4077941a01dc7fe85e521da1a1203bc64d21da19ba038c00f00c2026c439807112721a32038c00f013621cc2df897a8017003c1858007001622240094049801e026c02a402ba7fe003a005c02b0015003600781b5000250c422b87772911002e007800d001500862778a110d7d0036007800d00c228342e482f90db21a8c007830b000e0be436c8ac500c23d0c82c87e3004211d41dc800100920cd450f4049801e0be436c8ac50682195c1654021801e0c2c003846f0f52183c024400d801e018450685c90c4a0c2c003809b00261a0417c86d9158a01340069203004201c4965807680e3003c030801305f21b64006802101361724506830b000e2b14026920300e21a04049812902421c5438885e50d761dcc5848b33029e094c12c8aa30c9e2d5203bc9bd134a26b44d480771381008601087650d4501de21283f30fa601da038c093074604b40a289ad074a26a2006c00f0616001c00986d905f22b140268061141a1724312809b012601fc2f2868d0aaa04a40408071074605140064081801e018435f830b000e1b6417c8ac5009a189404d8b57137a04fc0a283bd018a2c54277885680ff23540ab812b25621d9429193150f061c9c3a34071801e004c17c868100c228342e4809b01260c2c2f2868d0d7e1b542aa812910ca208403887ed0ef2141c2b24071801e026c18589bf16622c1c84784251542094c08f4061801e0c2c00387b50056018400985c70d020be436d8ac5009a019c038807f21ce020c3128085206242ec3d18b5100920e8c3a680811016149c81e8789151a1c2c0458b31160e2d5c21282530daa047c410886481171fb45a6852f168d021600782f90d02026c049830b049e0a549f3860f05961a9419f8aeb13322ba4246812d0c0a2bb2041c00f0136018400982f900d501be0ba806e80d7003c0498115098e45f40ba806a80ff003c038800100560184033830b000e004c36d82f9158a01342e3809b012601fc02d917d21a606cc0ba8969206255c442e808100d6020c9ca895909e21a8a041c6db101620243cd915115510206874860d0e9a196c8a8880a80ff003c00986db05f22b141858007043201c4015806100ce013434085c70f6a026c293807f0c4a43a414e8291206242ec3d1916f00920e8c3a6880b207a1e243a38a8d0e160dbc09f80c501022c143f68b068103094c143881b103a2084416811f06ce10ac586407f801e01e604d811480e3003c04d809300f2131c007801305f201c4015830b000e1b6c562804d22fa149c23e83eb00c2019c34085c70f6a052403f88c916562c0c59780ff08621b544328813104204bc08685150af615fc84186c880ff003c04d830b084e) (ReplayFast.packedGroup 5 0x3400280030036003c0168001000e00242c186fa801300240064001801a0014000800902d9001e00680050006006c00386fb001300bc0094007803a002400680050006006c010800f005a026c0038059059e0c541d987110e2a03442b780b10ab6466c8399383085a006440a88190706226412a8251273a005400987a11175000e004800d000a000401980110bca00dc0b6800b0005004600680050016000400680050066004401b816d0005004600e8009001a001401481d68007007447b800d01020014000800311a611e401a400d80120074006801100e61aa401581e3004500360188027008a00942aa92db003e005c0068495007100460048010803b00740e4801b0066007400d8001039204a4046803b0086234a01dc01d0392000400d808d011d0076004803d000a0074008c01300ba004496d868c803b00f401f801d004a009c96d803b004500fe01e800501d64b6c01f403d80821a14007809b005a1aec3888013005e021437d84a9059e14242ad80b120e64c9c80d856b2736032c07d803c806300740224009800e00c400f80470012012435d40478062007c00280468063001c3b9818f276e003c018866b002d01262dc8088808f4b6c361404580361a14020d2db001d00fe2638022807712ec0064003800a234c00188f68073137c841403580c604f2019c06300b5007600e8092804300840494031806a001a015d141000d009e03f8092804b001404a402380021c3200fc0010d6d005e000867080230004326400f8002190a006c00108d9002e000806300e9002600d86ba800f000402780070096001496d804c800f006c0098055007e01c426380468007026404b4001804e002401f800b164e006c031805b02520004231827b00d205d42f18016800300e4004802700162c9c00d806300b600fc3b18007001e000c1f2806908a605d400085f7010a005c1b88049003e015ca5c400b8012009c002800700060174364807b004a01f2004c00700e2004a003c0270056001c005800900c6016c03780608017114401f86c10d91001e0158027000e11440198b26800f001c015800900c6016c0488061059e05d4034804b21421372004c02b0012024a003c02b000e018c004c01b0011001e008800b005600ec02d806100ee020c02884370f6a008c003807304ca028434c838b001a12cc99786210a4605a40ac86f10dfe019400080410f120db45634011805600ec013803f164e1b2423880ad003649a42aa84ef00c61404000805b00220dc4a0394830a7d00ae01d80310116000c0028027001e00ac022806b00be12ac051908d042e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37396 : (runProg 6 (evenMask 217) (s37396,get4 s37396 0) p37396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h14 h22 h36 h38 h44 h46 h85 h98 h102 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u134 := (R (R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u14 14) u22 22) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u172 := (R Z3732 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u177 := (R Z3773 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u139 := (R Z3422 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u147 := (R Z3498 u193 193)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s37396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3311,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z828,(R Z5115 u14 14),Z828,Z828⟩,⟨Z1531,(R Z6298 u85 85),Z1531,Z1531⟩,⟨Z2607,(R Z7222 u85 85),Z2607,Z2607⟩⟩,⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),Z3863,(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨Z1005,Z5364,Z1005,Z1005⟩,⟨Z1649,(R Z6572 u104 104),Z1649,Z1649⟩,⟨Z2806,Z7402,Z2806,Z2806⟩⟩,⟨⟨(R Z534 u139 139),(R (R Z4763 u8 8) u14 14),(R Z534 u139 139),(R Z534 u139 139)⟩,⟨(R Z1196 u85 85),(R Z5508 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2117,(R Z6771 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2941 121),Z7559,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z731,(R Z4922 u22 22),Z731,Z731⟩,⟨(R u27 Z1364 27),Z5974,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2401,Z7048,Z2401,Z2401⟩,⟨Z3197,Z7703,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z905 u22 22) u146 146),(R Z5177 u14 14),(R (R Z905 u22 22) u146 146),(R (R Z905 u22 22) u146 146)⟩,⟨Z1552,(R Z6369 u104 104),Z1552,Z1552⟩,⟨Z2645,Z7264,Z2645,Z2645⟩⟩,⟨⟨(R Z400 u70 70),(R Z3999 u8 8),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1030,Z5400,Z1030,Z1030⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z6611 u104 104),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R (R Z2855 u103 103) u117 117),Z7432,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4805 u8 8) u22 22),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1230,Z5659,Z1230,Z1230⟩,⟨(R Z2217 u108 108),(R Z6798 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),(R (R Z7597 u85 85) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z753,(R Z4964 u22 22),Z753,Z753⟩,⟨(R u91 Z1393 91),(R Z6017 u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z7091,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3245,(R Z7771 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z929,(R Z5220 u22 22),Z929,Z929⟩,⟨(R u91 Z1591 91),(R Z6434 u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u36 Z2666 36),Z7305,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z450 65),Z4279,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1132,(R Z5439 u22 22),Z1132,Z1132⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6690 u118 118),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2872,(R Z7466 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R Z614 u108 108),(R Z4827 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1250,Z5752,Z1250,Z1250⟩,⟨(R u44 Z2235 44),Z6827,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7631 u85 85) u118 118),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z773,Z5040,Z773,Z773⟩,⟨(R u91 Z1425 91),Z6136,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,Z7124,Z2455,Z2455⟩,⟨Z3270,(R (R Z7809 u104 104) u118 118),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z139,Z3786,Z139,Z139⟩,⟨(R u91 Z970 91),(R Z5326 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1629,(R Z6484 u118 118),Z1629,Z1629⟩,⟨(R Z2698 u100 100),(R Z7362 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z497,(R Z4745 u8 8),Z497,Z497⟩,⟨Z1163,(R Z5484 u22 22),Z1163,Z1163⟩,⟨(R u37 Z1970 37),Z6744,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2908 u104 104) u118 118),(R Z7509 u118 118),(R (R Z2908 u104 104) u118 118),(R (R Z2908 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z4883 u8 8),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1328,Z5852,Z1328,Z1328⟩,⟨(R u46 Z2335 46),(R Z6859 u104 104),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u57 Z3118 57),(R (R Z7664 u104 104) u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z810,(R Z5085 u14 14),Z810,Z810⟩,⟨Z1489,(R Z6204 u104 104),Z1489,Z1489⟩,⟨Z2554,Z7165,Z2554,Z2554⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3315,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z836 1),(R Z5127 u14 14),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1536,(R Z6318 u104 104),Z1536,Z1536⟩,⟨Z2621,(R Z7230 u104 104),Z2621,Z2621⟩⟩,⟨⟨(R (R Z326 u5 5) u135 135),Z3876,(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨Z1014,Z5371,Z1014,Z1014⟩,⟨Z1653,Z6586,Z1653,Z1653⟩,⟨Z2823,Z7409,Z2823,Z2823⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4767 u8 8) u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1200 u85 85),Z5570,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u46 (R u44 Z2130 44) 46),Z6779,(R u46 (R u44 Z2130 44) 46),(R u46 (R u44 Z2130 44) 46)⟩,⟨(R u121 Z2945 121),(R Z7564 u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z735,Z4940,Z735,Z735⟩,⟨(R u91 Z1380 91),Z5986,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2405 u175 175),Z7056,(R Z2405 u175 175),(R Z2405 u175 175)⟩,⟨(R (R Z3209 u110 110) u118 118),(R (R Z7709 u104 104) u118 118),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R Z5187 u14 14),Z910,Z910⟩,⟨(R u27 Z1560 27),Z6386,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2651,(R Z7270 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R Z404 u104 104),(R Z4035 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1034,Z5405,Z1034,Z1034⟩,⟨(R Z1791 u163 163),(R (R Z6617 u104 104) u118 118),(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨Z2859,Z7440,Z2859,Z2859⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4810 u8 8) u22 22),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1234,Z5705,Z1234,Z1234⟩,⟨Z2222,(R Z6806 u85 85),Z2222,Z2222⟩,⟨(R u121 Z2979 121),(R Z7603 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,Z4984,Z758,Z758⟩,⟨(R u27 Z1397 27),Z6022,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2440 44),(R Z7103 u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3252,(R Z7775 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z933,Z5294,Z933,Z933⟩,⟨(R u91 Z1598 91),(R Z6442 u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2677,(R Z7321 u85 85),Z2677,Z2677⟩⟩,⟨⟨(R (R Z480 u14 14) u138 138),Z4527,(R (R Z480 u14 14) u138 138),(R (R Z480 u14 14) u138 138)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z5450 u22 22),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u36 (R Z1841 u34 34) 36),Z6698,(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨Z2876,Z7481,Z2876,Z2876⟩⟩,⟨⟨Z618,(R Z4845 u8 8),Z618,Z618⟩,⟨Z1254,Z5799,Z1254,Z1254⟩,⟨(R u44 Z2239 44),Z6834,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3089,Z7639,Z3089,Z3089⟩⟩,⟨⟨Z777,Z5053,Z777,Z777⟩,⟨(R u91 Z1429 91),(R Z6140 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2485 u104 104) u110 110),Z7140,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨Z3274,(R Z7813 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z173,Z3830,Z173,Z173⟩,⟨(R u91 Z979 91),Z5338,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1634,Z6500,Z1634,Z1634⟩,⟨(R u37 Z2708 37),Z7368,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z501,(R Z4750 u8 8),Z501,Z501⟩,⟨Z1170,(R Z5489 u22 22),Z1170,Z1170⟩,⟨(R u37 Z1974 37),Z6749,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2929 57),(R Z7531 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z703,(R Z4887 u8 8),Z703,Z703⟩,⟨Z1344,Z5863,Z1344,Z1344⟩,⟨(R (R u46 (R (R Z2353 u14 14) u38 38) 46) u174 174),Z6874,(R (R u46 (R (R Z2353 u14 14) u38 38) 46) u174 174),(R (R u46 (R (R Z2353 u14 14) u38 38) 46) u174 174)⟩,⟨(R u121 Z3144 121),(R Z7679 u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z815,(R (R Z5089 u14 14) u22 22),Z815,Z815⟩,⟨(R Z1499 u85 85),Z6226,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2565 u34 34),(R Z7170 u118 118),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3403,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z859 65),(R Z5145 u14 14),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1543,(R Z6338 u118 118),Z1543,Z1543⟩,⟨Z2630,Z7236,Z2630,Z2630⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3882,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1019,Z5385,Z1019,Z1019⟩,⟨Z1657,(R Z6591 u118 118),Z1657,Z1657⟩,⟨(R Z2829 u183 183),(R (R Z7420 u85 85) u118 118),(R Z2829 u183 183),(R Z2829 u183 183)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4783 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1210,Z5601,Z1210,Z1210⟩,⟨(R (R Z2166 u108 108) u110 110),Z6784,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u57 Z2950 57),(R Z7573 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z744,(R Z4954 u22 22),Z744,Z744⟩,⟨(R u91 Z1384 91),Z5996,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2415,Z7070,Z2415,Z2415⟩,⟨Z3232,(R Z7724 u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z916,(R Z5191 u14 14),Z916,Z916⟩,⟨(R u27 Z1570 27),(R Z6402 u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u36 Z2655 36),Z7288,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4127 u14 14),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1038,Z5415,Z1038,Z1038⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z6622 u104 104),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2863,Z7456,Z2863,Z2863⟩⟩,⟨⟨Z593,(R Z4814 u8 8),Z593,Z593⟩,⟨Z1239,Z5735,Z1239,Z1239⟩,⟨(R u44 Z2227 44),(R (R Z6815 u85 85) u118 118),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2999,(R (R (R Z7609 u85 85) u104 104) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z763,Z5022,Z763,Z763⟩,⟨(R u27 Z1401 27),Z6102,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z7109,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3260,Z7790,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3658,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z938 27),(R Z5315 u22 22),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1618,Z6460,Z1618,Z1618⟩,⟨Z2684,Z7334,Z2684,Z2684⟩⟩,⟨⟨(R (R Z485 u14 14) u138 138),Z4711,(R (R Z485 u14 14) u138 138),(R (R Z485 u14 14) u138 138)⟩,⟨Z1149,(R Z5460 u22 22),Z1149,Z1149⟩,⟨(R u37 Z1882 37),Z6731,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2881,Z7485,Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u141 141),(R Z4852 u8 8),(R (R (R Z640 u5 5) u14 14) u141 141),(R (R (R Z640 u5 5) u14 14) u141 141)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5829,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6838,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z3100,(R Z7652 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z798 u8 8) u14 14) u144 144),(R Z5074 u14 14),(R (R (R Z798 u8 8) u14 14) u144 144),(R (R (R Z798 u8 8) u14 14) u144 144)⟩,⟨Z1455,Z6162,Z1455,Z1455⟩,⟨(R u121 Z2516 121),Z7144,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3278,(R Z7817 u104 104),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z188,Z3837,Z188,Z188⟩,⟨Z989,Z5348,Z989,Z989⟩,⟨Z1641,(R Z6504 u104 104),Z1641,Z1641⟩,⟨(R u37 Z2720 37),(R (R Z7374 u104 104) u118 118),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z508,(R (R Z4754 u8 8) u14 14),Z508,Z508⟩,⟨Z1180,(R Z5493 u22 22),Z1180,Z1180⟩,⟨(R u36 Z2028 36),Z6755,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u121 Z2933 121),Z7537,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4900 u8 8),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1350,Z5872,Z1350,Z1350⟩,⟨Z2388,Z6879,Z2388,Z2388⟩,⟨(R u46 Z3166 46),Z7684,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z820,(R (R Z5094 u14 14) u22 22),Z820,Z820⟩,⟨Z1507,Z6259,Z1507,Z1507⟩,⟨(R u98 Z2577 98),(R Z7194 u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R Z5168 u14 14),Z883,Z883⟩,⟨Z1548,Z6354,Z1548,Z1548⟩,⟨Z2639,(R Z7245 u118 118),Z2639,Z2639⟩⟩,⟨⟨Z384,Z3886,Z384,Z384⟩,⟨Z1026,Z5390,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6598,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2839,(R Z7426 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z566,(R (R Z4799 u8 8) u22 22),Z566,Z566⟩,⟨(R (R (R Z1224 u8 8) u22 22) u152 152),Z5647,(R (R (R Z1224 u8 8) u22 22) u152 152),(R (R (R Z1224 u8 8) u22 22) u152 152)⟩,⟨Z2188,(R Z6790 u118 118),Z2188,Z2188⟩,⟨(R u57 Z2954 57),(R Z7579 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z749,(R Z4959 u22 22),Z749,Z749⟩,⟨(R u91 Z1389 91),(R Z6000 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7079 u118 118),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3237,Z7729,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,(R Z5211 u22 22),Z922,Z922⟩,⟨(R u91 Z1584 91),(R (R Z6417 u85 85) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u36 Z2661 36),Z7298,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4175 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1065 u5 5) u22 22) u149 149),(R Z5428 u22 22),(R (R (R Z1065 u5 5) u22 22) u149 149),(R (R (R Z1065 u5 5) u22 22) u149 149)⟩,⟨(R u36 Z1825 36),(R Z6627 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2868,Z7460,Z2868,Z2868⟩⟩,⟨⟨Z605,(R Z4823 u8 8),Z605,Z605⟩,⟨Z1243,Z5748,Z1243,Z1243⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6821 u104 104),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7624 u85 85) u118 118),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z768,Z5032,Z768,Z768⟩,⟨(R u91 Z1421 91),(R Z6118 u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2451 46),(R Z7115 u118 118),(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3266,(R Z7794 u118 118),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z954 27),(R Z5321 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1623,(R Z6464 u104 104),Z1623,Z1623⟩,⟨(R Z2694 u100 100),Z7341,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z491,(R Z4739 u8 8),Z491,Z491⟩,⟨Z1158,(R Z5473 u22 22),Z1158,Z1158⟩,⟨(R u37 Z1960 37),Z6737,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2892,(R Z7497 u85 85),Z2892,Z2892⟩⟩,⟨⟨Z647,(R Z4858 u8 8),Z647,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5848,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6853 u118 118),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3105,Z7658,Z3105,Z3105⟩⟩,⟨⟨Z804,(R Z5081 u14 14),Z804,Z804⟩,⟨Z1470,Z6186,Z1470,Z1470⟩,⟨Z2541,(R Z7150 u104 104),Z2541,Z2541⟩,⟨Z3283,(R Z7847 u118 118),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3859,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z995,Z5352,Z995,Z995⟩,⟨Z1645,Z6530,Z1645,Z1645⟩,⟨(R (R (R Z2776 u22 22) u38 38) u182 182),Z7393,(R (R (R Z2776 u22 22) u38 38) u182 182),(R (R (R Z2776 u22 22) u38 38) u182 182)⟩⟩,⟨⟨Z512,(R (R Z4759 u8 8) u14 14),Z512,Z512⟩,⟨Z1184,(R Z5504 u22 22),Z1184,Z1184⟩,⟨(R u121 Z2093 121),Z6762,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2937 121),(R (R Z7543 u104 104) u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z726,(R Z4912 u14 14),Z726,Z726⟩,⟨Z1356,Z5958,Z1356,Z1356⟩,⟨Z2392,Z6883,Z2392,Z2392⟩,⟨(R u46 Z3175 46),(R Z7697 u104 104),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z824,(R (R Z5100 u14 14) u22 22),Z824,Z824⟩,⟨(R (R (R Z1525 u14 14) u22 22) u158 158),(R Z6264 u104 104),(R (R (R Z1525 u14 14) u22 22) u158 158),(R (R (R Z1525 u14 14) u22 22) u158 158)⟩,⟨(R u98 Z2587 98),Z7213,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3312,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z829,(R Z5116 u14 14),Z829,Z829⟩,⟨Z1532,Z6314,Z1532,Z1532⟩,⟨Z2613,(R Z7223 u85 85),Z2613,Z2613⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z3873,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨Z1006,Z5365,Z1006,Z1006⟩,⟨Z1650,Z6582,Z1650,Z1650⟩,⟨Z2808,(R Z7403 u104 104),Z2808,Z2808⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4764 u8 8) u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1197 u85 85),Z5535,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u46 (R u44 Z2118 44) 46),Z6775,(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨(R u121 Z2942 121),(R Z7561 u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z732,Z4933,Z732,Z732⟩,⟨(R u27 Z1377 27),(R Z5978 u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2402,Z7049,Z2402,Z2402⟩,⟨(R (R Z3205 u110 110) u118 118),Z7704,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3539,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z906 u22 22) u146 146),(R Z5179 u14 14),(R (R Z906 u22 22) u146 146),(R (R Z906 u22 22) u146 146)⟩,⟨(R u27 Z1554 27),(R Z6370 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2646,(R Z7267 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4007 u8 8),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1031,Z5401,Z1031,Z1031⟩,⟨Z1765,(R Z6612 u104 104),Z1765,Z1765⟩,⟨(R (R Z2856 u103 103) u117 117),Z7435,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨Z576,(R (R Z4806 u8 8) u22 22),Z576,Z576⟩,⟨Z1231,Z5689,Z1231,Z1231⟩,⟨(R Z2219 u108 108),Z6802,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),(R Z7600 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z754,(R Z4965 u22 22),Z754,Z754⟩,⟨Z1394,(R Z6018 u118 118),Z1394,Z1394⟩,⟨(R u46 Z2437 46),Z7093,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3246,(R Z7772 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z930,(R Z5221 u22 22),Z930,Z930⟩,⟨(R u91 Z1592 91),(R Z6436 u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u36 Z2667 36),Z7311,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z455,(R Z4327 u22 22),Z455,Z455⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z5441 u22 22),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6691 u118 118),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2873,(R Z7467 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R Z615 u108 108),(R Z4831 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1251,Z5789,Z1251,Z1251⟩,⟨(R u44 Z2236 44),Z6828,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3052,Z7634,Z3052,Z3052⟩⟩,⟨⟨Z774,Z5043,Z774,Z774⟩,⟨(R u91 Z1426 91),(R Z6137 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2471,(R Z7125 u118 118),Z2471,Z2471⟩,⟨Z3271,(R Z7810 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z141,Z3787,Z141,Z141⟩,⟨(R u91 Z971 91),Z5327,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1630,Z6486,Z1630,Z1630⟩,⟨(R Z2699 u100 100),Z7365,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z498,(R Z4747 u8 8),Z498,Z498⟩,⟨Z1164,(R Z5485 u22 22),Z1164,Z1164⟩,⟨(R u37 Z1971 37),(R Z6745 u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2909 u104 104) u118 118),Z7510,(R (R Z2909 u104 104) u118 118),(R (R Z2909 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z4884 u8 8),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1329,Z5853,Z1329,Z1329⟩,⟨(R u46 Z2341 46),(R (R Z6860 u104 104) u118 118),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u57 Z3123 57),(R Z7665 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z811,(R Z5086 u14 14),Z811,Z811⟩,⟨(R Z1494 u85 85),Z6218,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2559,(R Z7167 u118 118),Z2559,Z2559⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3316,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z840 1),(R Z5136 u14 14),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1537,(R Z6319 u104 104),Z1537,Z1537⟩,⟨Z2623,Z7233,Z2623,Z2623⟩⟩,⟨⟨Z331,Z3879,Z331,Z331⟩,⟨Z1015,Z5372,Z1015,Z1015⟩,⟨Z1654,Z6588,Z1654,Z1654⟩,⟨Z2824,(R Z7414 u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4769 u8 8) u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1201,Z5581,Z1201,Z1201⟩,⟨(R u46 Z2136 46),(R Z6780 u85 85),(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨Z2946,Z7566,Z2946,Z2946⟩⟩,⟨⟨Z737,Z4941,Z737,Z737⟩,⟨(R u91 Z1381 91),Z5993,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2406 u175 175),Z7059,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7710 u104 104),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z911,(R Z5188 u14 14),Z911,Z911⟩,⟨(R u27 Z1564 27),Z6388,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2652,(R Z7271 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z4047 u8 8),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1035,Z5408,Z1035,Z1035⟩,⟨Z1811,(R (R Z6618 u104 104) u118 118),Z1811,Z1811⟩,⟨Z2860,(R Z7441 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4811 u8 8) u22 22),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1235,Z5725,Z1235,Z1235⟩,⟨(R u44 Z2224 44),(R Z6809 u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2980 121),(R Z7604 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z759,Z4987,Z759,Z759⟩,⟨(R u27 Z1398 27),Z6023,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2442 44),(R (R Z7104 u85 85) u118 118),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3253,Z7787,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z934,Z5307,Z934,Z934⟩,⟨Z1603,Z6450,Z1603,Z1603⟩,⟨Z2678,(R Z7323 u85 85),Z2678,Z2678⟩⟩,⟨⟨(R (R Z481 u14 14) u138 138),Z4539,(R (R Z481 u14 14) u138 138),(R (R Z481 u14 14) u138 138)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R Z5452 u22 22),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u37 Z1878 37),(R Z6701 u118 118),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2877,Z7482,Z2877,Z2877⟩⟩,⟨⟨Z630,(R Z4848 u8 8),Z630,Z630⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5811,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6835,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z3093,(R Z7640 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z783,(R (R Z5058 u14 14) u22 22),Z783,Z783⟩,⟨(R u91 Z1430 91),Z6154,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),Z7141,(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,⟨Z3275,(R Z7814 u104 104),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z175,Z3832,Z175,Z175⟩,⟨(R u91 Z980 91),Z5340,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1635,(R Z6501 u104 104),Z1635,Z1635⟩,⟨(R u37 Z2710 37),Z7369,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z504,(R (R Z4751 u8 8) u14 14),Z504,Z504⟩,⟨Z1172,(R Z5490 u22 22),Z1172,Z1172⟩,⟨Z1983,Z6750,Z1983,Z1983⟩,⟨(R u121 Z2930 121),Z7534,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z709,(R Z4888 u8 8),Z709,Z709⟩,⟨Z1345,Z5869,Z1345,Z1345⟩,⟨(R (R u46 (R (R Z2354 u14 14) u38 38) 46) u174 174),(R Z6875 u118 118),(R (R u46 (R (R Z2354 u14 14) u38 38) 46) u174 174),(R (R u46 (R (R Z2354 u14 14) u38 38) 46) u174 174)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7680,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z816,(R (R Z5090 u14 14) u22 22),Z816,Z816⟩,⟨Z1500,(R Z6242 u85 85),Z1500,Z1500⟩,⟨(R Z2567 u34 34),(R Z7171 u118 118),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3460,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z866 65),(R Z5146 u14 14),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,Z6342,Z1544,Z1544⟩,⟨Z2632,Z7239,Z2632,Z2632⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3883,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1021,Z5386,Z1021,Z1021⟩,⟨Z1658,(R Z6592 u118 118),Z1658,Z1658⟩,⟨(R Z2830 u183 183),(R Z7421 u85 85),(R Z2830 u183 183),(R Z2830 u183 183)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4784 u8 8) u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1219,Z5604,Z1219,Z1219⟩,⟨Z2170,(R Z6785 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2951 57),(R Z7574 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z745,(R Z4955 u22 22),Z745,Z745⟩,⟨(R u91 Z1385 91),(R Z5997 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2427,Z7073,Z2427,Z2427⟩,⟨Z3233,Z7725,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z918,(R Z5192 u14 14),Z918,Z918⟩,⟨(R u27 Z1571 27),(R Z6406 u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2656,Z7289,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4131 u14 14) u22 22),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1040,Z5417,Z1040,Z1040⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6624 u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2865,Z7457,Z2865,Z2865⟩⟩,⟨⟨Z596,(R Z4815 u8 8),Z596,Z596⟩,⟨Z1240,Z5736,Z1240,Z1240⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6816 u85 85),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7610 u85 85) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z764,Z5025,Z764,Z764⟩,⟨(R u27 Z1402 27),Z6104,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 (R u44 Z2448 44) 46),(R Z7110 u104 104),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3263,(R Z7791 u118 118),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z941 27),(R Z5316 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1620,(R Z6461 u104 104),Z1620,Z1620⟩,⟨Z2686,(R Z7335 u104 104),Z2686,Z2686⟩⟩,⟨⟨Z486,(R (R Z4733 u8 8) u14 14),Z486,Z486⟩,⟨Z1150,(R Z5461 u22 22),Z1150,Z1150⟩,⟨(R u37 Z1885 37),Z6733,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2882,(R Z7486 u118 118),Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u141 141),(R Z4855 u8 8),(R (R (R Z642 u5 5) u14 14) u141 141),(R (R (R Z642 u5 5) u14 14) u141 141)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5832,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u44 Z2246 44) u172 172),(R Z6848 u104 104),(R (R u44 Z2246 44) u172 172),(R (R u44 Z2246 44) u172 172)⟩,⟨(R Z3101 u108 108),Z7655,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R (R Z799 u8 8) u14 14) u144 144),(R Z5075 u14 14),(R (R (R Z799 u8 8) u14 14) u144 144),(R (R (R Z799 u8 8) u14 14) u144 144)⟩,⟨Z1461,Z6163,Z1461,Z1461⟩,⟨(R u121 Z2523 121),(R Z7147 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3279,(R Z7843 u118 118),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3839,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z990,Z5349,Z990,Z990⟩,⟨Z1642,Z6518,Z1642,Z1642⟩,⟨Z2755,(R Z7375 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z509,(R (R Z4755 u8 8) u14 14),Z509,Z509⟩,⟨Z1181,(R Z5495 u22 22),Z1181,Z1181⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),(R Z6756 u104 104),(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨(R u121 Z2934 121),Z7538,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z4901 u8 8),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1351,Z5907,Z1351,Z1351⟩,⟨Z2389,Z6880,Z2389,Z2389⟩,⟨(R u46 Z3172 46),(R Z7685 u118 118),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z821,(R (R Z5095 u14 14) u22 22),Z821,Z821⟩,⟨Z1513,(R Z6261 u104 104),Z1513,Z1513⟩,⟨(R u98 Z2581 98),Z7200,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,(R Z5174 u14 14),Z885,Z885⟩,⟨Z1549,Z6358,Z1549,Z1549⟩,⟨Z2641,(R Z7257 u104 104),Z2641,Z2641⟩⟩,⟨⟨Z385,(R Z3975 u8 8),Z385,Z385⟩,⟨Z1027,Z5394,Z1027,Z1027⟩,⟨(R u102 (R u98 Z1755 98) 102),Z6599,(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨Z2841,Z7429,Z2841,Z2841⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4800 u8 8) u22 22),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u152 152),Z5648,(R (R (R Z1225 u8 8) u22 22) u152 152),(R (R (R Z1225 u8 8) u22 22) u152 152)⟩,⟨Z2207,Z6791,Z2207,Z2207⟩,⟨(R u57 Z2956 57),(R (R Z7580 u85 85) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z750,(R Z4960 u22 22),Z750,Z750⟩,⟨(R u91 Z1390 91),Z6010,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2433 u103 103),Z7080,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3239,(R Z7730 u118 118),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3579,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z924,(R Z5214 u22 22),Z924,Z924⟩,⟨(R u91 Z1585 91),(R (R Z6418 u85 85) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u36 Z2663 36),(R Z7299 u104 104),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4187 u14 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1066 u5 5) u22 22) u149 149),(R Z5431 u22 22),(R (R (R Z1066 u5 5) u22 22) u149 149),(R (R (R Z1066 u5 5) u22 22) u149 149)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z6628 u104 104),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2869,(R Z7463 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z608,(R Z4824 u8 8),Z608,Z608⟩,⟨Z1246,Z5749,Z1246,Z1246⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6824,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7625 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z770,Z5033,Z770,Z770⟩,⟨(R u91 Z1422 91),Z6133,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2452 44),Z7116,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3267,(R Z7795 u118 118),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3776,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z959 u147 147),(R Z5323 u22 22),(R Z959 u147 147),(R Z959 u147 147)⟩,⟨Z1626,Z6474,Z1626,Z1626⟩,⟨Z2695,(R Z7345 u104 104),Z2695,Z2695⟩⟩,⟨⟨Z492,(R Z4740 u8 8),Z492,Z492⟩,⟨Z1160,(R Z5474 u22 22),Z1160,Z1160⟩,⟨(R u37 Z1961 37),Z6739,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2894,Z7503,Z2894,Z2894⟩⟩,⟨⟨(R Z665 u69 69),(R Z4876 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,Z5849,Z1307,Z1307⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6854,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u57 Z3106 57),Z7659,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z805,(R Z5082 u14 14),Z805,Z805⟩,⟨Z1476,Z6198,Z1476,Z1476⟩,⟨Z2542,(R Z7151 u104 104),Z2542,Z2542⟩,⟨Z3284,(R Z7849 u118 118),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3860,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1001,Z5356,Z1001,Z1001⟩,⟨Z1646,(R Z6569 u104 104),Z1646,Z1646⟩,⟨(R (R (R Z2777 u22 22) u38 38) u182 182),Z7394,(R (R (R Z2777 u22 22) u38 38) u182 182),(R (R (R Z2777 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4760 u8 8) u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1193,(R Z5505 u22 22),Z1193,Z1193⟩,⟨(R u121 Z2100 121),Z6764,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2938 121),(R Z7544 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z727,(R Z4914 u14 14),Z727,Z727⟩,⟨Z1357,Z5962,Z1357,Z1357⟩,⟨Z2395,Z7042,Z2395,Z2395⟩,⟨(R u46 Z3178 46),Z7700,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z825,(R (R Z5101 u14 14) u22 22),Z825,Z825⟩,⟨(R (R (R Z1526 u14 14) u22 22) u158 158),(R Z6282 u118 118),(R (R (R Z1526 u14 14) u22 22) u158 158),(R (R (R Z1526 u14 14) u22 22) u158 158)⟩,⟨(R Z2589 u118 118),(R Z7216 u85 85),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3313,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z830,(R Z5123 u14 14),Z830,Z830⟩,⟨Z1534,Z6316,Z1534,Z1534⟩,⟨Z2616,Z7227,Z2616,Z2616⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z3874,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨Z1008,Z5366,Z1008,Z1008⟩,⟨Z1651,Z6583,Z1651,Z1651⟩,⟨Z2815,Z7407,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4765 u8 8) u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1198 u85 85),Z5568,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u46 Z2124 46),(R Z6776 u118 118),(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u121 Z2943 121),Z7562,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z733,(R Z4937 u22 22),Z733,Z733⟩,⟨(R u91 Z1378 91),Z5982,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2403 u175 175),Z7051,(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨(R Z3206 u118 118),(R Z7707 u104 104),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨(R (R Z908 u22 22) u146 146),(R Z5183 u14 14),(R (R Z908 u22 22) u146 146),(R (R Z908 u22 22) u146 146)⟩,⟨(R u27 Z1558 27),(R Z6371 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2647,(R Z7268 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4023 u8 8),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1032,Z5403,Z1032,Z1032⟩,⟨(R u36 Z1770 36),(R Z6614 u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2857 u103 103),(R Z7436 u104 104),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4807 u8 8) u22 22),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1232,Z5691,Z1232,Z1232⟩,⟨(R Z2220 u108 108),(R Z6803 u118 118),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),(R Z7601 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z755,Z4972,Z755,Z755⟩,⟨(R u27 Z1395 27),(R Z6019 u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2438 46),(R Z7098 u85 85),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3247,(R (R Z7773 u104 104) u118 118),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z931,Z5228,Z931,Z931⟩,⟨(R u91 Z1596 91),(R (R Z6438 u85 85) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2674,(R Z7312 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z459,(R Z4343 u22 22),Z459,Z459⟩,⟨(R (R Z1143 u85 85) u118 118),(R Z5443 u22 22),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u36 Z1837 36),Z6694,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2874,Z7479,Z2874,Z2874⟩⟩,⟨⟨(R Z616 u108 108),(R Z4836 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1252,Z5793,Z1252,Z1252⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6830,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u44 Z3069 44),(R Z7635 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z775,Z5051,Z775,Z775⟩,⟨(R u91 Z1427 91),(R Z6138 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),Z7127,(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,⟨Z3272,(R Z7811 u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3826,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R u91 Z973 91),Z5328,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1631,Z6497,Z1631,Z1631⟩,⟨(R u37 Z2703 37),Z7366,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z499,(R Z4748 u8 8),Z499,Z499⟩,⟨Z1167,(R Z5487 u22 22),Z1167,Z1167⟩,⟨(R u37 Z1972 37),Z6746,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2911 u104 104) u118 118),(R Z7514 u104 104),(R (R Z2911 u104 104) u118 118),(R (R Z2911 u104 104) u118 118)⟩⟩,⟨⟨Z698,(R Z4885 u8 8),Z698,Z698⟩,⟨Z1330,Z5854,Z1330,Z1330⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u174 174),(R Z6861 u104 104),(R (R u46 (R Z2350 u38 38) 46) u174 174),(R (R u46 (R Z2350 u38 38) 46) u174 174)⟩,⟨(R u121 Z3132 121),(R Z7666 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z812,(R Z5087 u14 14),Z812,Z812⟩,⟨(R Z1495 u85 85),(R Z6222 u118 118),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2562 u34 34),Z7168,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z842 1),(R Z5141 u14 14),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1540,(R Z6320 u104 104),Z1540,Z1540⟩,⟨Z2626,Z7234,Z2626,Z2626⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨Z1016,Z5382,Z1016,Z1016⟩,⟨Z1655,(R Z6589 u118 118),Z1655,Z1655⟩,⟨(R Z2827 u183 183),(R (R Z7415 u85 85) u104 104),(R Z2827 u183 183),(R Z2827 u183 183)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4776 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1206,Z5591,Z1206,Z1206⟩,⟨(R u98 Z2152 98),Z6781,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 Z2947 57),(R Z7569 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z738,Z4948,Z738,Z738⟩,⟨(R u91 Z1382 91),Z5994,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2407 u175 175),(R Z7060 u104 104),(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨Z3211,(R Z7711 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3564,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z913,(R Z5189 u14 14),Z913,Z913⟩,⟨(R u27 Z1565 27),(R Z6390 u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u36 Z2653 36),Z7285,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z406,Z4107,Z406,Z406⟩,⟨Z1036,Z5409,Z1036,Z1036⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R Z6619 u104 104) u118 118),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2861,Z7443,Z2861,Z2861⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4812 u8 8) u22 22),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1236,Z5729,Z1236,Z1236⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6810 u85 85) u104 104),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2981 121),(R (R Z7607 u85 85) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z760,Z5005,Z760,Z760⟩,⟨(R u27 Z1399 27),Z6024,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2444,(R Z7105 u85 85),Z2444,Z2444⟩,⟨Z3257,(R Z7788 u118 118),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z935,(R Z5313 u22 22),Z935,Z935⟩,⟨Z1606,Z6452,Z1606,Z1606⟩,⟨Z2680,(R (R Z7324 u85 85) u104 104),Z2680,Z2680⟩⟩,⟨⟨(R Z483 u138 138),Z4659,(R Z483 u138 138),(R Z483 u138 138)⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z5456 u22 22),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u37 Z1879 37),(R Z6702 u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2878,(R Z7483 u118 118),Z2878,Z2878⟩⟩,⟨⟨Z637,(R Z4850 u8 8),Z637,Z637⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5819,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6836 u118 118),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z3096,Z7641,Z3096,Z3096⟩⟩,⟨⟨Z787,(R Z5066 u14 14),Z787,Z787⟩,⟨Z1446,Z6156,Z1446,Z1446⟩,⟨(R u57 Z2490 57),(R Z7142 u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3276,(R (R Z7815 u104 104) u118 118),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z181,Z3833,Z181,Z181⟩,⟨(R u91 Z982 91),Z5341,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1636,(R Z6502 u104 104),Z1636,Z1636⟩,⟨(R u37 Z2716 37),(R Z7372 u104 104),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z506,(R (R Z4752 u8 8) u14 14),Z506,Z506⟩,⟨Z1173,(R Z5491 u22 22),Z1173,Z1173⟩,⟨(R u36 Z2016 36),(R Z6751 u85 85),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u121 Z2931 121),Z7535,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4898 u8 8),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1347,Z5870,Z1347,Z1347⟩,⟨(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u174 174),Z6876,(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u174 174),(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u174 174)⟩,⟨Z3158,(R Z7682 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z817,(R (R Z5091 u14 14) u22 22),Z817,Z817⟩,⟨Z1501,Z6246,Z1501,Z1501⟩,⟨(R u98 Z2570 98),(R Z7180 u104 104),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u129 129),Z3463,(R (R (R u1 Z18 1) u5 5) u129 129),(R (R (R u1 Z18 1) u5 5) u129 129)⟩,⟨(R u65 Z872 65),(R Z5161 u14 14),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1546,Z6343,Z1546,Z1546⟩,⟨Z2633,(R Z7240 u104 104),Z2633,Z2633⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3884,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1022,Z5387,Z1022,Z1022⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6594,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2832 u183 183),Z7423,(R Z2832 u183 183),(R Z2832 u183 183)⟩⟩,⟨⟨Z560,(R Z4785 u8 8),Z560,Z560⟩,⟨(R (R (R Z1222 u8 8) u22 22) u152 152),Z5634,(R (R (R Z1222 u8 8) u22 22) u152 152),(R (R (R Z1222 u8 8) u22 22) u152 152)⟩,⟨(R u44 Z2175 44),Z6788,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2952 57),(R (R Z7575 u85 85) u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z747,(R Z4957 u22 22),Z747,Z747⟩,⟨(R u91 Z1387 91),(R Z5998 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z7074 u104 104),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3234,(R Z7727 u118 118),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,Z5206,Z920,Z920⟩,⟨(R u27 Z1572 27),(R Z6414 u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u36 Z2657 36),(R Z7290 u118 118),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4147 u14 14),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1041,(R Z5423 u22 22),Z1041,Z1041⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6625 u104 104),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2866,(R Z7458 u118 118),Z2866,Z2866⟩⟩,⟨⟨Z602,(R Z4819 u8 8),Z602,Z602⟩,⟨Z1241,Z5737,Z1241,Z1241⟩,⟨(R u44 Z2229 44),Z6818,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7611 u85 85) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z765,Z5026,Z765,Z765⟩,⟨(R u27 Z1403 27),Z6110,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2449 46),Z7113,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3264,Z7792,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z944 27),(R Z5319 u22 22),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1621,(R Z6462 u104 104),Z1621,Z1621⟩,⟨Z2688,Z7339,Z2688,Z2688⟩⟩,⟨⟨Z488,(R Z4735 u8 8),Z488,Z488⟩,⟨Z1151,(R Z5462 u22 22),Z1151,Z1151⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z6734,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2884,Z7488,Z2884,Z2884⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u141 141),(R Z4856 u8 8),(R (R (R Z643 u5 5) u14 14) u141 141),(R (R (R Z643 u5 5) u14 14) u141 141)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5845,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6851,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R Z3102 u108 108),Z7656,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R (R Z801 u8 8) u14 14) u144 144),(R Z5076 u14 14),(R (R (R Z801 u8 8) u14 14) u144 144),(R (R (R Z801 u8 8) u14 14) u144 144)⟩,⟨Z1467,Z6166,Z1467,Z1467⟩,⟨(R u121 Z2529 121),(R Z7148 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3281,Z7844,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3841,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z992,Z5350,Z992,Z992⟩,⟨Z1643,(R Z6522 u118 118),Z1643,Z1643⟩,⟨Z2764,(R Z7376 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z510,(R (R Z4756 u8 8) u14 14),Z510,Z510⟩,⟨Z1182,(R Z5499 u22 22),Z1182,Z1182⟩,⟨(R u57 Z2083 57),Z6760,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2935 121),(R Z7541 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z724,(R Z4902 u8 8),Z724,Z724⟩,⟨Z1354,Z5919,Z1354,Z1354⟩,⟨Z2390,(R Z6881 u118 118),Z2390,Z2390⟩,⟨Z3173,(R Z7686 u118 118),Z3173,Z3173⟩⟩,⟨⟨Z822,(R (R Z5098 u14 14) u22 22),Z822,Z822⟩,⟨(R (R (R Z1521 u14 14) u22 22) u158 158),(R Z6262 u104 104),(R (R (R Z1521 u14 14) u22 22) u158 158),(R (R (R Z1521 u14 14) u22 22) u158 158)⟩,⟨Z2582,(R Z7207 u104 104),Z2582,Z2582⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,(R Z5175 u14 14),Z898,Z898⟩,⟨Z1550,Z6366,Z1550,Z1550⟩,⟨Z2642,(R Z7262 u118 118),Z2642,Z2642⟩⟩,⟨⟨Z387,(R (R Z3979 u8 8) u14 14),Z387,Z387⟩,⟨Z1028,Z5397,Z1028,Z1028⟩,⟨(R u102 (R u98 Z1756 98) 102),(R Z6609 u104 104),(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,⟨Z2850,Z7430,Z2850,Z2850⟩⟩,⟨⟨Z570,(R (R Z4801 u8 8) u22 22),Z570,Z570⟩,⟨(R (R (R Z1227 u8 8) u22 22) u152 152),Z5650,(R (R (R Z1227 u8 8) u22 22) u152 152),(R (R (R Z1227 u8 8) u22 22) u152 152)⟩,⟨Z2211,Z6792,Z2211,Z2211⟩,⟨(R u121 Z2973 121),(R Z7584 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z751,(R Z4962 u22 22),Z751,Z751⟩,⟨(R u91 Z1391 91),Z6014,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7086,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3240,(R Z7731 u118 118),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3589,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z925,(R Z5215 u22 22),Z925,Z925⟩,⟨(R u91 Z1586 91),(R (R Z6419 u85 85) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u36 Z2664 36),Z7303,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z441 65),Z4239,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1067 u5 5) u22 22) u149 149),(R Z5432 u22 22),(R (R (R Z1067 u5 5) u22 22) u149 149),(R (R (R Z1067 u5 5) u22 22) u149 149)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6683,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2870,(R Z7464 u104 104),Z2870,Z2870⟩⟩,⟨⟨Z612,(R Z4825 u8 8),Z612,Z612⟩,⟨Z1248,Z5750,Z1248,Z1248⟩,⟨(R u44 Z2233 44),Z6825,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7627 u85 85) u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z771,Z5038,Z771,Z771⟩,⟨(R u91 Z1423 91),Z6134,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2453 44),Z7119,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3268,Z7796,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3778,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z964 91),(R Z5324 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1627,Z6478,Z1627,Z1627⟩,⟨(R Z2696 u100 100),Z7349,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z495,(R Z4742 u8 8),Z495,Z495⟩,⟨Z1161,(R Z5478 u22 22),Z1161,Z1161⟩,⟨(R u37 Z1962 37),(R Z6740 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2903,(R Z7504 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4879 u8 8),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1321,Z5850,Z1321,Z1321⟩,⟨(R u37 Z2291 37),Z6855,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3110 57),(R Z7662 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z806,(R Z5083 u14 14),Z806,Z806⟩,⟨Z1477,Z6200,Z1477,Z1477⟩,⟨Z2548,Z7163,Z2548,Z2548⟩,⟨Z3291,(R Z7850 u118 118),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1002,Z5360,Z1002,Z1002⟩,⟨Z1647,(R Z6570 u104 104),Z1647,Z1647⟩,⟨(R (R (R Z2778 u22 22) u38 38) u182 182),(R Z7395 u118 118),(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R (R Z2778 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4761 u8 8) u14 14),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1194,(R Z5506 u22 22),Z1194,Z1194⟩,⟨(R u121 Z2106 121),Z6767,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),(R Z7545 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z728,(R Z4917 u14 14),Z728,Z728⟩,⟨Z1358,Z5966,Z1358,Z1358⟩,⟨Z2398,Z7044,Z2398,Z2398⟩,⟨Z3180,Z7701,Z3180,Z3180⟩⟩,⟨⟨Z826,(R Z5104 u14 14),Z826,Z826⟩,⟨Z1529,Z6285,Z1529,Z1529⟩,⟨Z2594,(R Z7218 u85 85),Z2594,Z2594⟩,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3314,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z833 1),(R Z5125 u14 14),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1535,(R Z6317 u104 104),Z1535,Z1535⟩,⟨Z2618,Z7229,Z2618,Z2618⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z3875,(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨Z1011,Z5370,Z1011,Z1011⟩,⟨Z1652,Z6584,Z1652,Z1652⟩,⟨Z2816,(R Z7408 u118 118),Z2816,Z2816⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4766 u8 8) u14 14),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1199,Z5569,Z1199,Z1199⟩,⟨(R u46 (R u44 Z2129 44) 46),Z6777,(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨(R u121 Z2944 121),Z7563,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z734,Z4939,Z734,Z734⟩,⟨(R u91 Z1379 91),Z5984,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2404 u175 175),Z7052,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7708 u104 104),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3542,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z909 u22 22) u146 146),(R Z5184 u14 14),(R (R Z909 u22 22) u146 146),(R (R Z909 u22 22) u146 146)⟩,⟨(R u27 Z1559 27),(R Z6372 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u36 Z2650 36),(R (R Z7269 u104 104) u118 118),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z4027 u8 8),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1033,Z5404,Z1033,Z1033⟩,⟨(R u36 Z1773 36),(R Z6616 u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2858 u103 103) u117 117),Z7439,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4809 u8 8) u22 22),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1233,Z5703,Z1233,Z1233⟩,⟨(R Z2221 u108 108),Z6804,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7602 u85 85) u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z757,Z4975,Z757,Z757⟩,⟨(R u27 Z1396 27),Z6021,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2439 46),(R (R Z7099 u85 85) u104 104),(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3251,(R Z7774 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z932,Z5261,Z932,Z932⟩,⟨(R u91 Z1597 91),(R Z6441 u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2675,Z7316,Z2675,Z2675⟩⟩,⟨⟨Z475,(R Z4355 u22 22),Z475,Z475⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z5447 u22 22),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6696,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2875,(R Z7480 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R Z617 u108 108),(R Z4837 u8 8),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1253,Z5798,Z1253,Z1253⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6831 u104 104),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z3074,Z7638,Z3074,Z3074⟩⟩,⟨⟨Z776,Z5052,Z776,Z776⟩,⟨(R u91 Z1428 91),(R Z6139 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),(R Z7137 u104 104),(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,⟨Z3273,(R (R Z7812 u104 104) u118 118),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u132 132),Z3828,(R (R Z162 u8 8) u132 132),(R (R Z162 u8 8) u132 132)⟩,⟨(R u91 Z977 91),Z5329,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1632,Z6498,Z1632,Z1632⟩,⟨(R u37 Z2706 37),(R Z7367 u118 118),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z500,(R Z4749 u8 8),Z500,Z500⟩,⟨Z1168,(R Z5488 u22 22),Z1168,Z1168⟩,⟨(R u37 Z1973 37),Z6747,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2916 57),Z7518,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z700,(R Z4886 u8 8),Z700,Z700⟩,⟨Z1331,Z5857,Z1331,Z1331⟩,⟨(R (R u46 (R (R Z2351 u14 14) u38 38) 46) u174 174),(R Z6862 u104 104),(R (R u46 (R (R Z2351 u14 14) u38 38) 46) u174 174),(R (R u46 (R (R Z2351 u14 14) u38 38) 46) u174 174)⟩,⟨(R u121 Z3138 121),Z7678,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z814,(R (R Z5088 u14 14) u22 22),Z814,Z814⟩,⟨Z1496,(R Z6224 u118 118),Z1496,Z1496⟩,⟨(R Z2564 u34 34),Z7169,(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z849 1),(R Z5144 u14 14),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1541,Z6334,Z1541,Z1541⟩,⟨Z2627,(R Z7235 u118 118),Z2627,Z2627⟩⟩,⟨⟨(R Z347 u69 69),Z3881,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1018,Z5383,Z1018,Z1018⟩,⟨Z1656,(R Z6590 u118 118),Z1656,Z1656⟩,⟨(R Z2828 u183 183),(R Z7419 u85 85),(R Z2828 u183 183),(R Z2828 u183 183)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4777 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1208,Z5594,Z1208,Z1208⟩,⟨(R u98 Z2163 98),Z6782,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2948 57),(R (R Z7570 u85 85) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z739,(R Z4952 u22 22),Z739,Z739⟩,⟨(R u91 Z1383 91),Z5995,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2414,Z7067,Z2414,Z2414⟩,⟨Z3219,Z7723,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3566,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z914,(R Z5190 u14 14),Z914,Z914⟩,⟨(R u27 Z1566 27),Z6394,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2654,(R Z7287 u118 118),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z408 1),(R Z4123 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1037,Z5412,Z1037,Z1037⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z6620 u104 104) u118 118),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2862,(R Z7453 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z592,(R Z4813 u8 8),Z592,Z592⟩,⟨Z1237,Z5734,Z1237,Z1237⟩,⟨(R u44 Z2226 44),(R Z6814 u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2982 121),(R (R Z7608 u85 85) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z761,Z5021,Z761,Z761⟩,⟨(R u27 Z1400 27),Z6026,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 (R u44 Z2446 44) 46),Z7107,(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,⟨Z3259,Z7789,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R Z5314 u22 22),Z936,Z936⟩,⟨Z1614,Z6458,Z1614,Z1614⟩,⟨Z2682,(R Z7328 u85 85),Z2682,Z2682⟩⟩,⟨⟨(R (R Z484 u14 14) u138 138),Z4663,(R (R Z484 u14 14) u138 138),(R (R Z484 u14 14) u138 138)⟩,⟨Z1148,(R Z5457 u22 22),Z1148,Z1148⟩,⟨(R u37 Z1880 37),(R Z6706 u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2879,Z7484,Z2879,Z2879⟩⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u141 141),(R Z4851 u8 8),(R (R (R Z639 u5 5) u14 14) u141 141),(R (R (R Z639 u5 5) u14 14) u141 141)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5820,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2242 44),Z6837,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z3099 u108 108),Z7642,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z796,(R (R Z5073 u14 14) u22 22),Z796,Z796⟩,⟨Z1447,(R Z6158 u118 118),Z1447,Z1447⟩,⟨(R Z2511 u177 177),Z7143,(R Z2511 u177 177),(R Z2511 u177 177)⟩,⟨Z3277,(R (R Z7816 u104 104) u118 118),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z184,Z3835,Z184,Z184⟩,⟨Z985,Z5345,Z985,Z985⟩,⟨Z1640,(R Z6503 u104 104),Z1640,Z1640⟩,⟨(R u37 Z2719 37),(R Z7373 u104 104),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z507,(R (R (R Z4753 u8 8) u14 14) u22 22),Z507,Z507⟩,⟨Z1174,(R Z5492 u22 22),Z1174,Z1174⟩,⟨(R u36 Z2017 36),Z6752,(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨(R u121 Z2932 121),(R Z7536 u118 118),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4899 u8 8),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1348,Z5871,Z1348,Z1348⟩,⟨Z2382,(R Z6878 u118 118),Z2382,Z2382⟩,⟨(R u46 Z3161 46),Z7683,(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨Z818,(R (R Z5093 u14 14) u22 22),Z818,Z818⟩,⟨Z1504,Z6258,Z1504,Z1504⟩,⟨Z2571,Z7193,Z2571,Z2571⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z878 u85 85),(R Z5165 u14 14),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1547,(R Z6350 u85 85),Z1547,Z1547⟩,⟨Z2636,Z7244,Z2636,Z2636⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3885,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1025,Z5389,Z1025,Z1025⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6596,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2837,Z7425,Z2837,Z2837⟩⟩,⟨⟨Z565,(R Z4795 u8 8),Z565,Z565⟩,⟨(R (R Z1223 u22 22) u152 152),Z5636,(R (R Z1223 u22 22) u152 152),(R (R Z1223 u22 22) u152 152)⟩,⟨(R u44 Z2179 44),Z6789,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2953 57),(R Z7576 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z748,(R Z4958 u22 22),Z748,Z748⟩,⟨(R u91 Z1388 91),(R Z5999 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7078,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3236,Z7728,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3574,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z921,(R Z5209 u22 22),Z921,Z921⟩,⟨(R u91 Z1580 91),(R Z6416 u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u36 Z2659 36),Z7292,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z429,(R Z4163 u14 14),Z429,Z429⟩,⟨(R (R (R Z1063 u5 5) u22 22) u149 149),(R Z5424 u22 22),(R (R (R Z1063 u5 5) u22 22) u149 149),(R (R (R Z1063 u5 5) u22 22) u149 149)⟩,⟨(R u36 Z1824 36),(R Z6626 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2867,Z7459,Z2867,Z2867⟩⟩,⟨⟨Z603,(R Z4822 u8 8),Z603,Z603⟩,⟨Z1242,Z5747,Z1242,Z1242⟩,⟨(R u44 Z2230 44),Z6820,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7623 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z766,Z5029,Z766,Z766⟩,⟨(R u27 Z1404 27),Z6114,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2450 46),Z7114,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3265,Z7793,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z945 27),(R Z5320 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1622,(R Z6463 u104 104),Z1622,Z1622⟩,⟨Z2691,(R Z7340 u118 118),Z2691,Z2691⟩⟩,⟨⟨Z489,(R (R Z4736 u8 8) u22 22),Z489,Z489⟩,⟨Z1152,(R Z5463 u22 22),Z1152,Z1152⟩,⟨(R u37 Z1959 37),Z6736,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2890,(R (R Z7493 u85 85) u104 104),Z2890,Z2890⟩⟩,⟨⟨Z645,(R Z4857 u8 8),Z645,Z645⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5847,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6852,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R Z3103 u108 108),(R Z7657 u118 118),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R (R Z803 u8 8) u14 14) u144 144),(R Z5077 u14 14),(R (R (R Z803 u8 8) u14 14) u144 144),(R (R (R Z803 u8 8) u14 14) u144 144)⟩,⟨Z1469,Z6168,Z1469,Z1469⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7149 u104 104) u118 118),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3282,(R Z7846 u118 118),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3858,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z993,Z5351,Z993,Z993⟩,⟨Z1644,Z6526,Z1644,Z1644⟩,⟨(R (R Z2774 u38 38) u182 182),(R Z7392 u118 118),(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩⟩,⟨⟨Z511,(R (R Z4757 u8 8) u14 14),Z511,Z511⟩,⟨Z1183,(R Z5503 u22 22),Z1183,Z1183⟩,⟨(R Z2086 u169 169),(R Z6761 u118 118),(R Z2086 u169 169),(R Z2086 u169 169)⟩,⟨(R u121 Z2936 121),(R Z7542 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z725,(R (R Z4906 u14 14) u22 22),Z725,Z725⟩,⟨Z1355,(R Z5922 u104 104),Z1355,Z1355⟩,⟨Z2391,(R Z6882 u118 118),Z2391,Z2391⟩,⟨(R u46 Z3174 46),Z7687,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z823,(R (R Z5099 u14 14) u22 22),Z823,Z823⟩,⟨(R (R (R Z1524 u14 14) u22 22) u158 158),(R Z6263 u104 104),(R (R (R Z1524 u14 14) u22 22) u158 158),(R (R (R Z1524 u14 14) u22 22) u158 158)⟩,⟨(R u98 Z2583 98),Z7211,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z904 u22 22) u146 146),(R Z5176 u14 14),(R (R Z904 u22 22) u146 146),(R (R Z904 u22 22) u146 146)⟩,⟨Z1551,Z6368,Z1551,Z1551⟩,⟨Z2644,Z7263,Z2644,Z2644⟩⟩,⟨⟨Z396,(R (R Z3991 u8 8) u22 22),Z396,Z396⟩,⟨Z1029,Z5399,Z1029,Z1029⟩,⟨(R u102 (R u98 Z1757 98) 102),(R Z6610 u104 104),(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨(R (R Z2853 u103 103) u117 117),(R Z7431 u118 118),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4802 u8 8) u22 22),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1228,Z5656,Z1228,Z1228⟩,⟨Z2214,Z6797,Z2214,Z2214⟩,⟨(R u121 Z2974 121),(R (R Z7585 u85 85) u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z752,(R Z4963 u22 22),Z752,Z752⟩,⟨(R u91 Z1392 91),Z6016,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2435,(R Z7087 u104 104),Z2435,Z2435⟩,⟨Z3241,Z7732,Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z88,Z88⟩,⟨Z926,(R Z5219 u22 22),Z926,Z926⟩,⟨(R u91 Z1590 91),(R (R Z6420 u85 85) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2665,(R Z7304 u118 118),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z443 65),Z4271,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1068 u5 5) u149 149),(R Z5436 u22 22),(R (R Z1068 u5 5) u149 149),(R (R Z1068 u5 5) u149 149)⟩,⟨(R u36 Z1828 36),(R Z6689 u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2871,(R (R Z7465 u104 104) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R Z613 u108 108),(R Z4826 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1249,Z5751,Z1249,Z1249⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6826 u118 118),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7630 u85 85) u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z772,Z5039,Z772,Z772⟩,⟨(R u91 Z1424 91),Z6135,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2454 44),(R Z7120 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3269,(R Z7808 u104 104),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3780,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z967 91),(R Z5325 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1628,(R Z6482 u118 118),Z1628,Z1628⟩,⟨(R Z2697 u100 100),(R Z7350 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z496,(R Z4744 u8 8),Z496,Z496⟩,⟨Z1162,(R Z5481 u22 22),Z1162,Z1162⟩,⟨(R u37 Z1969 37),Z6743,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7508,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z4882 u8 8),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1324,Z5851,Z1324,Z1324⟩,⟨(R u46 Z2332 46),(R Z6858 u104 104),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u57 Z3112 57),(R Z7663 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z808,(R Z5084 u14 14),Z808,Z808⟩,⟨Z1483,(R Z6202 u104 104),Z1483,Z1483⟩,⟨Z2552,(R Z7164 u118 118),Z2552,Z2552⟩,⟨Z3292,(R Z7852 u118 118),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z317,Z3862,Z317,Z317⟩,⟨Z1004,Z5361,Z1004,Z1004⟩,⟨Z1648,(R Z6571 u104 104),Z1648,Z1648⟩,⟨(R (R (R Z2779 u22 22) u38 38) u182 182),(R Z7396 u118 118),(R (R (R Z2779 u22 22) u38 38) u182 182),(R (R (R Z2779 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4762 u8 8) u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1195 u85 85),(R Z5507 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6770,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2940 121),Z7557,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z729,Z4921,Z729,Z729⟩,⟨(R u27 Z1363 27),Z5970,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2400,(R Z7045 u104 104),Z2400,Z2400⟩,⟨Z3188,(R Z7702 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z827,(R Z5111 u14 14),Z827,Z827⟩,⟨Z1530,Z6294,Z1530,Z1530⟩,⟨Z2600,(R (R Z7219 u85 85) u104 104),Z2600,Z2600⟩,Z3310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37396 ok37396)
