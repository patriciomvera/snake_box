import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s39456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792889672658288700) (lf 7305757420083579682852) (lf 57349)) (node (lf 15235080355) (lf 1008889888743620632) (lf 15235080355) (lf 15235080355)) (node (lf 12819325087) (lf 8855301941074556616748) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 7305757404690416893960) (lf 1876069) (lf 1876069))) (node (node (lf 122891) (lf 116061638510497148659695712) (lf 120958896275516) (lf 122891)) (node (lf 1044936279962468516) (lf 954870335063883822) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876611) (lf 9298276029010826690656) (lf 876611) (lf 876611)) (node (lf 136905372803301) (lf 7305757406889440149516) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2080563219) (lf 3490079) (lf 1153049056546455632) (lf 2080563219)) (node (lf 62126769446953) (lf 1026938372113596502) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269653364884) (lf 10738393120) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192090855) (lf 8117459183229922230286) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14832607381) (lf 3342685) (lf 14832607381) (lf 14832607381)) (node (lf 16711688377) (lf 9371900836136794882072) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 17181335680) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389599349) (lf 8191246166121964421146) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597573) (lf 139104664395965) (lf 108856349163562) (lf 1597573)) (node (lf 125905692565667) (lf 1135014319085289502) (lf 125905692565667) (lf 125905692565667)) (node (lf 96718788228421268288241712) (lf 7084387489496965791790) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134706081079461) (lf 9445624753240890982408) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9961593097067773902854) (lf 141304224686273) (lf 130855172161606) (lf 9961593097067773902854)) (node (lf 24741897609229) (lf 963877534721294388) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925259) (lf 9127223304) (lf 1925259) (lf 1925259)) (node (lf 8255266859) (lf 9445624755439914237964) (lf 8255266859) (lf 8255266859))) (node (node (lf 2214797333) (lf 3195179) (lf 2214797333) (lf 2214797333)) (node (lf 33538661720085) (lf 1135030260728823904) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510272597) (lf 103366105989162) (lf 6510272597) (lf 6510272597)) (node (lf 1974385) (lf 720657309608706068) (lf 1974385) (lf 1974385))) (node (node (lf 52228882915343) (lf 3195245) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126003273486450842) (lf 6641611585233067819048) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025162911) (lf 130853897093200) (lf 123710025162911) (lf 123710025162911)) (node (lf 16443547861) (lf 10737762336) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409392645) (lf 141304358887647) (lf 999907975236206634) (lf 1409392645)) (node (lf 3154452519) (lf 1026927928699289640) (lf 3154452519) (lf 3154452519)) (node (lf 1597507) (lf 8855301945472603127860) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 639588118269378572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 3326211) (lf 129757942218856) (lf 1204243)) (node (lf 130304812884133) (lf 1135009370007896122) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731087) (lf 12013633548) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091627) (lf 87970459942926) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 32437673615379) (lf 3408183) (lf 32437673615379) (lf 32437673615379)) (node (lf 466983) (lf 1135033563021803622) (lf 466983) (lf 466983)) (node (lf 991329) (lf 12013142064) (lf 991329) (lf 991329)) (node (lf 70926084153425) (lf 129752305074196) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 8191210140627843104910) (lf 3473779) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187757) (lf 7896161319033439420456) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510338129) (lf 8707493781512778776584) (lf 6510338129) (lf 6510338129)) (node (lf 136905641238713) (lf 122056528871456) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 10134560903) (lf 70927023808625) (lf 655408) (lf 10134560903)) (node (lf 57727649128485) (lf 1008913530458210348) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575395639430) (lf 9150666030031676768320) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642341) (lf 738667310071709708) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10182836929063844724740) (lf 3244303) (lf 8707863110767084290118) (lf 10182836929063844724740)) (node (lf 131403384938639) (lf 1144019867797536832) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 1112497969141694478) (lf 14698586323) (lf 14698586323)) (node (lf 9298240007368015970476) (lf 78070694674446) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12684894363) (lf 3162443) (lf 12684894363) (lf 12684894363)) (node (lf 1515577) (lf 6862963498122637312024) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 1466448) (lf 16846135515) (lf 16846135515)) (node (lf 2023669) (lf 10335109146) (lf 2023669) (lf 2023669))) (node (node (lf 15100813471) (lf 3408255) (lf 15100813471) (lf 15100813471)) (node (lf 16980091053) (lf 6862972516317008347180) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490653) (lf 738665108900970504) (lf 141302345490653) (lf 141302345490653)) (node (lf 16980598971) (lf 1153009474127659040) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 90119) (lf 141304224768189) (lf 120957285662756) (lf 90119)) (node (lf 29140078370853) (lf 1035935126880305176) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 8265096202707324796972) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971941) (lf 9127460872) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1171595) (lf 141304359002353) (lf 130854501072956) (lf 1171595)) (node (lf 32438747504683) (lf 1026927929101942830) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679555) (lf 9150621013826612281444) (lf 1679555) (lf 1679555)) (node (lf 1117024664621465828) (lf 120955675049996) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10268893319) (lf 3277089) (lf 8781650099156684619868) (lf 10268893319)) (node (lf 11216124835161333678124) (lf 1117010368419266646) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1761367) (lf 98417296883748) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 9445624756539425865742) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 990895282853200020) (lf 3318163) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9150449853405299277976) (lf 9150593950447406153752) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832804045) (lf 1044943977214443590) (lf 14832804045) (lf 14832804045)) (node (lf 8389566565) (lf 990876586591518746) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597575) (lf 9445872513900345000124) (lf 891816085010481194) (lf 1597575)) (node (lf 125905692598437) (lf 783718703467708456) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228420168508112928) (lf 8265096203806836424750) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1099008066820260004) (lf 1062924286098538504) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10671480967) (lf 141303956119745) (lf 15570108496) (lf 10671480967)) (node (lf 59926403964941) (lf 1026927929504596020) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906480269) (lf 98415418146824) (lf 15906480269) (lf 15906480269)) (node (lf 16040943843) (lf 1062926485121794060) (lf 16040943843) (lf 16040943843))) (node (node (lf 88520954929301) (lf 3440943) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568007182266614972436) (lf 1035953271707844708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 794711) (lf 108863664209962) (lf 794711) (lf 794711)) (node (lf 70926084202601) (lf 9932455956) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 122606352326811) (lf 3342701) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026797) (lf 9297942731852075089960) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 140754065293392) (lf 140202699579551) (lf 140202699579551)) (node (lf 991351) (lf 1071944679626719264) (lf 991351) (lf 991351)))) (node (node (node (lf 10000343173) (lf 140204578824383) (lf 122052099571754) (lf 10000343173)) (node (lf 15503532199) (lf 1135014319756378152) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 8265006138411358617658) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 7305604284502109274124) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5570256915) (lf 3211529) (lf 140753327095916) (lf 5570256915)) (node (lf 129753983254668) (lf 963877535526600768) (lf 129753983254668) (lf 129753983254668)) (node (lf 16040845519) (lf 1112497969007476748) (lf 16040845519) (lf 16040845519)) (node (lf 132507057823949) (lf 738668407033200654) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10404369013426501148682) (lf 3391803) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1515687) (lf 1135039056821846128) (lf 1515687) (lf 1515687)) (node (lf 12691900407449786155032) (lf 130853897093168) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 111225898279995991730552880) (lf 8707754996888236507156) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 53330676293663) (lf 3408249) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021045) (lf 9150548923247225389096) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689952801) (lf 639585919246123016) (lf 53332689952801) (lf 53332689952801)) (node (lf 1153058410315284664) (lf 140748226822176) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 11208351879) (lf 70927023743041) (lf 15838576688) (lf 11208351879)) (node (lf 89464347790445215167578120) (lf 1080958477897957420) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 5436399625) (lf 9372062987713613070400) (lf 5436399625) (lf 5436399625)) (node (lf 66527500738601) (lf 9395585036) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10182981059645083369476) (lf 3178773) (lf 9445795924111591833670) (lf 10182981059645083369476)) (node (lf 130853629116558) (lf 1008922877850550356) (lf 130853629116558) (lf 130853629116558)) (node (lf 8043744303020015894674) (lf 1071955127135223822) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826572574827) (lf 846754800640425998) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14832328853) (lf 3342667) (lf 14832328853) (lf 14832328853)) (node (lf 8120639541) (lf 8855211858086892765208) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 14765416540) (lf 14967070875) (lf 14967070875)) (node (lf 2007219) (lf 10335158298) (lf 2007219) (lf 2007219))) (node (node (lf 1581217) (lf 3539327) (lf 1581217) (lf 1581217)) (node (lf 4362592303) (lf 6862999537914772619308) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 738665111048454152) (lf 140752589668572) (lf 140752589668572)) (node (lf 16846250171) (lf 8781650066171335786528) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 286739) (lf 141304224719085) (lf 130852890460196) (lf 286739)) (node (lf 55528894275589) (lf 1135014318682636312) (lf 55528894275589) (lf 55528894275589)) (node (lf 35738356162593) (lf 9298167914032467279916) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604255219359170596) (lf 129751499767816) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 1206988890263601156) (lf 141304358969569) (lf 8707755018878469062716) (lf 1206988890263601156)) (node (lf 90068884532266470469812234) (lf 1080971124630487086) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695939) (lf 9372063014101892137072) (lf 1695939) (lf 1695939)) (node (lf 1117024664621465768) (lf 130851279847436) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10671546503) (lf 3227941) (lf 10671546503) (lf 10671546503)) (node (lf 483379) (lf 1026943873429831776) (lf 483379) (lf 483379)) (node (lf 122609976631447) (lf 16577232932) (lf 122609976631447) (lf 122609976631447)) (node (lf 140203773485231) (lf 1062927584633421838) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302559) (lf 3391845) (lf 1302559) (lf 1302559)) (node (lf 67623924883483) (lf 7084324430306089467934) (lf 67623924883483) (lf 67623924883483)) (node (lf 69825498701855) (lf 1153030368271532102) (lf 69825498701855) (lf 69825498701855)) (node (lf 7852433461) (lf 1071941381092147226) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335443) (lf 2089087) (lf 14764703786) (lf 1335443)) (node (lf 125906229502117) (lf 864783496760524840) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 9150666020136072118318) (lf 141300197728441) (lf 141300197728441)) (node (lf 108203214782563847118798886) (lf 9445723832432693313544) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805698701) (lf 9482770506747171569856) (lf 122060555403356) (lf 10805698701)) (node (lf 33538393350157) (lf 1116999922052169780) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376005711) (lf 1153019920025387016) (lf 6376005711) (lf 6376005711)) (node (lf 68726792478821) (lf 81373390077966) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 101715631349909) (lf 3309873) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996881045) (lf 1117018061242564708) (lf 103915996881045) (lf 103915996881045)) (node (lf 712729) (lf 122057803939882) (lf 712729) (lf 712729)) (node (lf 70926084202545) (lf 81369229557780) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 87421577519247) (lf 3285391) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860077) (lf 8264952085320225423400) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161129118) (lf 1044957171353976926) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089207) (lf 999887084515098656) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11074183301) (lf 9445881521099733975230) (lf 140746078945322) (lf 11074183301)) (node (lf 15503581351) (lf 810742500255236140) (lf 15503581351) (lf 15503581351)) (node (lf 6912860231) (lf 9298167921729048674362) (lf 6912860231) (lf 6912860231)) (node (lf 66527500755045) (lf 87970325725196) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403111059) (lf 3178765) (lf 1062958370958999622) (lf 10403111059)) (node (lf 26941189349415) (lf 1026927930309902400) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223439) (lf 1044933529236733964) (lf 6510223439) (lf 6510223439)) (node (lf 132507057627309) (lf 8191093037137563779086) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14698143899) (lf 3309885) (lf 14698143899) (lf 14698143899)) (node (lf 1466535) (lf 1135043458626453624) (lf 1466535) (lf 1466535)) (node (lf 6241869851) (lf 990895284127760444) (lf 6241869851) (lf 6241869851)) (node (lf 141303419347177) (lf 1062930883168305172) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1297089473536073758) (lf 3219847) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12953559221) (lf 9298167911833444024360) (lf 12953559221) (lf 12953559221)) (node (lf 6510321697) (lf 6051225685288554807304) (lf 6510321697) (lf 6510321697)) (node (lf 8523849851) (lf 8707755003485306273824) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1122313) (lf 70926889590849) (lf 122052099571760) (lf 1122313)) (node (lf 92919941079177) (lf 1135001673426501676) (lf 92919941079177) (lf 92919941079177)) (node (lf 860241) (lf 8855446078252865290324) (lf 860241) (lf 860241)) (node (lf 7584161833) (lf 1152998479011069964) (lf 7584161833) (lf 7584161833))) (node (node (lf 14295408787) (lf 3326229) (lf 1062970465587003472) (lf 14295408787)) (node (lf 35737416622125) (lf 1080980466318344203) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995624981) (lf 98416625844250) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826572574767) (lf 9530114062) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10805747853) (lf 3293521) (lf 10805747853) (lf 10805747853)) (node (lf 3825541145) (lf 7822284261949826400280) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 15570108467) (lf 1810525) (lf 1810525)) (node (lf 2056419) (lf 10335420442) (lf 2056419) (lf 2056419))) (node (node (lf 123708011454617) (lf 107215269134347) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341883) (lf 9297969755648862617644) (lf 8523341883) (lf 8523341883)) (node (lf 140752589652128) (lf 9127149576) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926889607277) (lf 90165322530852) (lf 70926889607277) (lf 70926889607277))))) (node (node (node (node (lf 1106053) (lf 141304224653501) (lf 1071946878650286116) (lf 1106053)) (node (lf 95119098552483) (lf 1008893184392585246) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567473) (lf 9298276000423524368428) (lf 70922862567473) (lf 70922862567473)) (node (lf 130307497681061) (lf 8117459179931387346952) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 11610988677) (lf 141304224751857) (lf 120959567364166) (lf 11610988677)) (node (lf 33538393350187) (lf 837768496066019380) (lf 33538393350187) (lf 33538393350187)) (node (lf 1794243) (lf 108863664611398) (lf 1794243) (lf 1794243)) (node (lf 7315742763) (lf 8191246158425383026700) (lf 7315742763) (lf 7315742763))) (node (node (lf 1253401) (lf 3424553) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 1080987063388209219) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 999897534573559844) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8855513644349823500462) (lf 8781650056275731136526) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 52229017165851) (lf 3359079) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001528610971) (lf 6862963506918730334248) (lf 138001528610971) (lf 138001528610971)) (node (lf 105785658228184424664121374) (lf 129749620490291) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16712114357) (lf 738678302637850656) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1089541) (lf 115457138711704186634616894) (lf 15972810794) (lf 1089541)) (node (lf 8412490009117514285188) (lf 963877533915988008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 8264979113515059462196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777095) (lf 8781713103371979554824) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9530605704) (lf 3162371) (lf 127558247841886) (lf 9530605704)) (node (lf 59927477723173) (lf 878307492936286266) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731143) (lf 135799081615372) (lf 7449731143) (lf 7449731143)) (node (lf 68727060930605) (lf 7305604285601620901902) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 828750302635278484) (lf 3424565) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759956) (lf 1144039659006836836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510256153) (lf 140749501890602) (lf 6510256153) (lf 6510256153)) (node (lf 62129722695729) (lf 108861583835156) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 122608365592719) (lf 3482023) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810925) (lf 8264979106917989695528) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338141) (lf 1153052358504087662) (lf 6510338141) (lf 6510338141)) (node (lf 8658034793) (lf 8781496943784004911136) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 1543626759) (lf 70927023841401) (lf 1153049056546455594) (lf 1543626759)) (node (lf 26940786663461) (lf 864785695783780396) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044231) (lf 8855446067257749012544) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584161895) (lf 738667307924226060) (lf 7584161895) (lf 7584161895))) (node (node (lf 1220629) (lf 3293453) (lf 8560280150977884684358) (lf 1220629)) (node (lf 61027123601455) (lf 1116998270033264704) (lf 61027123601455) (lf 61027123601455)) (node (lf 1728595) (lf 806234502782550030) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 78070694625294) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 120409073868947) (lf 3440961) (lf 120409073868947) (lf 120409073868947)) (node (lf 2023615) (lf 1144052856904466556) (lf 2023615) (lf 2023615)) (node (lf 6107586587) (lf 13289021510) (lf 6107586587) (lf 6107586587)) (node (lf 140753663525096) (lf 7305631313796454940698) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12953329823) (lf 3441021) (lf 12953329823) (lf 12953329823)) (node (lf 16980123837) (lf 9150666016837537234984) (lf 16980123837) (lf 16980123837)) (node (lf 8657838161) (lf 8559982879317617229832) (lf 8657838161) (lf 8657838161)) (node (lf 8255266875) (lf 999887084515360800) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 10268778629) (lf 70926621089889) (lf 1071978764487606320) (lf 10268778629)) (node (lf 128105521160357) (lf 837765197531136046) (lf 128105521160357) (lf 128105521160357)) (node (lf 745551) (lf 9150612004428334268512) (lf 745551) (lf 745551)) (node (lf 128108608659625) (lf 76971183046668) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14295670933) (lf 3277083) (lf 1062971565098647632) (lf 14295670933)) (node (lf 62126769446959) (lf 1117009268907638868) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785941) (lf 84670381948954) (lf 121510330785941) (lf 121510330785941)) (node (lf 110621361578709332567834670) (lf 129751902421006) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14832377997) (lf 3178845) (lf 14832377997) (lf 14832377997)) (node (lf 12416622745) (lf 8265096191712208519192) (lf 12416622745) (lf 12416622745)) (node (lf 1567320846489067610) (lf 15839158380) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1859763) (lf 129752707727386) (lf 1859763) (lf 1859763))) (node (node (lf 2886000675) (lf 878300893584719896) (lf 2886000675) (lf 2886000675)) (node (lf 12953575599) (lf 9150422824656682041388) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 1152996279987814408) (lf 15772475619) (lf 15772475619)) (node (lf 70926889492541) (lf 891802890870849572) (lf 70926889492541) (lf 70926889492541)))))) (node (node (node (node (node (lf 155653) (lf 114852565098911132447113276) (lf 8707709969688055742500) (lf 155653)) (node (lf 1017911383462019235) (lf 1008913529116033048) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325179) (lf 9150449846254446313516) (lf 17114325179) (lf 17114325179)) (node (lf 59930430972003) (lf 846751502105542664) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 221195) (lf 116061638510497148122693696) (lf 122058407919676) (lf 221195)) (node (lf 1044928033423917192) (lf 963877534318641198) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 876635) (lf 9372063005305799114848) (lf 876635) (lf 876635)) (node (lf 132506789388457) (lf 8707709956493916209164) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5838725143) (lf 3178785) (lf 1071986461069115472) (lf 5838725143)) (node (lf 11215908654132681343016) (lf 1026938375871692886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134154714497172) (lf 16577200160) (lf 134154714497172) (lf 134154714497172)) (node (lf 140203907735787) (lf 8191246159524894654478) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14832607373) (lf 3162463) (lf 14832607373) (lf 14832607373)) (node (lf 12416524441) (lf 8265105198911463276568) (lf 12416524441) (lf 12416524441)) (node (lf 15101305045) (lf 108863664291910) (lf 15101305045) (lf 15101305045)) (node (lf 8121131109) (lf 8707755000186771390490) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1138823) (lf 139104127525053) (lf 5369102378) (lf 1138823)) (node (lf 125906229436579) (lf 1144021518340046878) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241696) (lf 8855274920576303972398) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1099008067021611234) (lf 990866690986868744) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 9961593105863866925062) (lf 141304224555201) (lf 140750776959046) (lf 9961593105863866925062)) (node (lf 59926403964965) (lf 1008905281906409524) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634058124478226382986) (lf 12013600776) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040960235) (lf 990868890010124300) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677893641) (lf 3244331) (lf 1677893641) (lf 1677893641)) (node (lf 64324987297813) (lf 1135030264486920288) (lf 64324987297813) (lf 64324987297813)) (node (lf 712789) (lf 417834) (lf 712789) (lf 712789)) (node (lf 70926084202605) (lf 90169885884436) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 86441664369572614550765582) (lf 3244397) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1126004372998078618) (lf 6862972514117985091624) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862815) (lf 140746078945331) (lf 140202833862815) (lf 140202833862815)) (node (lf 16443547829) (lf 891800691847544864) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483134469) (lf 141304358887615) (lf 1062958370958917674) (lf 2483134469)) (node (lf 6912548903) (lf 1035935127954047016) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 9298023803242437673012) (lf 581699) (lf 581699)) (node (lf 9076870068535266394310) (lf 8781289767206029213708) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 3547567) (lf 130857453863016) (lf 1543675923)) (node (lf 130303739076749) (lf 1135014320964337722) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 9396215820) (lf 14966972615) (lf 14966972615)) (node (lf 132507057873069) (lf 7305631307199385174030) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 50031738740763) (lf 3424567) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123072213014) (lf 1144040762276560998) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 794649) (lf 120958292295728) (lf 794649) (lf 794649)) (node (lf 70926084153393) (lf 130851816718356) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 8191210140077751713934) (lf 3539315) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559227) (lf 8265096200508301541416) (lf 12953559227) (lf 12953559227)) (node (lf 8657838175) (lf 6051171642093026263048) (lf 8657838175) (lf 8657838175)) (node (lf 141303956185273) (lf 127554087092256) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11208302727) (lf 70927023808609) (lf 14764703792) (lf 11208302727)) (node (lf 57727112224777) (lf 1026915282369413164) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466157489704943750) (lf 9298239982621621616704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161893) (lf 8707601870102859120652) (lf 7584161893) (lf 7584161893))) (node (node (lf 10182981044251920580612) (lf 3260687) (lf 8781650087062056714310) (lf 10182981044251920580612)) (node (lf 131404458745999) (lf 1144021520621748288) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 98415820800014) (lf 14698602707) (lf 14698602707)) (node (lf 9298226494919463764140) (lf 1071934784022118414) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14832378011) (lf 3195211) (lf 14832378011) (lf 14832378011)) (node (lf 4362543157) (lf 7084324427007554584600) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 974928) (lf 14832853147) (lf 14832853147)) (node (lf 2056437) (lf 84667764391962) (lf 2056437) (lf 2056437))) (node (node (lf 1319065) (lf 3441023) (lf 1319065) (lf 1319065)) (node (lf 9298023808194401697964) (lf 7084333445201925619756) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025212065) (lf 6936714436824497684488) (lf 123710025212065) (lf 123710025212065)) (node (lf 17114816747) (lf 8191345248612301635616) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 155655) (lf 139105067180253) (lf 122056797306916) (lf 155655)) (node (lf 55528357437477) (lf 1080947482781679640) (lf 55528357437477) (lf 55528357437477)) (node (lf 9371810785588751483038) (lf 9150539918246993887276) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604257418583777378) (lf 120955406614536) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1269899) (lf 141304359002337) (lf 140750105870396) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1035935128356700206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794253) (lf 9150666049822886068324) (lf 1794253) (lf 1794253)) (node (lf 9150666052579048063144) (lf 122055186694156) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429659287) (lf 3293473) (lf 9445732885811436437596) (lf 14429659287)) (node (lf 11216124835161333661736) (lf 1135024766928781398) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6376054855) (lf 98417296932900) (lf 6376054855) (lf 6376054855)) (node (lf 140203907735759) (lf 990869989521752078) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 990895282853200012) (lf 3342687) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1531963) (lf 9371954879332323426328) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 1062958375723958342) (lf 16980353237) (lf 16980353237)) (node (lf 8389566549) (lf 999883785980477466) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1204363) (lf 9445872513899808129212) (lf 1071960072789655594) (lf 1204363)) (node (lf 125906229469349) (lf 878297596123529256) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691421857) (lf 8855392014166615818286) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008067021611172) (lf 1071931485487497224) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 11745353871) (lf 141303419248833) (lf 15838576720) (lf 11745353871)) (node (lf 33538393350181) (lf 1035935128759353396) (lf 33538393350181) (lf 33538393350181)) (node (lf 129757137707148) (lf 74774777298952) (lf 129757137707148) (lf 129757137707148)) (node (lf 16846282987) (lf 1071933684510752780) (lf 16846282987) (lf 16846282987))) (node (node (lf 84122774184073) (lf 3178801) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916265447589) (lf 1080989264223535204) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967255) (lf 12013142058) (lf 8120967255) (lf 8120967255)) (node (lf 62129856913489) (lf 81369229508628) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 122606352326807) (lf 3162479) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311931) (lf 9371729708147047514152) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 1044956071842349148) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1040503) (lf 10737811488) (lf 1040503) (lf 1040503)))) (node (node (node (lf 11074084997) (lf 140203773386943) (lf 127550328799274) (lf 11074084997)) (node (lf 11745419427) (lf 1144021519011135528) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 8855301948771138011194) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 693631313797922828) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 3227913) (lf 140753461313646) (lf 10134659219)) (node (lf 129754989961356) (lf 1008911878976176192) (lf 129754989961356) (lf 129754989961356)) (node (lf 14966972559) (lf 98415686582284) (lf 14966972559) (lf 14966972559)) (node (lf 132507057823917) (lf 6936714440123032567822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10404369013426299748362) (lf 3522875) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1515671) (lf 1135039060579942512) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 12617932860) (lf 1794139) (lf 1794139)) (node (lf 132507192107241) (lf 8781541973183208931348) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 53330676293657) (lf 3424633) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107373) (lf 8412724196293774934056) (lf 12685107373) (lf 12685107373)) (node (lf 70925010329633) (lf 8559928836122088685576) (lf 70925010329633) (lf 70925010329633)) (node (lf 1121531563521933496) (lf 891800692518862880) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13355835527) (lf 70927023611969) (lf 15972810800) (lf 13355835527)) (node (lf 89464347826474012186542088) (lf 1080958476085649452) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 860231) (lf 9372081002112122585152) (lf 860231) (lf 860231)) (node (lf 7047258153) (lf 891789696731267084) (lf 7047258153) (lf 7047258153))) (node (node (lf 10182981059645284720644) (lf 3195157) (lf 9445804931310846591046) (lf 10182981059645284720644)) (node (lf 130854635823246) (lf 1026937272601968724) (lf 130854635823246) (lf 130854635823246)) (node (lf 1744981) (lf 98416223191060) (lf 1744981) (lf 1744981)) (node (lf 62129856929839) (lf 8781496933888400261134) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12684845197) (lf 3178833) (lf 12684845197) (lf 12684845197)) (node (lf 4362543145) (lf 9150359763266782461976) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 14764925020) (lf 14698569883) (lf 14698569883)) (node (lf 2056439) (lf 7305757414586021543962) (lf 2056439) (lf 2056439))) (node (node (lf 1843361) (lf 3211649) (lf 1843361) (lf 1843361)) (node (lf 8523358271) (lf 7084360466799689891884) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095008) (lf 8117306057544056471560) (lf 123709958095008) (lf 123709958095008)) (node (lf 16846119099) (lf 9445732852826087604256) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 548883) (lf 141304224719069) (lf 140748495257636) (lf 548883)) (node (lf 88253503491431971867082756) (lf 1144021517937393688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862583857) (lf 9371954890327439704108) (lf 70922862583857) (lf 70922862583857)) (node (lf 13134604257418583777316) (lf 130851011411976) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 147337511018506) (lf 141304358969537) (lf 8781541995173441486908) (lf 147337511018506)) (node (lf 90068884532267569981440010) (lf 1116999921649516590) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794255) (lf 9372081028500401651824) (lf 1794255) (lf 1794255)) (node (lf 1117024664621449384) (lf 140746884644876) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 14429708439) (lf 3260709) (lf 14429708439) (lf 14429708439)) (node (lf 417827) (lf 1035951072684589152) (lf 417827) (lf 417827)) (node (lf 118211661586583) (lf 891811143516471332) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203773452463) (lf 1071934784022380558) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18144022454295) (lf 3424613) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124558541550665770) (lf 8264916051025648255006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451359) (lf 122057803939920) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980582645) (lf 1153006175592775706) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597587) (lf 70927023726687) (lf 14898937898) (lf 1597587)) (node (lf 125906229436549) (lf 864783491928686632) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728417) (lf 9298239972726016966702) (lf 141300197728417) (lf 141300197728417)) (node (lf 108203214755541699262988326) (lf 8560289124092278980616) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10805698697) (lf 9482770506746634698944) (lf 127558113624156) (lf 10805698697)) (node (lf 59927477755949) (lf 1135014320561684532) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449747535) (lf 806222408020246540) (lf 7449747535) (lf 7449747535)) (node (lf 59930565189677) (lf 7305577264003856629774) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 101715094446217) (lf 3326257) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702859460773) (lf 1117018065000661092) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120885273) (lf 127555362160682) (lf 8120885273) (lf 8120885273)) (node (lf 62129856716849) (lf 1071938082557001748) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 105014032031887) (lf 3309935) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977645) (lf 9150395800859894513704) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918370892693662) (lf 1071978769118249054) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2023655) (lf 103364830920736) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1105927) (lf 9445881518900173848766) (lf 999920069864292394) (lf 1105927)) (node (lf 15503515783) (lf 878300894926897196) (lf 15503515783) (lf 15503515783)) (node (lf 6912925767) (lf 8265096213702441074752) (lf 6912925767) (lf 6912925767)) (node (lf 7047274597) (lf 7305631306099873546252) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161207443) (lf 3195149) (lf 1071965570347958342) (lf 14161207443)) (node (lf 34637904994347) (lf 1035935129564659776) (lf 34637904994347) (lf 34637904994347)) (node (lf 7583965263) (lf 1062947927746248716) (lf 7583965263) (lf 7583965263)) (node (lf 139104127590605) (lf 846754799298101262) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12550627475) (lf 3350935) (lf 12550627475) (lf 12550627475)) (node (lf 1466519) (lf 1144050654123114616) (lf 1466519) (lf 1466519)) (node (lf 6376087635) (lf 1112510066856788028) (lf 6376087635) (lf 6376087635)) (node (lf 132507124990184) (lf 1071938082557263892) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10625756967207516225560) (lf 3375485) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472885) (lf 9371954888128416448552) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 6936669400828223897608) (lf 70925010313297) (lf 70925010313297)) (node (lf 8389615675) (lf 8781541979780278698016) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2751668233) (lf 70926889525345) (lf 127550328799280) (lf 2751668233)) (node (lf 128104447402149) (lf 1135014320024813612) (lf 128104447402149) (lf 128104447402149)) (node (lf 663561) (lf 9150593983432754987092) (lf 663561) (lf 663561)) (node (lf 8121032745) (lf 846753699786522636) (lf 8121032745) (lf 8121032745))) (node (node (lf 12147957909) (lf 3162395) (lf 1071977664975962192) (lf 12147957909)) (node (lf 62125695688749) (lf 1080980468130512980) (lf 62125695688749) (lf 62125695688749)) (node (lf 7852499029) (lf 12013748250) (lf 7852499029) (lf 7852499029)) (node (lf 69826438324271) (lf 120955809267726) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12684894357) (lf 3342673) (lf 12684894357) (lf 12684894357)) (node (lf 8120639529) (lf 8265006119719660945432) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861204) (lf 15570722920) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056403) (lf 120956614574106) (lf 2056403) (lf 2056403))) (node (node (lf 15101075617) (lf 878294296514854936) (lf 15101075617) (lf 15101075617)) (node (lf 8523341871) (lf 7084387488397454164012) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 74772159741960) (lf 6913040483) (lf 6913040483)) (node (lf 68727732019293) (lf 1062939679261016100) (lf 68727732019293) (lf 68727732019293))))) (node (node (node (node (lf 1138821) (lf 141304224522429) (lf 8781650068370359042084) (lf 1138821)) (node (lf 99517145063587) (lf 1026907585788018718) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567457) (lf 9372062976718496792620) (lf 70922862567457) (lf 70922862567457)) (node (lf 134706081112293) (lf 8191246156226359771144) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1417357) (lf 141304224751841) (lf 122059079008326) (lf 1417357)) (node (lf 26941055131661) (lf 878304193998700596) (lf 26941055131661) (lf 26941055131661)) (node (lf 1925315) (lf 806222407751811080) (lf 1925315) (lf 1925315)) (node (lf 7449960547) (lf 8560181039900245147660) (lf 7449960547) (lf 7449960547))) (node (node (lf 18143619768329) (lf 3457321) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466515) (lf 1080987068958376032) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 1062947929356861476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762365821102) (lf 84672327663636) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 34636831121423) (lf 3408231) (lf 34636831121423) (lf 34636831121423)) (node (lf 855787295844221082) (lf 7084324435803647606824) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424395685918) (lf 129754385449040) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980549861) (lf 90170691190816) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 872488965) (lf 141304358985967) (lf 17180917802) (lf 872488965)) (node (lf 8412526037914533249156) (lf 1008898684836642856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151776) (lf 8855274923874838855732) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131407277777063) (lf 6051171644292049518604) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10738581644) (lf 3195139) (lf 129757271130206) (lf 10738581644)) (node (lf 59926403915789) (lf 1008913531397734458) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302181903) (lf 98415686320140) (lf 5302181903) (lf 5302181903)) (node (lf 68726792429613) (lf 693632413309550606) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 828750302635278472) (lf 3473717) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002839869819446395028) (lf 1144039662764933220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 991317) (lf 1466416) (lf 991317) (lf 991317)) (node (lf 70926084186193) (lf 9932767252) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7010483411371519295630) (lf 3359091) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11658900736126696767532) (lf 9297996775047603634216) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 53332690051153) (lf 76974940848136) (lf 53332690051153) (lf 53332690051153)) (node (lf 113643749955258445950943288) (lf 108862389141536) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2617368583) (lf 70927023841393) (lf 12616958000) (lf 2617368583)) (node (lf 26940786663433) (lf 878307491996762156) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575865442498) (lf 9150593972437638709312) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129454243881) (lf 6936714439023520940044) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 29138736029715) (lf 3326221) (lf 8707854103567829532742) (lf 29138736029715)) (node (lf 61026184060943) (lf 1116999922857476160) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 98415820488718) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167116) (lf 990869989521440782) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 8043618172539877081226) (lf 3522881) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1368215) (lf 6641584554839210524696) (lf 1368215) (lf 1368215)) (node (lf 8255135771) (lf 13288529990) (lf 8255135771) (lf 8255135771)) (node (lf 974965) (lf 720660608143589402) (lf 974965) (lf 974965))) (node (node (lf 15100813471) (lf 3539325) (lf 15100813471) (lf 15100813471)) (node (lf 12685058221) (lf 9298275998224501112872) (lf 12685058221) (lf 12685058221)) (node (lf 6510223393) (lf 87970057289736) (lf 6510223393) (lf 6510223393)) (node (lf 17114833147) (lf 1044923081460154400) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11342651529) (lf 70926621089857) (lf 1071984262045827120) (lf 11342651529)) (node (lf 128104447385737) (lf 878304193596047406) (lf 128104447385737) (lf 128104447385737)) (node (lf 876623) (lf 9150666047623862812768) (lf 876623) (lf 876623)) (node (lf 136905372803303) (lf 1062926485121531916) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7822230218758660702340) (lf 3293467) (lf 1071978764487606352) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 1135023667417153620) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206549) (lf 1071955127940530202) (lf 134705007206549) (lf 134705007206549)) (node (lf 110620845065368920025317422) (lf 130851414065166) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14832607393) (lf 3195229) (lf 14832607393) (lf 14832607393)) (node (lf 16711622837) (lf 8855392002071987912728) (lf 16711622837) (lf 16711622837)) (node (lf 1567320846287716436) (lf 16577822828) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1728691) (lf 130852219371546) (lf 1728691) (lf 1728691))) (node (node (lf 6644129827) (lf 878307490654584856) (lf 6644129827) (lf 6644129827)) (node (lf 12953575583) (lf 9297996777246626889772) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 9127198728) (lf 15504007331) (lf 15504007331)) (node (lf 70926889361469) (lf 90165322580004) (lf 70926889361469) (lf 70926889361469)))))) (node (node (node (node (node (lf 286725) (lf 141304224768237) (lf 108862657576996) (lf 286725)) (node (lf 1351717) (lf 1026904287253135384) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9298023798844391161900) (lf 12819226783) (lf 12819226783)) (node (lf 57731139264549) (lf 8560136001704948105224) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 352267) (lf 116061638501487749844697152) (lf 127555966140476) (lf 352267)) (node (lf 1044936279962468488) (lf 1008913530592428078) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12175328519692063621130) (lf 9372081019704308629600) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 136904835899561) (lf 108861046964236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893331) (lf 3211553) (lf 1153051255569743952) (lf 10268893331)) (node (lf 91882494649641645491191848) (lf 1035945575126450262) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098999269653364884) (lf 98417028759584) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192090799) (lf 8707754993589701623822) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 846764701211852940) (lf 3211615) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16711622825) (lf 9150548914451132366872) (lf 16711622825) (lf 16711622825)) (node (lf 15101305037) (lf 990900781685899334) (lf 15101305037) (lf 15101305037)) (node (lf 8121131093) (lf 8781541976481743814682) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1204359) (lf 9445872513900345131228) (lf 129749620228138) (lf 1204359)) (node (lf 99517413531813) (lf 774711504212951080) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288176160) (lf 8265006131814288850990) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1062977070778040484) (lf 999873890375827464) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9961593105864873598986) (lf 141303956250849) (lf 14764703824) (lf 9961593105864873598986)) (node (lf 33538124898317) (lf 1008913530995081268) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906611405) (lf 16577003528) (lf 15906611405) (lf 15906611405)) (node (lf 15906726115) (lf 999876089399083020) (lf 15906726115) (lf 15906726115))) (node (node (lf 2214797321) (lf 3309867) (lf 2214797321) (lf 2214797321)) (node (lf 93091568025198314593337380) (lf 1144037459983581280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120885333) (lf 1466410) (lf 8120885333) (lf 8120885333)) (node (lf 62129856946257) (lf 738671708118220820) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86441664369572064459407374) (lf 3260781) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 7084333443002902364200) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 140749501890640) (lf 140202699612375) (lf 140202699612375)) (node (lf 16443416757) (lf 87966299275296) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483200005) (lf 141304358756543) (lf 1153030364848504874) (lf 2483200005)) (node (lf 11342766243) (lf 1080971124227833896) (lf 11342766243) (lf 11342766243)) (node (lf 680003) (lf 9150593965840568942644) (lf 680003) (lf 680003)) (node (lf 9076870068535266394278) (lf 81373255860236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 3383707) (lf 140753058660456) (lf 1812111379)) (node (lf 130304812884109) (lf 1144021520219095098) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714439) (lf 16577036300) (lf 16040714439) (lf 16040714439)) (node (lf 139104127639725) (lf 720654011073822734) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10404224882845061103626) (lf 3473719) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1515699) (lf 1117024658312331376) (lf 1515699) (lf 1515699)) (node (lf 8120967193) (lf 127555362160688) (lf 8120967193) (lf 8120967193)) (node (lf 62129454063665) (lf 140747421515796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1318945) (lf 3252619) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 9150539916047970631720) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338081) (lf 6936615357632695353352) (lf 6510338081) (lf 6510338081)) (node (lf 1153058410315284712) (lf 129753110380576) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 13355786375) (lf 70927023808577) (lf 14898937904) (lf 13355786375)) (node (lf 57727649128457) (lf 1026927928967725100) (lf 57727649128457) (lf 57727649128457)) (node (lf 663623) (lf 9372026958916594040896) (lf 663623) (lf 663623)) (node (lf 62129454227497) (lf 76969035513868) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10182981059645284720658) (lf 3293455) (lf 8707908146763358076998) (lf 10182981059645284720658)) (node (lf 104465350049934) (lf 963886881576763476) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430134419) (lf 135799216144398) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 103363622961166) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403094669) (lf 3260747) (lf 10403094669) (lf 10403094669)) (node (lf 3825639465) (lf 7822194189957278826520) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 2023504) (lf 14967070931) (lf 14967070931)) (node (lf 2007267) (lf 999883785980166170) (lf 2007267) (lf 2007267))) (node (node (lf 12953329817) (lf 3473791) (lf 12953329817) (lf 12953329817)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 90169080578056) (lf 141302345490593) (lf 141302345490593)) (node (lf 17114816731) (lf 8781641058972081029152) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 286727) (lf 139105067180221) (lf 127554355527716) (lf 286727)) (node (lf 55528894308389) (lf 1080971123154092056) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304280612) (lf 122054918258696) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155085) (lf 141304359002305) (lf 8117459208518689669180) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1080959577409585198) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925325) (lf 9150666050922397696102) (lf 1925325) (lf 1925325)) (node (lf 1080992019110461608) (lf 127552744914956) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10671546515) (lf 3326241) (lf 9445777921807710224476) (lf 10671546515)) (node (lf 1466419) (lf 1144031966183538774) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 12013830180) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203907735727) (lf 999877188910710798) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 990895282450497676) (lf 3514795) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 33539064422427) (lf 9297915704756752678942) (lf 33539064422427) (lf 33539064422427)) (node (lf 9298167940976811344076) (lf 1071965574978715718) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389566517) (lf 1044919782925271066) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335435) (lf 9335178535360133824700) (lf 13288128554) (lf 1335435)) (node (lf 125905424130181) (lf 878300894658461736) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744801) (lf 8855446057362144362542) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 1152996279988125704) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574514024582) (lf 9482770506747171700960) (lf 15972810832) (lf 7600842271574514024582)) (node (lf 26941055082509) (lf 1080962875944468532) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 135798813491208) (lf 1695823) (lf 1695823)) (node (lf 1126030764565946594) (lf 1152998479011381260) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 88520954929289) (lf 3211569) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973625493) (lf 1080989262411497539) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510272537) (lf 16576544810) (lf 6510272537) (lf 6510272537)) (node (lf 62129856913457) (lf 1153002877057581076) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 122606352326799) (lf 3211631) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504365) (lf 6862999535715749363752) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265145767599913156766) (lf 1071977669606621276) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 974951) (lf 87966299324448) (lf 974951) (lf 974951)))) (node (node (node (lf 10000375941) (lf 9445881521099734106334) (lf 129749620490282) (lf 10000375941)) (node (lf 15503515811) (lf 783720902490964012) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 9298023806540972556346) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 6051252709085342334988) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3260681) (lf 990900775847329862) (lf 10403094675)) (node (lf 1062952877763625100) (lf 1008913531800387648) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714383) (lf 76973800554508) (lf 16040714383) (lf 16040714383)) (node (lf 139104396091597) (lf 90169483231246) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 85232590957989897410068490) (lf 3178813) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2023609) (lf 1144046259834699888) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 16577429564) (lf 6376104027) (lf 6376104027)) (node (lf 141303419363565) (lf 9445624759837960749076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1297071879269629976) (lf 3449251) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 139100906021037) (lf 8855446054063609479208) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321745) (lf 81372987424776) (lf 6510321745) (lf 6510321745)) (node (lf 1153058410315186360) (lf 8117459193125526880288) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 13355901063) (lf 70926889590897) (lf 17180917808) (lf 13355901063)) (node (lf 89464347826477860678582280) (lf 1080971124496269356) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 581641) (lf 8265105231896812109908) (lf 581641) (lf 581641)) (node (lf 8121098345) (lf 76971182997516) (lf 8121098345) (lf 8121098345))) (node (node (lf 99516071190675) (lf 3227925) (lf 999920069864292432) (lf 99516071190675)) (node (lf 1071961176664227982) (lf 1026937276360065108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 12013699092) (lf 6241820755) (lf 6241820755)) (node (lf 69826572574823) (lf 9445579720543152078862) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14832328845) (lf 3211601) (lf 14832328845) (lf 14832328845)) (node (lf 4362543129) (lf 7822203197156533583896) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 14898937907) (lf 16846119067) (lf 16846119067)) (node (lf 2023635) (lf 9445579727140221845530) (lf 2023635) (lf 2023635))) (node (node (lf 12953329817) (lf 3277185) (lf 12953329817) (lf 12953329817)) (node (lf 4228341807) (lf 8264952087519248678956) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564941984) (lf 9445471630853560107016) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9372081034554964132026) (lf 90163175047204) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 548899) (lf 141304224719037) (lf 999889283538616356) (lf 548899)) (node (lf 88255274378863047984037892) (lf 783713205909569566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 9150666019036560490540) (lf 35738222010417) (lf 35738222010417)) (node (lf 130307766132963) (lf 140746616209416) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1206988890263601156) (lf 141304358904033) (lf 9445624781828193304636) (lf 1206988890263601156)) (node (lf 1417261) (lf 1135014320159031342) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 9372081032898448162936) (lf 1925327) (lf 1925327)) (node (lf 1925227) (lf 891789697402585100) (lf 1925227) (lf 1925227))) (node (node (lf 14429642887) (lf 3309861) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 1080987063388209163) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 98417297195044) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773255855) (lf 1152999578523009038) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 18144022454287) (lf 3457381) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550665754) (lf 6420241649148895789096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 135804584968272) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16712114405) (lf 8560289133987883630618) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597603) (lf 115457138711704186634747998) (lf 15570108458) (lf 1597603)) (node (lf 6641602578041397330052) (lf 878307491728326696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695649) (lf 9372026949020989390894) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777123) (lf 9445732839631948070920) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10805682313) (lf 9482770504547611443392) (lf 129757136912476) (lf 10805682313)) (node (lf 59926672416781) (lf 1144021519816441908) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465167) (lf 806234502648332300) (lf 5436465167) (lf 5436465167)) (node (lf 68727060930661) (lf 666610815545278478) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 101715631349897) (lf 3375413) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702322458773) (lf 1135032459752079460) (lf 134702322458773) (lf 134702322458773)) (node (lf 794709) (lf 129754385449002) (lf 794709) (lf 794709)) (node (lf 70926084186217) (lf 103364025614356) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 122606218076303) (lf 3342703) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311925) (lf 9297969753449839362088) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371950412022486253726) (lf 1062977067421630568) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2023639) (lf 7305757417884556427296) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1006706695) (lf 9408965512754617893054) (lf 1153042459476590634) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 837764098019508268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6912794631) (lf 9150539929242110165056) (lf 6912794631) (lf 6912794631)) (node (lf 57731273498665) (lf 720652911562194956) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161240211) (lf 3244301) (lf 1153030364848586822) (lf 14161240211)) (node (lf 26941189349391) (lf 1080969473014235200) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 1071955127001006092) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 9529802766) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14698111123) (lf 3375425) (lf 14698111123) (lf 14698111123)) (node (lf 1564839) (lf 1144050657881211000) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 1071960077420576828) (lf 8255168603) (lf 8255168603)) (node (lf 140753663541484) (lf 1153002877057892372) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1297089473536073752) (lf 3391869) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 12953559213) (lf 8855464068462118993960) (lf 12953559213) (lf 12953559213)) (node (lf 53332555735073) (lf 84671522357256) (lf 53332555735073) (lf 53332555735073)) (node (lf 8523833435) (lf 9445624766435030515744) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 9740061028098481635332) (lf 70926889525313) (lf 130849266335792) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 1144021519279570988) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047094281) (lf 9298167936022699835476) (lf 7047094281) (lf 7047094281)) (node (lf 132506789404901) (lf 9395634188) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14295441557) (lf 3195163) (lf 1153042459476590672) (lf 14295441557)) (node (lf 35737416622121) (lf 1080980466318344259) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820693) (lf 891811142845382682) (lf 6241820693) (lf 6241820693)) (node (lf 69826438291503) (lf 122055320911886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14832378005) (lf 3342675) (lf 14832378005) (lf 14832378005)) (node (lf 12953526453) (lf 8855301930079440338968) (lf 12953526453) (lf 12953526453)) (node (lf 1567305453124927572) (lf 15570231400) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 2056371) (lf 122056126218266) (lf 2056371) (lf 2056371))) (node (node (lf 1335331) (lf 878296495538143256) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 8264979109117012951084) (lf 8523341855) (lf 8523341855)) (node (lf 6778806307) (lf 1044909887320309768) (lf 6778806307) (lf 6778806307)) (node (lf 70926889558125) (lf 846766893926055972) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1204357) (lf 139104664527069) (lf 103358119936042) (lf 1204357)) (node (lf 125905424130211) (lf 1080950779504255006) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862469153) (lf 9372080991117006307372) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307766132901) (lf 8707754990291166740488) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1171471) (lf 141304224751809) (lf 127556637229126) (lf 1171471)) (node (lf 59926672416811) (lf 878307492533633076) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925339) (lf 98415417835528) (lf 1925339) (lf 1925339)) (node (lf 7449960491) (lf 8707754992490189996044) (lf 7449960491) (lf 7449960491))) (node (node (lf 2214797335) (lf 3522857) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 1117015862219309152) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 1153019921904435236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372026984762097385646) (lf 693635711844433940) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 52229017165839) (lf 3457383) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126004373065261234) (lf 8264916056523206393896) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025195735) (lf 129750358917200) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980549845) (lf 738678305187987488) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1409359877) (lf 141304358985951) (lf 108857020432426) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1008913530189774888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119008) (lf 9297996781644673400884) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108608413863) (lf 78074720927756) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10738581640) (lf 3227907) (lf 130856782774366) (lf 10738581640)) (node (lf 59927477723149) (lf 1026922978950807610) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449862223) (lf 846775145632071692) (lf 7449862223) (lf 7449862223)) (node (lf 13429734148749317144620) (lf 8191048001141289992206) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 828750302635262088) (lf 3522869) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9002857884217955877012) (lf 1080990367493259366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 696345) (lf 2023472) (lf 696345) (lf 696345)) (node (lf 70926084186161) (lf 120956211920916) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 8191075032088930599054) (lf 3391859) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900736126696718380) (lf 8265006128515753967656) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 70925010329693) (lf 7305541231908302716936) (lf 70925010329693) (lf 70925010329693)) (node (lf 141303956283625) (lf 10738073632) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4764852231) (lf 70927023841377) (lf 1062952873400696880) (lf 4764852231)) (node (lf 31339370061861) (lf 954870334929666092) (lf 31339370061861) (lf 31339370061861)) (node (lf 963883583311200390) (lf 9298167925027583557696) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032807) (lf 90169349013516) (lf 8121032807) (lf 8121032807))) (node (node (lf 46732801122323) (lf 3162383) (lf 8781641079862801956934) (lf 46732801122323)) (node (lf 61026049810447) (lf 1135012668542779456) (lf 61026049810447) (lf 61026049810447)) (node (lf 102157552558725185994768402) (lf 12013649934) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298240007368016167084) (lf 999877188910399502) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805797013) (lf 3547567) (lf 10805797013) (lf 10805797013)) (node (lf 2023591) (lf 7822176175558769311768) (lf 2023591) (lf 2023591)) (node (lf 14967087323) (lf 16577511494) (lf 14967087323) (lf 14967087323)) (node (lf 958563) (lf 90170288537626) (lf 958563) (lf 958563))) (node (node (lf 10805829785) (lf 3359103) (lf 10805829785) (lf 10805829785)) (node (lf 139100905971885) (lf 9372080988917983051816) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838113) (lf 7305631303900850290696) (lf 8657838113) (lf 8657838113)) (node (lf 16980599019) (lf 1062937480238071840) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 756688309476966532) (lf 70926620958785) (lf 108864268189756) (lf 756688309476966532)) (node (lf 128105521160329) (lf 864786795295408174) (lf 128105521160329) (lf 128105521160329)) (node (lf 647179) (lf 9298240000213807661152) (lf 647179) (lf 647179)) (node (lf 132506789404841) (lf 1071933684510490636) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1237015) (lf 3326235) (lf 1153043558988234832) (lf 1237015)) (node (lf 62125695672361) (lf 1144030866671910996) (lf 62125695672361) (lf 62125695672361)) (node (lf 134155184283858) (lf 10737836064) (lf 134155184283858) (lf 134155184283858)) (node (lf 110621361578709332567638062) (lf 140747018862606) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12684796045) (lf 3277149) (lf 12684796045) (lf 12684796045)) (node (lf 12953526441) (lf 9150539907251877609496) (lf 12953526441) (lf 12953526441)) (node (lf 1567320846489067604) (lf 15973376110) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 9224480056518695862450) (lf 891797393983979546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11208532131) (lf 954870333587488792) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 7822284272944942678060) (lf 17114341567) (lf 17114341567)) (node (lf 15772442787) (lf 74772159791112) (lf 15772442787) (lf 15772442787)) (node (lf 68726792364093) (lf 1062939679261065252) (lf 68726792364093) (lf 68726792364093)))))) (node (node (node (node (node (lf 548869) (lf 141304224768221) (lf 11006509092) (lf 548869)) (node (lf 55528894275619) (lf 1026927927625547800) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325167) (lf 9371810775139363586092) (lf 17114325167) (lf 17114325167)) (node (lf 59930162520101) (lf 108860778528776) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1155211) (lf 141304359002361) (lf 129754989428796) (lf 1155211)) (node (lf 1044936279962452104) (lf 1026916381881040942) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1695949) (lf 8855473108646722584676) (lf 1695949) (lf 1695949)) (node (lf 136905372803241) (lf 9395896332) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671562903) (lf 3244321) (lf 1153052355081388112) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 1080981571400237142) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134155184283796) (lf 135800424103968) (lf 134155184283796) (lf 134155184283796)) (node (lf 140203907735783) (lf 8781541969884674048014) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 990879889287708812) (lf 3277151) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16711622809) (lf 8855446045267516456984) (lf 16711622809) (lf 16711622809)) (node (lf 16980386013) (lf 999907980940656710) (lf 16980386013) (lf 16980386013)) (node (lf 8121131061) (lf 9445624763136495632410) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1335431) (lf 9445872513900345131196) (lf 12616957994) (lf 1335431)) (node (lf 95119098552453) (lf 878296496611885096) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268019740704) (lf 8855301942174068244526) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1099005867797004452) (lf 1044909887320621064) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 81605370723245044522893318) (lf 141303956250817) (lf 14898937936) (lf 81605370723245044522893318)) (node (lf 59927477723179) (lf 1026919680415924276) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832738445) (lf 891811141637423112) (lf 14832738445) (lf 14832738445)) (node (lf 16846266603) (lf 1044912086343876620) (lf 16846266603) (lf 16846266603))) (node (node (lf 3825475609) (lf 3326251) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337364) (lf 1144037463741677664) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167513) (lf 974890) (lf 5839167513) (lf 5839167513)) (node (lf 62129856946225) (lf 81367082024980) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88521357615247) (lf 3309933) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 8264925063722461151272) (lf 35738222026805) (lf 35738222026805)) (node (lf 122610245099679) (lf 140746079264848) (lf 122610245099679) (lf 122610245099679)) (node (lf 9298276040562678857908) (lf 1062937480237760544) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 9463472261) (lf 140204578824415) (lf 120952453726250) (lf 9463472261)) (node (lf 11745435815) (lf 1116999921246863400) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 9298167918430513791028) (lf 811075) (lf 811075)) (node (lf 9076843046387410583718) (lf 84671790792716) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812127763) (lf 3178761) (lf 130857722298476) (lf 1812127763)) (node (lf 103365704188044) (lf 954870336271843392) (lf 103365704188044) (lf 103365704188044)) (node (lf 13893165199) (lf 891811141905858572) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091621) (lf 8781370833098833657870) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10404368998033136959498) (lf 3359035) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564857) (lf 1117024662070427760) (lf 1564857) (lf 1564857)) (node (lf 991257) (lf 129754385449008) (lf 991257) (lf 991257)) (node (lf 70926083956785) (lf 891794095449096212) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 35736342749209) (lf 3375481) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685107381) (lf 8265105207707556298792) (lf 12685107381) (lf 12685107381)) (node (lf 70925010329681) (lf 78074452492296) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445854497302812360888) (lf 130852622024736) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10134610055) (lf 70927023743073) (lf 15570108464) (lf 10134610055)) (node (lf 89464347826477860678582308) (lf 1035935128222482476) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7047094343) (lf 9298276011418640646208) (lf 7047094343) (lf 7047094343)) (node (lf 8121032805) (lf 846753699786473484) (lf 8121032805) (lf 8121032805))) (node (node (lf 83418980840614172431630340) (lf 3326223) (lf 8781713137456840015942) (lf 83418980840614172431630340)) (node (lf 130854635823270) (lf 1008922874092453972) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698569875) (lf 1044933529370951694) (lf 14698569875) (lf 14698569875)) (node (lf 1957999) (lf 7305757407988951777294) (lf 1957999) (lf 1957999))) (node (node (lf 12684845205) (lf 3293515) (lf 12684845205) (lf 12684845205)) (node (lf 3825639449) (lf 8264916047727113371672) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 14764703795) (lf 16846151899) (lf 16846151899)) (node (lf 2007251) (lf 1153006175592464410) (lf 2007251) (lf 2007251))) (node (node (lf 15100813465) (lf 3506559) (lf 15100813465) (lf 15100813465)) (node (lf 4362592315) (lf 8855220876281263800364) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474209) (lf 7305649318299359805448) (lf 141302345474209) (lf 141302345474209)) (node (lf 17114816699) (lf 9445723845626832846880) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 548871) (lf 139105067049149) (lf 129753378816036) (lf 548871)) (node (lf 55528894341157) (lf 1116999920173121560) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356260913) (lf 9150593961442522431532) (lf 35738356260913) (lf 35738356260913)) (node (lf 13134568226422340206628) (lf 127552476479496) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 147335430619140) (lf 141304358969585) (lf 8191246184813662093372) (lf 147335430619140)) (node (lf 90068884532267570048622602) (lf 1080959575597277230) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679499) (lf 9298276037806919712880) (lf 1679499) (lf 1679499)) (node (lf 1117020816129425576) (lf 129751768203276) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14429642899) (lf 3195173) (lf 8781713156148537688168) (lf 14429642899)) (node (lf 434227) (lf 1026943869671735392) (lf 434227) (lf 434227)) (node (lf 122609976631495) (lf 11006828580) (lf 122609976631495) (lf 122609976631495)) (node (lf 131407411994799) (lf 1044913185855504398) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 990895282853150860) (lf 3375461) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 34638576050203) (lf 6420241643651337650206) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1112519963132674118) (lf 1826911) (lf 1826911)) (node (lf 7852564533) (lf 1062934181703188506) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597579) (lf 9445872510601273245884) (lf 655402) (lf 1597579)) (node (lf 99517413499013) (lf 878304193193394216) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171361) (lf 9150593962542034059310) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616135) (lf 8191345235418162102280) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9597722761) (lf 9482770506747171700928) (lf 17180917840) (lf 9597722761)) (node (lf 59926672416805) (lf 1080971125033140276) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 1071955126732570632) (lf 5436465223) (lf 5436465223)) (node (lf 1941613) (lf 8781650055176219508748) (lf 1941613) (lf 1941613))) (node (node (lf 88520954912905) (lf 3260721) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702591025317) (lf 1080989267981631588) (lf 134702591025317) (lf 134702591025317)) (node (lf 991319) (lf 120958292295722) (lf 991319) (lf 991319)) (node (lf 70926084202577) (lf 9932505108) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 122608365609119) (lf 3260783) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860085) (lf 7084360464600666636328) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161194654) (lf 1153042462899437660) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2040055) (lf 990879885126139936) (lf 2040055) (lf 2040055)))) (node (node (node (lf 11074117765) (lf 9445881521099734106302) (lf 130849266335786) (lf 11074117765)) (node (lf 11745419399) (lf 878297596391964716) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 720652909012058124) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161191059) (lf 3293449) (lf 999907975236288582) (lf 14161191059)) (node (lf 1433647) (lf 1026926277485690944) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 990890333708189708) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091565) (lf 738668409583337486) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12550660251) (lf 3277117) (lf 12550660251) (lf 12550660251)) (node (lf 1564851) (lf 1135043454868357240) (lf 1564851) (lf 1564851)) (node (lf 8255152219) (lf 891816092325429308) (lf 8255152219) (lf 8255152219)) (node (lf 141303419363561) (lf 999880487445594132) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1297089471455674392) (lf 3187075) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 106115557138605) (lf 9150593959243499175976) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838173) (lf 666607517010395144) (lf 8657838173) (lf 8657838173)) (node (lf 2056315) (lf 8191246169420499304480) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13356032135) (lf 70926889590881) (lf 108857020432432) (lf 13356032135)) (node (lf 89464347826477860678565896) (lf 1116999921515298860) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7047012361) (lf 9150548947436481200212) (lf 7047012361) (lf 7047012361)) (node (lf 66528037642281) (lf 1062926485121482764) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12147925139) (lf 3277077) (lf 1044956066809086032) (lf 12147925139)) (node (lf 26941189365801) (lf 1035944475614822484) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933397) (lf 990890334245060628) (lf 5704933397) (lf 5704933397)) (node (lf 62129856897071) (lf 108861181181966) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14832607387) (lf 3260753) (lf 14832607387) (lf 14832607387)) (node (lf 8120705081) (lf 8855220865286147522584) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675162) (lf 14899634270) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023603) (lf 108861986488346) (lf 2023603) (lf 2023603))) (node (node (lf 15100813465) (lf 3309953) (lf 15100813465) (lf 15100813465)) (node (lf 4228341791) (lf 8855247897879028072492) (lf 4228341791) (lf 4228341791)) (node (lf 140752589668512) (lf 846751500763217928) (lf 140752589668512) (lf 140752589668512)) (node (lf 2072701) (lf 11006197796) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224653533) (lf 1062939679261327396) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 878307491057238046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221944865) (lf 9372026947921477763116) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108474425509) (lf 891787498379329544) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155205) (lf 141304358904001) (lf 13288210502) (lf 1155205)) (node (lf 26941055131685) (lf 1144021519413788718) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695883) (lf 12013461552) (lf 1695883) (lf 1695883)) (node (lf 7449976939) (lf 8117459182130410602508) (lf 7449976939) (lf 7449976939))) (node (node (lf 7895918115861830975622) (lf 3375401) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 1080987065200279648) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 990890335318802468) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372026984762366017742) (lf 8191345238716696985614) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 34636831121435) (lf 3539301) (lf 34636831121435) (lf 34636831121435)) (node (lf 138001528627387) (lf 6641602578033813061672) (lf 138001528627387) (lf 138001528627387)) (node (lf 105784551419033653416149022) (lf 127555362160720) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16712114389) (lf 9445777885523826507802) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 7158066364012550996100) (lf 115457138711704186634747966) (lf 15838576682) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 954870334661230632) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869299194305118368) (lf 7084387492795500675124) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108608643271) (lf 8707908112678497615880) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 87970460827784) (lf 9482761497348356702400) (lf 130856648556636) (lf 87970460827784)) (node (lf 33538124849165) (lf 864793392365174842) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989319) (lf 98415686270988) (lf 6375989319) (lf 6375989319)) (node (lf 62129722662957) (lf 84671925010446) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 720660063086346376) (lf 3391797) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9002857885867424759972) (lf 1135032463510175844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967253) (lf 130853897093162) (lf 8120967253) (lf 8120967253)) (node (lf 62129722695761) (lf 7305757411287486660628) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 122606218043535) (lf 3457393) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 7084387486198430908456) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 1153049059969204328) (lf 1843297) (lf 1843297)) (node (lf 2039929) (lf 8191201133424225517600) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764803079) (lf 2105473) (lf 1071978764487606314) (lf 4764803079)) (node (lf 1384489) (lf 878304193461829676) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 8265105220901695832128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 8707583855704349605900) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 3260685) (lf 8191345269503022563398) (lf 7748434236364146507923)) (node (lf 61026184060971) (lf 1080971125838446656) (lf 61026184060971) (lf 61026184060971)) (node (lf 1513271053890756686) (lf 1153019920293822476) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 130307497500845) (lf 891790796242894862) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14698373275) (lf 3408193) (lf 14698373275) (lf 14698373275)) (node (lf 1564823) (lf 1144052853146370172) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 13288128563) (lf 6376087579) (lf 6376087579)) (node (lf 140753663541480) (lf 87971265249306) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1319071) (lf 3416479) (lf 1319071) (lf 1319071)) (node (lf 139101174472877) (lf 9150611973642008690728) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313249) (lf 693629114774667272) (lf 70925010313249) (lf 70925010313249)) (node (lf 8523833403) (lf 990879885126402080) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11342520455) (lf 70926889394241) (lf 999920069864292400) (lf 11342520455)) (node (lf 101716168319113) (lf 878300895061114926) (lf 101716168319113) (lf 101716168319113)) (node (lf 860169) (lf 9150593984532266614870) (lf 860169) (lf 860169)) (node (lf 136904835916005) (lf 891789696731316236) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117110136316053) (lf 3244315) (lf 1044957166320730192) (lf 117110136316053)) (node (lf 62125695688745) (lf 1080980471888609364) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852433429) (lf 98416626106394) (lf 7852433429) (lf 7852433429)) (node (lf 110621361578709332567834702) (lf 127552879132686) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12684894349) (lf 3227993) (lf 12684894349) (lf 12684894349)) (node (lf 12416622761) (lf 7896161310237346398232) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861204) (lf 16577790056) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1859795) (lf 127553684439066) (lf 1859795) (lf 1859795))) (node (node (lf 2885984291) (lf 878297595049787416) (lf 2885984291) (lf 2885984291)) (node (lf 12953575611) (lf 8855274919476792344620) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 1062924286098227208) (lf 15504023779) (lf 15504023779)) (node (lf 70926889492573) (lf 11006246948) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 1335429) (lf 139104664527037) (lf 393258) (lf 1335429)) (node (lf 99517413499043) (lf 1116999920575774750) (lf 99517413499043) (lf 99517413499043)) (node (lf 96716463925156082222497824) (lf 8855247898978539700270) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 134705812644005) (lf 8781541966586139164680) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9961448981879698046982) (lf 141304224686305) (lf 129755660517446) (lf 9961448981879698046982)) (node (lf 33538124898341) (lf 954870335466537012) (lf 33538124898341) (lf 33538124898341)) (node (lf 1794187) (lf 98415417884680) (lf 1794187) (lf 1794187)) (node (lf 7181459499) (lf 8781541968785162420236) (lf 7181459499) (lf 7181459499))) (node (node (lf 18143619751945) (lf 3162411) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638464533) (lf 1117015865977405536) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 12012879914) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372022478413690945710) (lf 87970862596116) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52228882915351) (lf 3178861) (lf 52228882915351) (lf 52228882915351)) (node (lf 9224227824150620029082) (lf 8855211866882985787432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 135805524607056) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980549813) (lf 8707601881097975398432) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483101701) (lf 141304358985919) (lf 990900775847247914) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 1026913083346157608) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620096901280) (lf 8265006135112823734324) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 131407143526599) (lf 7305550241306580729868) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10738565256) (lf 3318163) (lf 140752387571806) (lf 10738565256)) (node (lf 103915460010125) (lf 1116999922454822970) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989263) (lf 9395658764) (lf 6375989263) (lf 6375989263)) (node (lf 13429788193594314407980) (lf 6936696425724523053070) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1269787) (lf 3359031) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 1117019164512288870) (lf 516153) (lf 516153)) (node (lf 8120868889) (lf 108863664209968) (lf 8120868889) (lf 8120868889)) (node (lf 62129722499121) (lf 127553281785876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8191210140627843104918) (lf 3424627) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187765) (lf 9298023796645367906344) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051105) (lf 630578719991365640) (lf 53332690051105) (lf 53332690051105)) (node (lf 141303956283577) (lf 120957017227296) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 9597689991) (lf 70927023841345) (lf 13288128560) (lf 9597689991)) (node (lf 26940786647049) (lf 1008900883859898412) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035941177349128326) (lf 9371954901322555981888) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274537) (lf 7305649320498383061004) (lf 7047274537) (lf 7047274537))) (node (node (lf 46732801155093) (lf 3211535) (lf 9445723866517553774662) (lf 46732801155093)) (node (lf 91277957943849737030778894) (lf 1135014321366990912) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150867) (lf 891811142040076302) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 9529851918) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805797005) (lf 3162439) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361316282518) (lf 8412471985918548705304) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 655411) (lf 14832853203) (lf 14832853203)) (node (lf 111830139851395718072385586) (lf 738675006653104154) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12953329823) (lf 3383707) (lf 12953329823) (lf 12953329823)) (node (lf 16980091061) (lf 6641611587432091074604) (lf 16980091061) (lf 16980091061)) (node (lf 70925010214945) (lf 738665108498317320) (lf 70925010214945) (lf 70925010214945)) (node (lf 16980599003) (lf 1071944679627030560) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 106507) (lf 70926084087873) (lf 12617121852) (lf 106507)) (node (lf 828755251310133384) (lf 878307492130979886) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 745539) (lf 9372026976508780085344) (lf 745539) (lf 745539)) (node (lf 136904835915945) (lf 103363488743436) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2080579607) (lf 3440927) (lf 1062977062656868432) (lf 2080579607)) (node (lf 62126769446957) (lf 1008923977362178134) (lf 62126769446957) (lf 62126769446957)) (node (lf 120960574963860) (lf 12013797408) (lf 120960574963860) (lf 120960574963860)) (node (lf 110621361578709332299202606) (lf 891790796914212878) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14832279693) (lf 3293533) (lf 14832279693) (lf 14832279693)) (node (lf 12953526425) (lf 9298113859841822457880) (lf 12953526425) (lf 12953526425)) (node (lf 14832853205) (lf 16577839214) (lf 14832853205) (lf 14832853205)) (node (lf 2007157) (lf 8117459189826991996954) (lf 2007157) (lf 2007157))) (node (node (lf 15235063971) (lf 963877532842246168) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 8265006130714777223212) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 103363220307976) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 114852675792889672658419772) (lf 103365099356196) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))))))
set_option maxRecDepth 524288 in
private def p39456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45aa8ffc99f134e273c4c488f311b247fa91ed231012148ee3fe82bd24731afc8998092a46f10b421a835ea46b1224247923386360c6401b5231a2661afa917c5cd0bb63f8a8b4c03b04ca45a2916c63908bd48ae4c48930a45306b42d6520ba41648a42e085cd221548a690590f50b7243f2905c5c30bb2173c8764245889244a41af845f08c2091424b84c3006e139428c51a584fa04cc03e518b80fe01040474631848618c25abc041012a44cc35e45b39312269a2d7c5b3092616ba381c70b0e06128a5a9c10f0a312d3e3d88403234921463d8885096930e141424ae1862a03cc1bc833887370c5c1cd4add96a62d2456e885915c12d26432887116ad2b665a48ad9169e21d45a241c1a41607048c58b1ca44f095c03e496992d21212912c8db12a625ca1cdc4010735488e0f4920e8f931ebc3e448cb938a232a3e6c7af0f99473617282510e2d27768e689dca443237c90fc9d11341453e3d7914ea3e7022c04491f2a43b0e1c8a7521b8d0e482290cc3fd112e10f290bc0870036008c044807d016d0e561888394a42b021c05d5213811602241a583470375277e4ef89dca4230714907c087241b022405d520b83822b62904c7af070a1f1a903c5570342051a902c3570879480e0f4843aa40303140a351ff811e000c0a351fd80fa02e28fdc14723f344e446851f7822647d626f851aa3e71014172835b037547c64c189cf12d5256e4ad895d13b547be4e68938a3db037c193494793be251a53cc3e707d229e28f5c24705ca0d1c14051e9880a0b928d9c6832365479e33e91e487930f248c351e58492191a8f1c957083d478630a877ca3bf037c79f51a18f5e0e148d051dd8f62167c42883570a3d476e3d786850f8d47663a3873d0e62440a8ebc7af2341475612382e4a3a71ebc1c287930d0e1f1a8e8c6871375472e1d48289203947263b98828a33b101c38c4b17a33a2c5c5a2887d15a946768ce91c910f22b2a8e4c87b10fa2c5a8ddc79b237547161fe8438a2eb47148ba5179868645e447f51c5a38a472249ec4032395230e461893c864f0c3c19351cf8f621f6c42651cd93be271a5a4cb4910e221b456a4b49969221ec56e491b9372246a8e5c08b062e1f9c1d151c995c221f459249cb92b227344e551c38112470a8e3c79b10510cf618a833ca38b218c4328acaa3871c3417451ab81160c5c8d551c18fb6209a8dfc2c70daa08ea8dec6cb047546ee3638826a373469c4e441c183822c844388aca838321bc43e8adc837b06f41ab81c0a36f073c46991b593a224128d9c79b0d8e188c8d8c771104946be3cf8828a35b230c4ad51ab87ee0e6a4cec9b9133946a63d7879523520d243e349bb8f5e1e641bd87c6918b23144dd875ea35317dc32351a793ae24da8d2c7e710a124fe462893f0685468e4ac8919939a24624ccc9df133146863c987c6936f26e44db519f8eea0d7a8cecad910fe2c728cdc11706bd449e18b9126a3330c5c3d887e70ef90cde18a833686770c5419d5197810e00b400d823b04720f741655195866208ea8c9d0690fee418a7f6c0871fda40968c89025057639928c8c2a1054639ea5a9cb4f16a6217c56c518f857a40728c6c7d307270c441c951278fce449a7f6c0871cb33ff472c82a91fd9462e43b8b4ea3130aa434c86be85d71f6c42742e985d20d541754b6b96d614dc5b2425583fa0952477c9b111dd20be26f8502905720bc3b1882aa30f0c5c3f083a0a30b1ed408584df0a31451618b839a97871ebc8c2462b87d2109c1a1914512a918963d78bc2887f1ecc12685fb0c8904f631287650c5504de09e834b026d10ee21f8347087546161c287970f95460e62f8c7f10f6320a647cc61191e217c64851818f42188a1c1c383050945fe1aa8438a2fb0e043e6517b925245e64e6894288bf112422f51778f5e0e143e6517596a62c744358ad8850f0a1c1ab88528a0f1ed438184a309c616943f2851906ae214227fc4ff0ece141a8b9c7630ee613f28b8c383021604ea143c7b10a321dcc426428385060d24143516f870a1f2a5e4d16f16fa2e142908b88978f03dc2814bc5870e1f325e1c3870f952f065e08bc9179e14845e24bc197822f1c2928bc2978314ac29b8bc0a2df2ddc5c1852516f12dde295853716ed45b63ca87c4a2d7010c15691698122459e183916591a62744496428d810a0a328b1c9cf123d4586049857922bf235c8aec9b112f922fe45f8924a2b71a8c2514915931224528acc5650ef924864e88920a2af0b6c0515155814644d689a8920a2a715a42515131808644c4048c07f0121454634e82d70519453e3c987c881470204051514d86fe10f28a5c9d71379257e4e7895ea2931c9c35e51478d321af28a2c9df127d450e08f81cea283247c4e788d0a27f0174051512b88121f6c895513d810a028c23d828ca277234446ec9cf11b904b6096835ea273273c479513791ea44d64e888dea267269c4c488d8a263085446a8911938a2442897c6090d7944b61f3831105120ea41c9512b8f62168c4458850a2531ecc124835ea24f100c1d1512588061f9c1cf5123899a02b2116c21d045a00da890c7b10e26447e128864aa23b0924322511b8c9e17cc306511983c6063a88bc09b059944561b1830f041e0ecc192511382161462888c363074e1082318c5f30c61089e10c8227006d) (ReplayFast.packedGroup 6 0x3c240eb88149d3f3a8440a8e9e9f9f12b40d68ddd0ff23f3c93f90a2a4af0b2c11c4fcf89664282664cf6b1992423c86784bf1f9e3bfa847cf6b096212d47818fcf81123f3a664cf6b19923a547e58e01082e2364469898913a224c4482830906160b3c12b8fcb095a02ec05f808900be02b40c881b5039a061408c804900f93326664908f017d45e60c881d0a11f3f4420b8f6b1d3a380446c898912620c2416788d313a2241425a8f05011212b402f92569f473c242f08e53a4fe21042c691f70b5533266ee87f90966423c7b587ef095a02ec05f805f1ca63e8c2ae8cc91d423a7c2f0927f108216340da81b70b564a540c24fa3882e022425692ab1c01394e9418e531c0223444e78fa2a11f123c7b591791f9f02ec05f805f095a11f47e78e951f96433c049841711b2234c4c489d11262241418482cf015a06448474fcf80be12b423e84b11f9e4abc74c52b3a1c6434c25e90cea1c712cc25890e2a2f302ec05f805f091e3dac256847d22f243447e88e9d255f105c04992ab91b2234c4c489d11262241418482cf24af3b0c0565179817602fc7b58ddd095a1fe49559257255e435493f8191036a45e47be52af9bba1fe42c2805f255e06440da8f6f22f311f423c9178a5631d3c38d52af8916123c7b584ad250649fc2d880ad082e10ec956c70d05963002955c47d09663a547e58093082e23644c4893106120b5c81e5257817602fc02f848f095a3f4c8698e9f082e380446c88d111a626244e789d1126223cc4828309059e02b40c881b503a2495c7c248158bca2052954c84b0b614a9e870923b21ad437e23e847b1d4243a491d90de9bbb377484b4dbd88fa11ec6de8e1d24763862952c8410e354a8e3c9882ca5431f841ce529f889a1df294ec5d10af14a6e1c683baa53323cc86e528d97760e9c5da527b86fe10da938c38d24c649be1dd891f139e2532931c47d08f64a32900d163133d47fe099835ea1bb11f423c92009f033e040a4509388fa11ec8738e9f24764372847c5c503a13ed615990d09c2f02bc70b4f81871a410a7b5c2b305623a7279bc95311b537766ee927a9d8706448494e0188fa024a6eecec3032212c423e84791bba06b40d392631f0202c48ff8e989bbb3b0c0c8927d096211ec6ee908f21223ed40da86bf1ed63cdc700908d015e3a02846c47d08f247fa79bc47b0d7e26944d8897d133e273c47992771d0211f423c8147018a3cdc937817f2119392620e81d09bbb49f4258847d1bba498c4d3898911b2392470d80af01263a62724cddd09623f3c9318417134227444828ec3032239227acc74f10761c6a724c125039924264d889089bbb11cc93e8ec3032206d46ee8f591c91499649683089eb311ec7ac86bf015e387284ac91f139e24aa7acc41724e1392620b8ec3032249f423e847b1eb2392491c8f829eb311f423d8f590d7e3a74049909511a53d6623e8479133e47fc4e788f302920e347354ddd9d86064423e847924ca37747ac80af23fe394a94bc9d112f524e61c6903e8eb7250c49c83430eb60ca27d1c8f3032211f423c8f591f46052294ac4f90a353e8e1c68fa2a4eb00640139272a4e3268484ac9d1120a424e2ed81d09d8712d4259927d096212b423d847924ea3b0c7838f051e063c2493f86bf1e0226944d8897d0b9a15e2761c4b324fa49d425884ad08f63b0c84790952122424c35f927f134a42344d8897d24de3ed40598e0124ee02c4740526f88f24a52761c4b324fa49d425884ad08fa11ec76180b324de38749428e19247602c46de526f896612c493e92751d8649c4058926ea51f1ed428d526fa51e3a7486d84d124dd4a4e23e847b059e4a34821528f88f611e435f9277134a3a5c4d8897d251d49c625680b124e24a4c93f90e124ee3a62949d0e924ee3a82938d0e724ee3a7a761c4b5096649f493a84b1095a11ec23c9271011a02bc2398ec31c3a4a1435f92931c314a562ea8578a5271754948c9a522ba15e2947c4d10af14a361c6828ea51715742d85271811212b4941841724e227444968309059e4a26056928780be02fa938c47b13421afc93852859c36387c710927f8aba210493f5283896212cc256847d08f63f547e78fd3249e21047e692818aba49fe2f085b0a4fb49f4848829d205149f6159829920853b0e7618e53015e377293ad27524f712d477752798f3a209a93ad27508e602bc703527588f6427c35f89a71312236425a847d24ea024c71f527588f6427c35f89a7131223644d089d1125a12b423e847324ea02cc0498dbca4eb022405f805f24ea02b293bc03b24b949d61678309083210747da5273877a0c741658234a4e33a7423e88d3012549be23e847922c149b62c3926b81363012934c4b51e0a02bc933c4731c39498e23d90e124c6423a932c47b1fa23ed4931c2b30d7d1c0e3818754a4c300ec048525fa45625c292ec47b2479496e3da87b10b6949663da87b10b55495e259847d08f205242ed8fa9071a3ee292ac3510ef21912929c27700f91f063e0877ca4a30c7411d524f9fa248ec7294f59835a06d47ac524da31603148fd48f9936223e28bcce85213e0af404988d1139e23cc0a4838d205904060a4814b020245e40d1524b871a3e82924c5db1ca1491e2e692458bb63efa40ac8410b61202640488150ef9490e032845ea4830b9438f523f84c2)) (q (ReplayFast.packedGroup 6 0x11ec38190fd21f21fe420c82b30d7e26944d8894f096e12bc1dd9049071a05b47c547038e0643728bdc299209943ae1dd814922722532872c38d2099437625790aa8e07157466684a7087612b423d82b31b4e105c74e86bf133e26844d289cf13a226c44798905125a253c3818191036a12bc8fb508d897212bc7c890dd1ea51c0e7d185b1010e02b4014870321c93a7625787f9215d369e2578fbc999b12ec257847b1b4e33347208f111d3a3c526d3c4b7095e11ec75290fd21f20ad43fc923121b5333625c84bb095e12b42ae9093082e33341b8cd991b3a3aa41588e0111b226244988309059e3ae40c881b506e23e3a666c417097212ec257847b056643ac0c881b51b461fe435f899f134226944d389cf13a226c44c488f3125a253c46c8e0106160c246668e4b018f090425c84bb08fa11e41dd83bd06220d941f68147071a031c8464da39d5a369c6d183711f2543ae1598417097212bc256847b1d7216c416790eb0ff21afc4d089d124c943ae21d92ad220d424e23d8fdd1fc2395474ec2b30ff21afc4d3898911b23802672c4d1097212ec25b84af095a33946cc90f91b3a3c448818fdd24fe105c0c881b51f1e0dc475484a702fe3a747a887ef21ba23cc4e7904d129a0a6494d4371882e11f423c82b11c02236446888d31312273c4e8893111e62414184830b028e05240e6824107da031c1c68371211b0d0c8bd82de99cb134425c84bb096e12bc256847b0566339435f899f139e23cc84690931e1a3c4c93f819102fe3ad486e90df82da3aea849d08f08f60acc35f89a51362253c4d089d1120a267c4e788f3097212bc256909321be43ac93f8191036a47de0bf8417015e0eec0e691f51e3a047c6eb51f5a1ba0e3479550eb882e12b40578e2b21d606440da8f911c3205fc7a950eba502222444690e58136300286fc4b9095e12b47ef927f032206d47ad817f21ba3c82846c47b0566339435f89a71312236426884bb095e436c8468e011c81436e25b84af1c023a92846c4d1056611ec67286bf134e262446c908d133e273c47984af095a11f423c927f032206d47008e4b02920e34736508d897212bc7008eaa99cb134425c84bb096e12bc25687ef211a129c672908d0fde1344849908ea1b312dc8535093894e12b474e8e53897212bc8564ce599ca3c34789855d1ca5423684684d0a11f12dc25790a6a11b12ec2578ef10fde12dc25790a7095e3a1c25c84af095a423c93f8fcd032206d43a782b3095e11ec7de8f712152105c700908d11b21af44c489310cd60c2a7e6c8411f99423e15984ad08fa11e47ef84171c0223644688989139e24c44798309059e3ae40c881b51f220524827c38d209d4116423877c9fab4a5c4b64fd3934227444b64fcd916622b41c0843703720b8c2d8849d0e353e8e16783089d3b49fc0db8e9c89a3134483e4f8785962ffa7c2c8c911d727444754f8186ae10da7bfc8d7121207527a6c12103993d2e3da91f69e0b04840714f01916622b41c084369d6727144764e21848e0b9a70dc3170739134626890969c33047c86e8ddd839a338647989cf120524e61c3835e89a3377425a84d11d6624e405792670ffa33262398e1889a324e40bc893909a212c425a8f03015e3322486c953121933262398e1a89a324e425384b3096a37743f784ad0aba13447828ce11e0e1fe47d144d1896624e46ee87ef08fa11e42688191036a06dc66487f91fa23e0c2ef8e9f120a274447a8f809993129c2568cc91d3a3f547c384171c4205fc7a64e21a1ba23cc4e78903039a047c0578e209d3b15742f088410b1a16ac70fc7b523e9364635586a90ef933267e98f85082e05fc7a590dd11e6273c48181cd023e02bc70f44d19bba1fbc49c927d09a21fe493444d18aba12b4268927f08763f5420b84a702da364404384ad1f0e3324056802909461aac82283a1071a36f604d8bf299930b3c1849045125a248493144d1895a12cc25880af250a157425390eb1fa6178420b858d02fe05b42758f4b1f0a047c062803d01c623b44e2890709a2075249ccddd095a11f423d8f6b19923a7475084b5096612c449c8eb321263c0486f8fcd10823c24059849d0ad236f401d809111b226244928f7f24763e0c949871b0e9e11d48724f7f895a3dfc847871b0e9e11d486c508f859e498c81f4fcd88fa11ec9534f09835a2052780c7f90ff6436a750d0d10ffa433249ccddd19923a747b584ad08fa11e425a8ea1082e380446c88d111a626244e789d1126223cc4828309059e3acc8478eb9032206d474f85d51efe24e40a44eb981124a22759cf050ffa3c0274ece9d0ffa3a5a750c47d08f6493c7e64e9f882e0742664cddd19923a8492b8f6b0fde11f423c855d0bc616340ba816309d63a7c74a8f47252a3df274fc55d1ed612b423e84b509663a7c7828e3f1e0e3ae475987f901263c244688815139e064494c4e9f89663dac23e84791d3e1fe474e8f491f064a560498041018a234446a89cf138a23cc47692949d3f12b40d680b30aba163c23e84791d3e4a14049803b11a223544e789c511e623b4957927f1e9a4aac7c352af88fa11e47a58f852557031494ac14b075e03a2750cea124af495c84b5283a46e0d7c3e188b6a4af12c484d4ea19992425c750909e9f9f006401392569d4312cc25a848b1bba12b43fc8fcf1e0e) (q (ReplayFast.packedGroup 6 0x2cc26884af1252269c25b847d08f604046df8e251c52105491d8e22882b12b4059847d08f649fc716840f8ff248e2080c10109a212bc02689a7096e105420790ed1d4a43e43fe9276881f13440268101082a12bc49489a7011212b423e840f1b36367c8788ea9012623644c4893112a20c2418582cf04ae097c05690170032009c034806724e61fec88292371319103e268804d020210542578929134e0224256847b081e12bc4d384ad08fa11ec23c87f90ffa3a8c87a80931e12236446885691312273c7c48ccd124a23cc0a5904700220a4220ac4af1252269c04484b7095a11f420a8ea51b26365487c927701261fbc3fc88d921fa26242f3893106120c2c1678265015a43dc03480670e9e48dc4598843250510562578929095a49fc85584af134e0224256847b1d3a103e93b86bf134226944e889b1125a253c184830b059e095c12f80ad24ea3982080c04d016613442578929134e11f423d897d020236fc711923b1c510406268804d125212bc4d380b312fa12dc23e847b0e0613440268929095e269c25680b312fa103c20a8419081a071425d84b708fa11e44c68b911b323674754910510823c24049849d0ad223644688f8f1312273c872893111e6040412d830708de0b3c95890fe9723013426884af095a49dc75685e510823c242b38cab105a1e4c5c888b4995722cc5c8c74f137b11bc753498d895e1fbc4c687fd220a179442088b30e9e11bc87f498d895e43d42f28841131a22ca4bec419096e12bc256897d1c4a49fc71649a7856645ea4bec4b7095e11f44be8ea521f249dc04983ab11a2273c47989a702c63e2a4d3c4af096e11f423c814b018a05d47a7497d883212bc256927f215d24a623d84af0972440c1598eab095a12dc87d81ad016638ac01d809111b226244d386bd0c0223444e788f3126249dc23e923b21e60224494830906160b3c12b825f015a3f3c80c493789be1df2494c4b9095e11f423c83ab1252052c06281751ea524a60b18f908f231d3c3c84835a5221afa3c8c7c3115d1d6e2368e02809b1344257804d20fd16164de875e809b134425b84af009a429a1b8c47d08f243aa026c4d1009a437216fc46d1c5101361b8858509a212ec257847b08f20acc41a8417172206440268f0b0ffa1afc4d089a513a226c4482894f12fa0ef41dd857b05be059475a80df03990b7e25d84af211d031e0838405037501365c881b50322105c15984af08f611e40268ce50d7e267c4d089a5139e27444d888f3120a24b44a7897d07763334063857a8237375c1c68df2818f105c1de8791077612e425d84af06120c2c0e680df015e046c65580c71bad046e1b283ed04820c3c08d825f06521d6c49b89cd13ae24a44a082df06860e3467c4ce5882e0acc256847d08f21fbc3fc87fd21ea3e24666814911e6273c495890319ca43bc3a78fcd0b6e0742672c30b04ca02bc711404d882e0acc25c84af08fa11ec23c90f31f221ff435f899f134226944e789d1136223cc482894f12fa42340a383bd0af60134060831d09d603ec08c81cc9723105c15984b9097612bc256847b08f22e447858f130ffa1afc4d289b1129e25f41dd85790b6e175c78a88410b6215a48474b91882e0acc04384b9095e11ec6728569209e2e4435f89a1134a27444d8892d129e0eec1c5815b004a3e8c891504f882e0acc256847b21e61ff435f89a1134a27444d8892d129e0c241dd82cf071602b4012815a99cb12b40578417056612e4257847b08f2339420b82b308f643cc7c887fd0d7e26944d8894f209e0eea672cb910d7e26844d289d1136224b44a7897d077633342bc85d71b4e16dc6724da79f260e348284ce5882e21042d8849d19ca0e346eb830906160b3c132871b0e9e3e32672cdf306120c2c16782650e361d3c8254ccd9f120e348234b91895e02bc3fe89e788da388a4c6c74f08de43ba41acda709a10dc62c284d1096e12bc23e847b06e21c0e8768ea5247643e21b8c58509a212ec257847d08f60dc47208f0b24763c421b8c4d1095e12ec2c28703082e12e425683710b0a20d4480c1b5031520d626884af0972161425d8703199a0acc0448417096e12b475c82e3059620d421d882b180a1fe43fe90f4906b215c42081a58316063c09f8569019a496c2da815b062e0e743b987cf0a3603f41a584371722301c1fa87ab106a06944f3898d1201333623e847b21e648ec755470388fa11ec7ee8fd7247639522c2c4d121ba13443818585199a369c20b84bb095e11ec1598ce51e2a1fe435f89a51362253c8fb83baa11f48c475d4da381aa034428d4ce589a21c0c2c28ccd1b4e12bc21d80af0566105c0bf813719ca1fe49364ce59c5a049404d8b62999b134438185e1211d1c162368e248b0b02ec2db8ce50bc212bc2569093082e161475482b1199a38022c2c4af097216dc67285e12126105c2ae84bb095a11ec1598585032206d46d187f90d7e26844e889051d3d161621d8eb90112436c1658c0114b61c142c284a2a1b7441c3aa87f90b0e318a672c4bb096e12bc2568ea521f23c347ec82b5082e436c666c8d911a626244e88931120a0c240e882cf03223ae2381c4d1097612bc23d8ce5199a1c0c7888ec51e2a0acc20b87f90d7e26944d8894f095e12ec1dd90df095e12ec918c38d1db147de76c838d21bd1c0e66684b7095e) (ReplayFast.packedGroup 6 0x4942e881d4834b069426a907e8e3b01248d2470386861d7c8a5894089ab0134257873f212108fe13c835e846f08fc00f823689a706c41af439f8abe1df20d2c04d034a0e7c86c81a5009a0e7c84b447da56612dc25c90fa873f12bc258873f21c10e7613e835e85bf22fc47d41a5809a0e7c0d280b101660b7c4158e29095e0e7426989a708fa0b2c0f48c0488fb12bc269847d08f20c0420c8ead1c5a024c01d805711b6234c4a989d1130223242bc857b0a7201d216fc1a5016206b41cf804d0e4212b42f282df09aa367442088150ace07a428dc8b3254622d226ac1ad0e4212b423e8fb51b323a547508841102a024c2b48e0111b240f47be82f91312249493142df834a179405881ad009a1c8425684af0e7e135493e8d99102a12742b482cb208624cc8a28e9d1f0506961cf804d095a069471484af097223cc3818417134e0e74269843b1056301404d82de89a71fec3fe9104873b43c439e90f485bf02fc480805f0876022475c82e30596296c0c5818f0ad20124066803702b60c641ce88470be216c20d2ce191082146c2db84d3095e269c1cf8479034a02bc16f891f12f606440da89290e3a07446cf857892533e944948f5a92f7247c257897b13cd23d64e888f492f712bc23c871d0af225fc4bd898913a2254448283bb03aa385c1c58089023604842b4815b019a373a4f3c089095a11e46838fd70af225fc4c4895107760e2c7d2838d1eb615a40ad8da30b69247e25784171f790b7e257871d0ffa0b7a38ec4af13cd06961cf89010a3616dc26984af1c32269c42084b910ae0e7c2c7809d011212b475c82e305961c740d2847d08f23f5c8b08e548e3b0b2c42b858f013a022438e81a5882e069238ecfdd0ffa3f5a28dce1910820e7c0268721095a3f3428d81b701561c6c38e849d0d561ecc48f85aa8a3712b4026839f1c321c847e688410b6216bc24e85650ace1ed4499882d0f2622d421b834b0a35388e01880fa9c3b0df421b4e199ca6134a70bc4790ba23862701c1d51b3f46d44bd44d3873e013439084ad08f23664420927d09a63f2c75090cd082e367c70b8e011c0616c42db8e198af225ec09289d1120a0752701c191036a399a700c4ad093a15a438d8f7d059e49c481e4d9f9f9649f423c8e951c02236c4a989812539134e269804c873f01341cf80b31b3e38a470184af05bd380e0268e290e7a12bc7014d9f895a15741cf804d1e12367a1dec7bd116d0e7e02683bd073e38a425780af21ba1cf4701c46d1c591c0e8ec9106873f0ef4057855d009a1c8425685e11c06210493f8fcd1c4616ac0c881b501561fbc40988070f6a05fc1cf8703095e269c70e84170136386467b8dd71e3a364408f84df026e2d8c5b3889d16d5386620b837102360e3470c8f2a9c3b026c7744703809a49f4733873f1fa23e0c70e8f49082e38621dec04d1d4e12bc1de88f3082e269c256847d0e0616dc787873d1d52024c46c88d31312274449289051d3e07540c881211d723d44167904d24c605a47c74f0f882e269c256847d1d5a024c46c88d31312274449289051d3e07540c881211d723d54167905124c605a47c948f39fba1cf47f04703877a10ec7018ea7095e269c02687031fba441420b88f310ce21cc43c82cb180a301c60188470f26209a479c4171f0d1c0e1de8ea7009a1cf425790ae877b380c75384af134e1574044804d0e4212b42f0884124fe3f3471185ab032206d405587ef100e0e7c16584af017e3ba420b83bd1c02392c4948e6c877b123425788d911a2234c4c489cf13a22544479890507760ef40e6831d02321c0c7b84f0b809609ec11f47038f6a12b423e8479028e47d406080490e0603ea774cf5b1f4a0e341b882f917c13a9e701804d1ed638a416585e1095a0134714927f036a06443908fcd0fde201c1cf8e670e7e13547c190431d3b0e345fa4e679f963df481e8417125138a671490d10e8e43a2714c73d0e7e4352711c84124fe02ac38d4e03809a367e7298d989b3b12e48564d999b32434425990e69b331c9c39f90d299cb0ad46724d5393a2234a6a8cd511aa60d7a6cac44b094533e684087f72115339614e8e66999b10748454cab862e44925c8c5390af526863f28850931b1ff435f497da2ca0c2a4a7d165061124ce42182e30e350e7e18b8401073d24c65138a5b05ea293a48fc91f105920d623d84790ffa20d2494c38d06e1247e3b3851a8eb70a641588e6e8e07137c27d851b06a61df46c8844d094513461a482e6881f23cc07189cf11d1040620b8308809b1344080804d095e12ec77480b30eb5040602684d1097612bc0808f11081e12bc25d84b71e1a06a475d8191056611f423d8479123e3c2c3fe86bf0e06267a48fc4af097612dc786817903523aec0c882b31c8211f423c809311a21c0e4e788f324620522207c4d1097612bc0808f11056612e478984b71e1a013423d840f1c8205e478587fd0d7e267c4d289cf1362247c4a7815f095e12ec75d87031e2a106491883ba8e0712bc25d80b51b9212e478984b71e1a12b44208815093a1c0c38d874f08de3c3a381cebb059e498c76c440f856611f423d840f24763c2a207c4ad08fa11ec93f840f1e29040602680b1009a134425b84af020206440d681a71f16269c752847d08f2024c46889cf11e605241c69048882b254c4994101809a)))) (q (q (ReplayFast.packedGroup 6 0x259c2cb52c393561ffa960c075063a095c11a52bf849a17ec10152bd863a084a95dc1130a39452634b9148a57304e403e439d84ea0e7295bc4bd12854ad6274877ca5670de419c48f191e22602958c031018208ec18e80e0a55f0b84171835ea55b13e491c52ab8a4e073a954c1b703720d7a889c5bf22254a9e0c880aca547033c950c50f09d1252e11180368ebf252c3af529d83324a6e2ab8146a5331a74146406780ce01a41af44d38366134a94ac551032a051c67081cea52715440ca90ef028d4a46013823aa5131a6415482912282024a942c4f51e0949fe89a80a4a4fb144c274525b8892496a93bc90911c549d604e80baa4e704ac1af527180de0d7a934c4bf24d149b606280e2a4d30674050513b814244ec04752678d46438e04590e28ae716f42b9513d85aa07dc89e438f871e0e4438140db83ee0a5c10980db1179496e35189a6a4af23bc46b5255855a0242348c6910d8e1a3a8fdc79923f5493e0d08094a49b12fc0d080a4a4731a9c918c6a50ef948b640b86e0a4530a84827c69d03ee413a90ec07f05361a749308f3712d1481e1cf877d0d4e128a8fac089099a1d2c351861d23e93d6e35184c50e963d6a8fdc37b0f9147de0188238923f247c19c51f58c2e47920d3c1a70159479e2b5877ca3cb129436d8d95903a202c1cf8d950ef9478646888dd22a5476e6a98090a3b320443be51d3894a46d640b86da8e17236446888bf11ba1c2a8d4c00d0145469602181f7012246468a089bea2fb454c46f8d53012545ee42a88b2a2df2344048516d83ae02b28b0c61b23c145562fb8644a2a70b54753515188f60a328a5c887105144fe24384950dbd44964ce8342a247137c28c508d8982423288fc6a30e961b7a88ec4cb0b6144562a8814aa22715342ba412d826a04b2888c515022d43962a690e4a20f3cdc04751059aa6023a87cc79d105143c6002828c822321042d5410d821a044401b50ef91f2238c05050eb818a051a053c0a7226a0a32874c1f70519439e31c845aa1cb16e42ba50e38992454a86fc065006d437624e8814a1b71fdc39e86bea1b3180410a50d585aa424c46f80a2a1272484040869905aa258400a828c918323044b4509185aa455478e508f851a249c4b4508d80aa455a30bc1ff0c2d413e16e828ca087234404944578e3e16bc316850908ad4066263806b059e02b280bc1fd006d3f762a881489fa301040484fcf8d7e120c2bc4fcd8ad220527dac84111653e8e27a85749f2325fc37d4f89a27215440a3801312853e1e062814a9f0713147adc6390e313d662ab809482630ad49304129825204c41af4f55898a117230bc6170c6a17fa7a8c4c700d602b27a4c0910002028a78ec6991e1f0b5414744038fce100c70d4f0985b63a9a774c1a1139a3ab600580a099cb1a5c16d86fc978f178c2ae84c90b612dde035899296af18b422f470b8146003414645078e16141a4f7c083249927b603f8b56812b010404a49d785663392499c4cd126527563558f58902b132440a49d1899a3c224e7c4c92551273604192068c631eb431849c5852e46424e1c7a5178d0a1e3d88286938315145bb428b810a0a2a148c085052118ce3d6863285270214149428f810a0a3a4dfc08522a11eee3d487ba90731eac41c48378f5620da22bc44308ad0536041814c828b020c0a2414b8106052a0a4c0830291051e0418146814b02040524325861e0c92194c30f0651027e040809e814f020405340a1810202824dcc3e72221023e03f808e812701fc04949b1862e4a8223ec47d095e438a4c9c4c524592576264927e929725744a5491d92ba24724b2c9cd12c925064e6894092a727344c948c192a62302493c953124d23f64a988fc91e3254c47848e792a6239a4b0c9d112c1005e4e88016921f27444874995937226522c2c9d70b0926ae4eb89d49323275c4c8494993ae25224c4c98913dd25464c48950930726c44f648bd938a22f24bbc9c512ed250e4e789429173273c45c4975939e26aa4b3c9cf13051d7e4e1875e92cb26fc3af496393821d7a26ec97509b912164b2848492c3258c242494592ce12124a1c96109090d0e4a283429283250c1a148bb92820d0a00bc8bb002d23064608016917b22f400b48b99172005a754c08b011206f2753c4bb010244fa750c7af24393a763d991e49ccf1ecc8f34b5389ca2d4a175c7b105d5394e1c291da9c5319dc8d44bc58f5e2f1270cc7af22d9385e3d7917c9c031ebc8b7415b8116056a231c44908c5116e224845a9b47022489140ad811202b2426c7b110990e8e18b83a287430c5c1d048558f622152427c7b1109d13a622584e88f971ebc3e547c78f5e1f1a3e2c7af0f89214e3d8885281af0c6c06b4339862a0ce2323c7b30c8d36763d9911e8c971ecc32546438f66190a6ccc78f2229341e3d9911c8c8b1ecc32246498f661922230c44908c11176224845c8bff11342ff42038632080a4f3c7b52225145e3da85168a3f1ed428f45198f6a146228ec7b50a391dbe3b79254936722648e949879362261a04ac07f018a47ec04a49a7898a128a1cfc561073d23b64e288ed01c525fe4c489b292f701fc34c82a916ad24a641986fc924b132c2ae85e32451247e028823880c7018403149018c5a1a32031c06306bd23ce34b86fc91b713242ae85e30b59234e3fe857889ab) (q (ReplayFast.packedGroup 6 0x35e46bd80ad27e24fe49fd835f036606e47bc90bb09624fde9fb84d6a7f701ac263845f0c7a19043a953f980d6131c089845ca7ef25b49f9cd5311ea023c001929ca7e301ac26380ad032242ac05993f1015e3f142ed8e8f27b6235c48493f327ee01f40248f40a7ef3f149fac121039d4fce08c85db039d4f6e9ed918b201e3d04929c04b24a54fc6855806b098e117c33e93dca7df080c01b53c180d625c49e0897f09061bda9f6c465213d4fae08c81d49fab3f542bc53e9893600da9f3c5c12175009e013843f08bd4f9634e9036a7c71bec9f0c92713694f7e4c588e701414f7623890c0a7b7010c04882a1206d4f6616d93d7a2ce024a9eac7fb07754f4e74788fb853640da240c8df1aa6462a23fc47f002612049e8838d11f622fc14853d1871a052a04fc19503a2241448188f511ba029404f84790016051a9e7c33104694f3613881fd04694f2e065812b01f54f268af8092a78f0b5405153c58c4218643be53c3a67e462a9e0c4c712e225ac4bf89670b3216540c88509015a118c167862d0dfd4efe0f080aca77b18b441886fea77716ec9dcc4b109ad4ede2198756a76b12cc25890bca61f122c98753b384864ec62f98632a75f1334035863f08bd4eb6259872509ad4eae14d8090a7531a8c252931d1342128a4f1c9e31071251630e84a90586447a47cc239046e07fc199877c890b020c34c82a7071a12144a288f9117e4e9e0a5801126754e962a88146a74716fc2a688d2a7430a7439f869909ae3f4e7e986bca5af15344b388dd0b7e49a40ce805325ad4e7e15a8090a71b10749c6539d88f60aec35e539b822614629ccc61d0919441e2bc910713014e5e2b4850f01aa13a2280c79d0a0147e68fc808ea72b206424653018aba1784980534da69a024a938c06d24e14e4e77488d0a72306d40ad538f8832315662a853b0a6a316a62acc530a82315200fc031003e03ea711c0511c4608f2604cc0f0a7e30229c6c5dd03a94e2e708938988e642aa4d3c449134d4e1e03584c708b9439e26290e6a70b042c947401980324a429c1c05101f64e06018823aa6ef026c16548b980ae22e29b7c2b701213a0e2d1840910a539ee7668ef90c123bda732c51913812fee062804126de052a5f8c6390e320b94035851908c52fae5f593771d052fae40990031ce60a9c73248139ffa39ea1dec81307792fa65f48c0517e20e9c5fd4be997d22fcc1d78bea97d30eac1da8be8a6ff41f4159905ea5bf021496f518f88e611b484b50038552463a07bc0f720054df6236909c821304240828036a6f712d405153799ae611d465153678e12117a9b2d36526ce38225eac26117a94dde15a8ffc9dd344e446e84bf1dd11c0e3a6932084b3096438153758c2a0e7a9b9c10f006d4dc639c874521554dbe47c88d701214db624e84930f661ec438f50038f4a0cea7fac2bd05763fd27fed00320ba0adc7fe500385620ab48014e839cb63a0c9b5c2ab1cc5468e3e8932b100231de4d589e0970b0fa417a824123452e0e9b58c77170615045c24c778a8e150c63b536b8a5214bc2988b888c570bd4120862aa6d312d4052536788de425a9b2c46708ea381a72dc2b5055e0acc72d5363893a122c3a686daa5971e1c96553619186276a89bc94713a531be24e849318db1ecc3d8871697b301b422f4bc9818a27369269137139927065e489c117b214b42938c7297b331bc29c8c76938314fc4e0853318d92f5e9b08bd90ce2198c5eb4bd9a6c22f643358c8aa6c319b4339866717a94d7e031807ca6bb09ec05c535b89ea4d3a9acc6970966250a9abc73f09ad4d560c885090b354d4e15a87270d7d4d467568146a69f462c9a6d15f0ae94b162ab8199258a23429a5c5510af14d26032845ca68f15342588960a5b7021496d5345856a024a99ecd5311ba4cf404753438aa243aa9a0c4f521c94cfe91284d6a67b0004050533b8d320a428d1c36b23451b9611a82390d0226ea36ec853109a0d1c3b187c8891b1b7424686e4849700dc919824b06bd468e13691a3084d1f763ee87df09454ce61f98836a66f0064013823ca66b0b5c147533380ca264a998c8b511661e4c70052f98086182497c532f8fb6222c412532d8fae0e52995c7d1106d47b63c5836d076a47b2994cfbf0fee3f12993c889080e1c34175532587d6108a570c3df15c14c8e3cf8ae0a6431a8c370531f8fb6214298ec55d0992128a98dc0430576024298cc001011d4c5e3049130a62b1a543f786e0a627246c49d53118aba4bea987c49d0dbd4c3640b88b682231324088530b9aa60aa404953098f5e1a2a918c6e50dbe1f74918525183222572073d25101cd005e0fb8016a60f048c071530591ce25ca981c19501414c0640b858ca5ff26c40ad421583ee085297ed225011d4bee26585aca5f31af48998090a5ef15444b0511d835a447297ac307014a4bce46e892aa4a704cc92952f185aa23748b1915725df003496952ed8c7a0d7a975c8dd25b94ba6012807ca1230a7425d9090a5cf1a8c38d52a7859e4a9a972c11901f54b8e01b80ef04794b862fb877ca5bf1a6414e86bd0b66251296ec05d0976028296dc69912c14b664208716a5af165c284845ca5ab0b6c05252d38d320a7414652d18d320a32967c27b04754b36008828ca2af13048ab52cb86d21eea964c35b05cd4b1e062929ca58b) (ReplayFast.packedGroup 6 0x281209dca631c9e3932063c36307520f9c04580891d52484c2c780c70276041c543807100f604e40dd82f1147e036420489b9048209b459c40f7884e298c312862b01ee28fc17d8fec9357150c50240f78c5603dc50285470a7a14c45988aeb16021e64a1484df105e060427e40f793562c3c1bb807b01ee07bc57591710a462c024d5c3770a6a150c57580f7140918ae213801b005a08e4315883986ee09ec03d8a050a8e20e4598462b810e022405c442787ce189442b8087084e2cac16582c9074a18ac4ac921108460d8c1b591ca8c57021c31282c9040a0b2c1d291ef0c562cc41b79457154e0894a22462b810e1894164820505960e9444c8b35135628fc112862a9357189412b9444884f18940438427059520e63cc87ca884f189421389e9135625648f7808710720b22700c24104cd27a61d283ab074e2cd4553888b110e4c8c5878e01166126ae42b8087005a006c04482cb05920f6c553823b13720be4543840723a920e610287d707ba221c5538b3106c6515a3ebc205166a0f6c315caa706c61e341924427810e022421380ba864f1e34193442790ae2ce4390840d03d62c3c45983e1084d189642b84a1091e189459586db0dbe206440b89ab16623e7c443889b159e2ce458784270c5516463eb83e701124ce441b8a870dce0ba2213c1c50116461c55e87d707ce078c0eb8a0514360db42c8883913d246b4213842306020e9c72b91cb947e089455349ab8942123c31286db1032205c315877f83d6078c8e5462b8116021c0c5462590ae021c044874d01760ba40e28a870c4a2cc4315877f157a26ac56793b783e607b48e5cb0f1c03151450249ab87da1abc4ad8b350d9e298c17891ca92b70dbc3c083ab0fa6108c4ad87fe8eff2cc4045893d235645141d0918711620d5c3b981ef0bca281428c8533160118ae044874d05d22a1c0e287510d5e215c1d28819276e2cd4567878106de0fa4211895713561ffc3e987d1157a24f459c462581121d341748a87010e02ec0e287510d5e215c250848f114e22944478899159e2ce459a86e307d21eac3e8942b074a18ac31283cb157918ae3bf87990ffe2a9c4ed8363235a108a312c311159e07143e58e010c4a0d8451f8a0503ae18ac07f8a1aa857021c016801b058e5154a158e0104755156587802d00361e64a2a823aa8b31a1c8bb54578f0e0c92a1ac3751f4f1e7c19b4f9f913a0e048a74e57874e2a9c3cf942916620e9c553833d264603e4502853f15d504ee909813a9c9b021c016801b047a395c7264f99876a2af41e68b349caf00b400d8a63047a3e6209dc107027509b64ac895523de24644ef832704da50d43c3864d10ae1f345984e4f9c9e0aec1508fa69c9f021c72782a31cad031e0458089018d3e667cf82a91f3151562a0853516622f0c57554538f261f1299cc6f110d21f5c99c542581165092a28c7d30729513e2038852a89b217ca25c7d1107151260438fed0592298aa23c3ff0e35511604382c9059600b400d944387b608eaa20c02d00362b068fd917704752ade043802d00360b2c11e43cd81160f348c34a9995322ada50ac1a114292a6654c83b5158150fe8b19139051e0a2c2418011029549fe260927f209d50f6982924ca877135c4b6896b1aa623747a454398aa24d32a1bc331030d50d63eb8838a8671e944175431879e0b2aa17c7d70b2220e24a0c7992855016e02c805b128150b61bd8338a8570dec3e5542986f61e6419b5427810e0894163542587fe4512a11c8230dc1508600780a2a83f0aa4048517d853645f2a0ec44908964e128e2c38111264712a0dc30922ca0242a0cc30b2823459404953e584a20bb29efc845035e16c29edd3df0b2d262e473898aa7a315441c693d105be4cd29c4c3d5087523ee85588fb271211c49ed5389a15623ec9c48e1127ca1d629f6c5c109ad4f9e05292f30611220e20c87fb11054f9699993eca77b13d47a04f9180960cac13b823491f742ac9c48e1120d21c8486387530eaa12cca0a80651f223be416d88fb216a4ef44b6897112d625fc46e93e72176130c22f862d27ca1beaa02c30706d60c229f3d06922ae003c04093e5268d1d6e3ad9086a77b1c84a0848fba0d24e247088f911df20b6c03284b30e4250647e280b51d1e23ec26b93bd11a24954807804b04f601f40978f41008250129ded069271238447c88ef905b60194259872111ba25d40528191277a4f9a47dd3891c2202d474790691f223be44b6896b1aa6237447d8f48a83341a49c48e111f223be416d806509661c842ed84d712e225ac4bf88dd014a06440ce90bb277b130c94093bd08bd505e1558100a82b4fb485554138562024aa08c5cd09ad503e0fb89bea4ab010c92a482190421df2a06c5650b55502e035845ea8132ddc860540780d600daa02d3ab206d500e19582790469500608f825f00e94ffe9798306a7fb0b5418353fb8baa135a9f8c49b0e3d135620b84d4a7b71d3c86053d588324f5299ac69d26694d9e403877c81b7021406d4f9180d6131c05780b31d1e3f149f893fb1f224d9c85585db0e42431c25984d7244a4f6a9fdd3f106ae0d6c17393f127f301ac26393669f234fc46bc8d7b206e4abc9f882cf215602cc7e285db00d6131c39090c709661a7426b845f12e218b47c853f1a15602cc7e285db015e3a3c03584c70e42))) (q (ReplayFast.packedGroup 6 0xc24a1f892a9843105c1c68c20a3e715a48f953db85ae1bea9e8c1911ea14f3e20e830a9fa73f4c94f53cd8b7e4e8c6cf8e9e9c9b129c72653cb92ea267a9dcc08900be012c919494b8466252a8fbc01d23ed4ede18a831904794ece0c791f303154df6245849d0dc14ce63d987b500d6118a996c4df09f938d62dd85d31c693fae2dd85d31fd54c8e3d98462a53307dc94c5207894a481a2cdc1910b354c2625286db093a163272bc4871cad4ade2a6869d256d4be62a8854d1f154bbe2ab81990291442e2e485df22154b5e38d88310b31479e2b691e6a53f17249dc527f9aa6488a927c48b24771274371522392da4eea1e4c7e10f3e0f2441481690671485e99f808ea427008401a8234a423132c05651fd865608da8f9c0cd02b547c624384950dc50cde3d18336a3d701ac263845ea3ab1ed4089835ea39b1d8c3b88626a397053c1f151c390324c7a8dcc7b3261146b64ba896a925312f449451ab8f36189a8d2c331046d2cc623d8b30a1270a748494f8981063e222c8c2970b213d2625a8f48a33b0b7493f519785324f424adc87112b545c62ab924ea2a30aec97c509180ba424289ec29b234933963938ce4884f01fc91d436986d2109a888ce19288141762f293de88ff005423f501788ee4df215ec2bd01253fd615a8ff4a0070ad4801406d80da444226ec44509b93c7614e8f1c9fdb01249e54fcd86d2515a7ccc04b27993db61f5944c9ddb19549d943f187e24cb20d4c1a91f9918c632a86309d53132c0dc8407015939ce1e9943495c3226c75046a98f3e2b8230bc6a90c2d2d4e3da8b529ca71e547294e57892a1b82727c4a52845247e48f82369c9b158c4d34e1f883a0c2263bc3f905d92fae3b387c8970b1c9c37d4b398a9a165a59ac6f10b312cc62a685bb0dd61bcc9dd91f10b312cae3d18622961f467438b4b0180a24f3a575c5d309ad2b3e2ea8574957b047c0704ab78b8a142c25b8596954f187411c4a87870e1f2253cd3fb14c748940494a3f8bb64fd24e6c2db1399286e085845c940b25ac46e896d12420b5497793c693d3015493449b98aa626ae46289d3100124f6251883988964a7a3ebc8c513a51dfe16186e28e2b1e5c3e247118886153425b89428c5712fc96b4625833a12fc2df854d27b5164646388dd1192248489e449785aa45449e34427a8ae46e496543cd889201bc80b43c58e221c54251426d8f121f4c35a87fe82770fc4a1740f78942125c04491cd05d1031e09d80c70942123c043801b0046022407b86df0dc609b459894591d4247f2136c77f241d03de07b9223159d03de09d8a63018e00b400d80f7166247ec11e944905f60bfc51f9459165503de136887d01ee2c3a136c13b14c6031c0118497011241b417d82ff05e228fc5958a87048e0ba417287090a5e14ec1ab845f1602387c575413b884e1894567862b16620dbc09d8b3510e20f341e28abd07ce16444ac826c8b23109c3128acf0276021c1e682cb059247bc3eb43cd818e18ac5988625159e04ec59a887120da1e0421384a1091e021c04486af0db60f3454383e90b222ce449e8abd12b6071405d45918f021f443ff89d313be4cac16b903a879b022417491c30dce2ce41f587d1265631dc3ff413b8c4a2b3c3158b3106de031c0438089079a2af409d883905920b1c36783dd16562a9c43d878720da0be4543824723d60b9432684070f762ce44e389df0b2120e60638625159e18ac598813b079a2af41f3836f084e022c0448205044a2a9ca2b91a712ae26ac16086cf165621ec8368eed1eda108c17c81c5032a20e24d5c62b1662189456780c7027608941f08ab690732a1c8f98a1a8277021c51f813b16561b3c8cb82c88c57031c31583e10c4a2b3c06391fb154e0d8c213808b010e00b400d8089166a20e4a2c8a3f04760b244d587c5178a1f343b18797140a485c1a4834715d607141d182e523da29e454391a705ea478a4d5ca3f010e006c01180890c9a1d2c17480bb01722a1c0e2807100fa2e140f78877161d20e606391fb0942123c043802d0036022436d82c904764d74a20462ba3f612842478087005a006c16582c7047651041c28687229e1b6a312c0c70942123c043802d003618ac3128b311f3e385c1ea82cb058e1b6c343823a8c4b0f5406386248c57031c8fd83cf166218969db843a884f031c1d2842724062b3a213c3a5018e189455391fb284e2cc42138a3e8c4b0e9c7cc4427810e0e94165813b16561b3c59a83ab10e22af4836942505ea2a1a09dc30110f641b2063c8570c4a031c55e813b078b24f459c83cd166a021c16582c9074a0f041e28205159e2a9c1f583630f1a0c948d3895704db4844211413b818e2af4312808b010e298c09d91ab230e50945678b35150e0edc1788e732006417209dc0c7157a18945318087005a006c04483c7047a512409d8a3f05f609b4567413b805a006c53183c7047a512409d83c3159d04ee04482ff05e22cac54382e90e9e47aa063c0870112031c567826d0c4a031c567813b084e298c043802d003602245f58239107202e2213c087286104ee0638acf0c4a021c044813b059609b621980ba8277031c5678625010e00b400d808914c608f405d808708662faa063c0c701ef07ac90740c7961e031c0f189ab161d031e07b8aa7084e298c3128857027607240e58a1b018e) (q (ReplayFast.packedGroup 6 0x2bcabd834f068a55cc0dd8437171e12bc6bc8d4b19ba1cfc159841705aa55ac9f34b8f86a20d3c17283171b16337c6a7873f096a0b545028c2127f633d40b68d848377011c3bc876906320c5415f823d046a09ec31140a7ab0634ec053829706a20d3c1a98cff015e337417282d52ad655fc0b582c503762e3aabfccff069e0d1421b8d4b082e55fa053d5832af634ec67f8d791ab21a6425780a72b0b02bc66e40a7852e07dc16a956b00ba029aac1c0bd010e0c6418d80972b0a560c01b55858892329aac1c06b194d560689a946897c70b545f1557f81362f8aabdc0872af54cf64b6933d12d555f66ac93331ae554460fb80452a2155ee02390deaaf325ac9d64cc788ca331aabbc4651ab14bae97588d0aaeb11946c2557388ca344a673c47119cd55ae18b831b032206540ce8cf32ad635baab8c4a524b5329e653956f88d23562882c4731945329e2328ca68073022418c831b270e01ac2848037167200e48828984a1bf0c6418d844921bd55b622483190636012486f556b8ad2056aab4c473193d4a4e0629292a7df01ac26384490112535422f8b530c7a4fbaab3c61b240d559615d931b226744cca6e5563a31e381aaa8c4732aa1558623a90b2801300240079358839f240c0e7555f9012556aaaec38d205d556e45b88b30f8621141af555981c6004496845f98bf21912aabc1cf1672259c4815555a1ea16fc87e555388123d42aa8c4711c1d553e106820929b9553623b90a8aa97457c2be53758c364dd2aa4c98312dd551e2368dceaa8b11b46df5543836a02b297dc569036a4bea984c817261155066f28469200d54fe2328e08aa7b177c39784d6aa770e2ca9cc1b523e50a4e0088292aa6f11b4704553588ca42b2a99cfd1197332e446b536f80864dbaa98c69d1cd154be23290a6aa5b06447ac552baa4a42a29f1c69d27c64a62a94c46b215119c6331867104295466a8c95151cb9546615d9518aa4f11c4a92c4652139548e529820d14c95486022832101c1547e085851caa3b545c743551b88ca426aa8cc2a31cd1545e2328e84aa2b0aa47f75513aa260adc1528feeaa273ffc1509026aa230c8410b550faa1a39140228e5caa1b010c0208f22a9e70a9ca7951cb85be051265cd15d268132de65c8cb706bd46ae226848909361b848d586dea393472c0c351418ece4722410d1412531203e4078820a217175488550ed8bae43b28cfc76b233d542e99f8090829305140a4801109060a42a84c41b07754e961ed80fa9d5b065475693a498e731cc4368c709c6b3c649998f028497092c127835e9c631e4c4144e2f9c6a38bc2e38e309f6f422c2ef85c71f6d052e0a580110521541e2598f18920318044805505859e43a2a81c7fb0af954062b285b4a9ff20143be54fd90461294371476d8eda13f2a7dd1fb0f921e5411d54f987fa1c6aa63c31b298d53de18a8319046953d638a838884ab4aa47a8406980d20952a79c38d267600440a254f18ade128a391c7f90e45478e1aa864aa34f469c8f154ef897e250aa76c5b329bd4ace3d192b2a9d7019423054e9a4e2145423154e7a3f608eaa48c92105191c8e3919490a9cb1dcc28154e38f5e1ec445a54e1906222caa6fc6970e4a1afaa6ec6970e4a1af2385c70b0121536e8f3815aa9b314541af51a98122236446888bf11ba46a496854d79362100c459516f871a50fc8b754d580d61172a18c19928614b9694e819925c91eae3d587ad0ded534e18e8234a9a3023405f54718b8a51c2955c5212555039e00881f501cd533e167916aa99b0e34a1f51f9a3f24a72a65c41d03a9532622681ff006d531e18a80fa9c3f1cf470f54c58f3618a28b3d167273d52d625994b4a9870eac18454c18cfa1d4a7f9c2ad05363fcaa5fc00d25a152f62f1855d139d52ee1c69334a973132c0d680aca96f1c34389868aa96b1a5c37d54b3a2e60e8aa58d28f0b6952be3da87b10b5d1f061af823f0f821a2aa56c3f9087152ae1fc82e6a8931ff4a2454a9a5de3384a354e038b7e380c9d14ddd8332377496354a78f4213f20d2c2cf27a20692a52c12103a9528e484892ea9430ff4429549f8fd20e82a4ec64108c54bbe1c692ee81bb0374109549b8d320a7435f52b7810a4adaa4ccb5727b5525e20b9488a92b0b5c9ef549384ae08eaa41c0832905524634b86bea91f0b3c9ef548d85661ff47e7548b908e1fb2a44c2d705320c22a43c03104794b960e780c125c9521620b8e9f0a720732a41c55126b14b261ab92c8a903267c002916325a551fe1da8368a8fb034401b547b862a0c6411d50778baa41daa3cc003274951de92f8306a8eb1d1c70f547384ee09c41af42d185a20b4c45d54718a16509a5d3c2fb05e22e9aa37c10706bd04061598100a8db04ac0658116a8d7066474f54698d320a8c87454678aa21212887c7330e8a443aa32c5c9245d4bb638e92ed08bd518e1ff82e6a7bf0a649ef53db8d3a4f6aa30c1912031517e0188234a8bb06e4a2dc2e31ea14ce62639338a8af0acc4c65455857e41fa8a3c29d228d51362a88574a89307546cf857ca88b0b5c37e5441802203a2a1ac2e30372368aa18c41d0b960742a17c71112f24e8a11fc273047d3e269fd8f8912d5095631d8254881f047c96380c5081d50ae14c838d266a0b7c97754278332155c2cb5423a43e24b29efc417071a) (ReplayFast.packedGroup 6 0x353e01c8d6099af0fdc3f64ca79af234ec6928d4f194e343466b91049ad318b49ed4cd78096335c2388d72994f330414d803903ee495446c88d1117e23744df8d7d194e02cc66e82d522a63484abe4ca7a6f2329c5bb80b89a9f00e405a9104812f0d441a28d19012e18741424d39800a26fa698c4c92549025e18c83150586025c11e4d2f8f921a2a68ec319062a014411d4d1986320c5402782c3046933ee044831906361124a034ce98d46129498e4cdf825e531a03cc09d05aa01e49998d2899af0c6418a861d259d308e4df82d7014f42541834039807235e469d8d8906320c5439f8c23014e34349dc804b0892356466b88d90b66331c13d823b0c02451c6924cd79a764d146c240a7814e02fa611c0a7017e34ec6c2873f1846349434c91511ae64cccabb4c239b0a34ec6be913d1a492ff62328cde97c725b44b58d5311ba3d225b1c29d196d2a36669829b1a6900e60538039017501e667482d705b6336a01ccc231aa625b466b80391b0a2ff45b18be319fe34ec03c8a8d1a3205bc0c08cfb09ae177c69c82d71b7133ee23c84b3095e3d0c6c68cfb27a2025268cc0791846354c4b68cd7007233fc6c08d4e951b34ec1a78345087a308c6a9896d11b222fc9158cd700722d8c5f18cff062e0c54a3a8d391b7212cc94c8d4f1a3a208c3b7c2c107c501e661188d92456335c01c8b6317c634ec18b8315103201e43a8876f198e2a341848307081a0f8c16091eb1ad12a3668c80391846354c4b680790ea2331c66b876f19fe4a7c69d8a8d1a5e132c9fd84b32816363268cc0391846354c4b6807916c6206467f929f11ae242446c922b19ae2f8c69d8345062e0c5468c83e3081a48641848a8d09963b0c9404d198072308c6a9896d00f21d446638cff253e236445f8cd716c62f8c69d82c10d8635bc6d98d311a322a3494c4d6f894a0224265855d094611246ac4a8d9b660b5c698407996c6206466b803917fa2f8c67f86af014e34ec46c8d53245622fc4b6929f1ade01e45468d2f27f636062598d7c9a5f36b416b8d2e951b34ec67f8be316c62ff401c881911b2335c45f8d5312da4a7c6b787690ef612942ae85e10302072e281858c80f3215c0448309152202fc02f9233151a01e42f08b6f039630b26b7cdb31a620b5c94c8be70582346266bc03917fa33fc05386a319ae1d346c48c991b1606d46118d5312da4a7c6b74cd79b022f8c6c2809311ae24245fe8cff014e34ec2ef841d19ad353e26b93fb0bbe36ba01ccd3b0e8e360469d80a717fa1c845b1803902de361c3518d8b0ae21d143a38d851a9e3e0c6928d5922fa33726c5c34f06a6133464c871b108206fa6c3cd3b0e6635f2615c855115900e669d87331afa34ec3a2872117fa1a8c01c84ad096212bc38d88411b623e0c6c340398d4634ec3a287211b0a2ff467f80a7185617546c484cd19321c6c0c888412aee11245bb80391b61362605380ba99af07440c880bb19334a1c6d14c2b8d4634ec3a2872117fa36ac7c19574984736145f18092983f497ca3a4a8d874a1da43bd8317062a2a3460f8a91184630cc5f380bf01761e343e983d500be1ffc613923313b201e402491ef16de14148f68c2a97fb2d8c5f18cff014e34ec1678c9917fa1fbc4118cd70bbe51d4496922b252e25c46c58d89199d362e69d8cff17c60b3c66b941128e9335e5b18bfd104620643f78c9917c633fc0538cd71b5e175404988d71aa645744b68d898af211e49fd4bfd86a22d8c69d834f05ce0b3c0538345062e0c545fe874b0e9a10f41f182c11b12347466b8d211b6d362669d82cf17c633fc0539475125a354c0498cc097fb2ff46c2c0a719812ff65f1809317fa32645b18d3b059e2f8c18b831511b248ac1848307081a0f8c1608d7304c234326b4cd8904c2344a663c4671ae52ff61a8834f05ce1a8c17284cd17fa34ec32682cf17c633fc663809311b248aca3a8d80998f0d441a782e705ca029c6634c9996c60d4469d834f05ce1a8c39087470e8a32646a783511a760d3c17386a30e421d1c6c082e5099a2ff65fe95769a9f1de43b48db71b5620642528e4f0db60b043134bfd86a20d3c3bd835317f9326669d874506a20d3c17382e517c6029c663809319322362663ccd116ee331a64ccd3b0e8a35cc1a8834f05ce0b940538b77198e2d8c1a8834f05ca0b9c5bb8c99062a329c0dd8d0c993333fc5f18d3b06a22d8c1a782e505ce2ddc45f85d50e8e0b3c1d284650126235c8ae86af061a34a464c90e909061a8434f85750af21e2c3ff89d909da2592690c745247d33d6979830299e705440c54b63869e0d1421b80a716c60b1c6a58cf319ea02ea674cce905aa34da67ac449058e4ee405f4cf3814e02ec6538d3b19fe105c18c8317062a012c9dc8a9d15720ebc56f86d50d9e08ec56b827b0e8a35ca5b1cb631a952ff631c92d917e12d8e69d80a719fe2f8c1a78345086e0c6418b83150636105c5f4920d14b602fc05d805f006e01e40248b63031e162c29e8bfc9843308414d82b11a4130861a8834f068a0d4c65b829919792f8e0538cc1171f34ec14d8d2483770b0430e8f0a814f349467f9583015e55ec053816b030605f46ac8cdd19e635a467684af00ba4a4a053c1bb1a760d3cac180a7015e0d1421b8351069e0b946868d4b19ba0b0c14c841717c506ee69d9583014e))))) (q (q (q (ReplayFast.packedGroup 6 0x22fc4b68bfd096a135c03c85d920d901e62328d131a5201e4a344fb185aa56048a9451f8b52102408988510ee6147a627c5d30bae3ef2614cc4f051230a27d7cfb12bd23ebaafcd5f9203e0aa473a55f9853a0ad473444a18466088c3d1831512961284af895f78fda20e2afac3f908790e4e14483ed072557ce1fe885091270ff4449843cabdf012caf753e9a7d23fdaab5cef7140a40d29b2d365136d324eab58c92a4af010492b53e9a01e0a747f744a189424fa2af8c49f093200da7f9cff3192557be13895dcabdb123c25086e2abd7122424d86e2a47747c4aef923b0b61495e8c5925701d54fc624893f084d70dcc120826aabd316fc2dd8facabcf3efc2e490a4abcb12a436d522f8b8248baaf1c1ff0ef957862dd8a04abbf121c24585b0a2df422c84185c720fd19b6152916e81db0de4076866ca93b01bc262949cabbb07f411c55dbaaa242a2aecd4eb08ba131421f4cf98f5e1ec44564c8d8c3a1a4a645cc8b19f2421a645c7fb0ff242d2644c3cd0c89321e30095db2bb119b619c876701ad19666468659190e19b464446598cba19646454c8d8ca6198c3338c8cabb719a43308a44abb3291c5a386651665575eaea906b0e4a4182aeac73f0e4e42b2ae9c697084d1d6e4eb875aaba300f427a9306ab9f155c4f741cf832a3ba40e755cd8d8a20aaae5c70d05cd572635584a2966b06742a684b50baa237c4b68985014a2cd49fd4b918aa22e449a555c7961e4c7aae2c7c51c321e4c36d4a05896a28149ab55c392424b6c16b801525a557060ce92d4a5774aec5a9851709c6056aadfc7e3109956f63a894fea2b70224266915aa26744cc04952c3908a10142d849c98f0e4b2c96189c8a9ff53fc91c88110c361232a7fc6df0dc2186c30a94feab7700fc03a55b98c1242ca356c7630d5956de81a838d1eed56d67ff8f5d071a3fbaad9cc47074e3172a78c7770ee215ba925c3810f9541669258f568bfb1d8c3b88628840700d410187770ee217f4a784f95833a06547ca50178cfe3a724f2c6e71b3926de80b8e0e8a3b2d4c01b8459022a147241bc6f10e9320dc3a489b713c93e5e8458f97071a4162ad8c66b2b5f083480655ad86aa0d1c13f42df83420b5416f493d82962602360c80b0d82207449e5579a6b255e2acbc0c50aa200f4acb502585c6368a16fcfdd05be0a2a72cd393011d30de3e987ff226e0e52214c3771f4d109618a837706bd0cfe214833f08492e8e1dc83b1186d272e0f98436884310844e592ca87d30fa41f38ba29927409472c4c3d87520edc1d98c3c991f318c6478c9318c956ae0bc80bcab5301aca5c80beab4f019403e55a3ab46569612f82652019568e70282611bc5318e4188c62aaeb2194aba4db3855a36ca034c27300d1443e39f910e9c9b022c726440f807a103aa32c1c528c93fae2ea8fea92b70f9c4ad4ce589823392a07c297281d363630c8d8c9e170e047854cdf8092337a908c4a924214a8e2b292a2a97b06bca5e546d80c251b2ad0c7972659341601c8d049b37329c6cd4bf1898a2fc222bc4c908ad0e3e188838e848b49c4122508f810a423a9e0c4bd278123e6a3d88f8a5c7014497152b1803a4ac286ac29d21a9567e3f184a2ab3b30b4a278c7eab3724ac18355998ba24d32acbc4f51f4623c49834fa38b9a3e8aacac4bf010223744a1800f24d152d639294b4a5db01949764b858d2e12f45c2559388ca41f224bc001000a125a6b4cd6923d5502e4b6940b12d5559e30a95669b1b07fc31f8d8c98471cb46115591961e0b92ac7c717161e26829a9c69726a5563616d923eab17125436d53cf8e864f3a96ac4c125a93fce15a8ff2ab13562486090c90e8641a2ac4d58920ce1cd483655898e7a1ce4862558780860242ac1cf6920ca068476f5443a88608e28d8c70d080e213a7fec79b236218a27facff51ff955fe3b08db728e55456a8a88faaafb3a2427a8e44992b324c6478c6799263252631cc67191e324c6314c6790c221a442d8c66992b21d464a4c9390f621946494c6390c221646314c9390e2324aabac85910c631723bdc3530ef61462a8ac2bb2a2955ce47d8e752ad70abc72e54cb89764ffe9ff80a299eb0b5467a93c6a7eb17149fa4cb99972462aa63c199147e33849634979a36e462a4b7c19d0b7615342ba89791302457446e890d12de02940e882f9277546a615a82d523515236000800b250951fe4b593faa8233a7c4828903281723d446e8eaca80f0b5c14d88fd083a253a9e8d22b06114c060a58968a5c31a5c3939456a5b31e5c3e552cf8bb2135a94cc1b50b613ed62f28fb4a52315942b3849d099221043a687030dbe1c5c40892e0a50f175439f93fb12da4a5c90f948ca4230b14906c8190e0547b62d39386a12b1ccc25984d6a03b12949804f8380be48422fdc24d0bf6191a7a5c19525b93c2e45386810f8d3b0e438947e9b730c94989826a8edb1a0470c47618ec21db26dbc77b0ed213f26d8c4f5210136be6d78db118b621a46414db3856e0a8480e4db190ce21fc6344daf90f621e44308c5e9b570144198823c9b1b1a942ff41118aba04447a5895c9b17012c948807c80c7012c11c837728e6018ca3e4d89894a205c3814d8782e202f26c2c2b1012136062eb94ca821f139408780d69adf1e5c3e4492788da384247ec29b0125052e47e89270295) (ReplayFast.packedGroup 6 0x1e64a16414f829e0e6a5c7c79906f60cea08ac11526e52e364ca893a96c71e5c4174b5bab7e473c3704a8d89661cbc5754a3385324cd24f1c0fb0662062a4efc58309f9266e2c084fc92d3021434e84b912d1255e0629294905b0b7402182a10e151f562a685bb220d1de6420851a8ed33acc18dc0c52ba10c6618d854d1b2507666318c9518d5016e18c87691a8e255c6a2805b052a1de46858d1f05520a9c65d905b009e076434194f68ed30c6435795fa8633016c3b486af194e20b43b486af194e0c6468a47698632016c3b482af053a34223b4c31900b61f5468d431980b6266c18c86af012e329c665829b1a550c6602d8319011a277a18cc99b0ed2016c14a8351069e0d1418c8353062a28cc34189e3047928ce02d829506a20d3c1a2831906a60c5411a89e3809e2d8c669476980b60a541a88345050a1da24cdc20512ae016c14a804b29ee09ec4f18db5053a0ad44cd8cd093c7255c3578ca71b2d255e02d8b8f12ad277e15a8a8c92af19341a8834f068a0d4c3bc956f12ae32dc4cdc05b052a0d441a28d2b1a1200e43b480b50509255e6cd805b052a0d441a2829d1976342c3b48fb105091de602d87790d5e329c6a0882d852e34aa3bcc05b0ef2351c3eac2971a691de602d82a3055e347a3b4c7790ed20c543118236888f33041548d24888b132c2f181ad25150fa62df8b38861b090c6dc41d9809e0afc9db413b85b613049ff405b80b6358203cc6cf10b22b7a02dc05b04ae01e43908ca70d5e1d543a994c1027607648f58bfc83b311cc6578c9f19360b6c222959a827709ec6be8857007202cc05a8cc1194e0c3469d958711b223442d9922b12fe537c4538cdc80b701e4390813b1a7607646b08ca70d5e1d5442b83e91afa00e40598ca706a20d3c18682ed088e3374004c4b30d2e267c4ba87ab1352105446e82db19ca455c0528309280a0fac004859300b61f544f14447994e0c34a6e94df0c02111c694882d1fa22364468922b12fe22fc4538cd9281e336a453c4b30d2e1eac46e82db19ca455c0528309280a1f441f580090b26016c4f1482d994e1abc18a8cb305b632d4aa782c917bd111e025947a888b329c9788c9c884717cc4cd89910c210fa68828d60867f328c12f8d0c860b106418441d99ac234ec03c8721007207640ba8cec83b333b401c8351069e0d141a981d9060a05cc6aa8d51197a1734049922521290c160b8803883b300e40ec8171194e36b466a84270d3234da0ecc7750ed2329c35783a5105a00e418b831503b205c466791330c02347416681e917d107666538697084e00e40b88cc0827701e43908bab10ae07646a48d41007204ec82d817b0866350c82d8ca70d2e00e40e28c97061a05dc0b08173197633c467585511fa227b40208bfb11a248f4a4187890fa6111c2228a330b0a255c19f413b80f207646a08ca70d5e1d4c3268bab0eea1da41d28423060a350c41687fd02750c166a08ca70d5e00e40f2c179059507665d580790e421dd43b483151ac200e465386af0ea619341f483a5060a081421182cd02f205c44168cc702762ebc3fe88a711560794677832117662ec42a28b5a8277331c0ec813b177d108e18b831517322e5c1d383af1736076409d43059afa329c01c869713be108c66083a50d5e1dd43b48179105a331c182892d243e515c35e8d170c0232c24efcca7012623642d9922b0d7e2eb418543e987d2271e6be842385ae34921f4cd4b138e00e40e2885706a20d3c21982e7062e0c545d28b9507d22e841b183e108462ea44ac878d23de0c924e3cca70d5e00e41a8834f040a352c0bb82e705922e52450c09b017d226602e84bb05b64ffa0ecc8a711322efa09dc3a510ae0d3c1a28317062a225c45088ab086e2f745dd8bb517b62f4496589c703b2277c09d8b8c975f0c5c18a8baf075e2eda663c317062a4a345d6c317062a0eac1da8bac975701e43ba8351069e0d1442787550d5e329c6d08d411b4a0b9c69582d717562e5468a82c10872331c83f4bab80f21c841a8834f05ae503c1738b951756458c367892b1752217c1824cc788322e9203cd3791a0a339c03c8d33198e34146a04d33aaf634fa682cce72af601e43908d33013a34143578ca71b2e360c91091bd00ba532a682c09d2af6011c18c83151b3602d401c8d051b06488402e84bb1d4e4e449ff88e504ae48ac11a810128a94e4604e8d972442345413093fe9a675614673c079272234cc6738ce29a6734ec6608d331ac20b5465384b50d3246a40028001051a57fe89a937a9a6734ac03c84711a654de603c9378abfb3a9c9798e1eab0f561c68655fb994e3502af4c92d2b032484874556f8d5e55a66538d60a37b1abc6538319062a095c1308d15009646f411a539180f2344c9bcd3791ac1353e32e8b329963013ca3d40798e96366c03c874f1a9e35849c8956908e632c42ec8c9b140a32729c8c0b100710c6e18b831b0a9615449c88cf69a9f02e45bb8bfd994655bc6b040798e96366c390807917fa344e0598d4e97fb012c13d947b0c024ccc69d8d1324422ff416a8d24a443338c16a8d2a9a27356466e8d251d4e48848a340798e9601e40578d131f6334a46a04d13a666366c6898d29816a00e2689cd831a2a344c6954079a6661d2c3a7872100f23582689cfb119c501e66608d9b007202cc04988d91aa6)) (q (ReplayFast.packedGroup 6 0x18b424d84911ca65804b01862104565814b03862d2a16113422591991a920f8cae84d4983d23522b02d6032c02394c363862d09361244224905f2c0a581e38f864d274a11249b2865d04ee2d445aa885f10ba2b6c58f81f32be9581611586210d8e1b2c226844b08924664816950b05320a6c83e8e8507c605dc6a456039ca61b2c31684492c0a401482f96032059574632e84672ba241faa89d5131cfe39d41558e5cac0b394c365862d08ce4184803902f2c070a5ca8556018c9a1d5aafdcd4314fd57a6a818a48aba32d441db8adaab9319cc59f559b889a00d401086e52b0f1e5431355858cce2cfaab8c6530cbe2902317c449089a190c6ae8d771afe18bc3948b3caa9f0a2437a9038a3af126c24491d70f8e1e5436d553f89361224226802f092236543ed91c6a9e753cc5a0550b94de19745335503946a21c452354f3967e21c456954efa74a46bca1494eb8fb65062a65ca45041a2aba627cc4f214a177c7df4cb5996a53069f68b4b168e21c456b5483a906382aa3ed47d163e2c8c4368b1aa92711947035483889242942349098a8fb51f45a5887916a151f6439886f168d51be8c79457aa7e381aa2ac7db287b50645a68865168d50b6552886b15695066a0c886910f62d52a0fd41f10d221d45ac541f969a217c5a5541995c6218456d540b80e628429f6d3ed15be21b456d53ed90f621d45a853cb90f62c7a8d5d1ab0fb64f129d2c44926274c4c8514e71853239c29cdc8f5124253ca9c8c38d02914de61be95f4a6e7211c9e253158a8214a45845133893244ca989c465215d4bc69538e9ea597092432552a58f4a0cf294cc58301ea13fa94acb2f148219bc59943b187620ea41d58a728763296c1d88adea51b4a3452d83ad15394a361d483a714a549063d9835906ba1ec492052798baa34aa916c465214548965748af9240b112c22485450a5627f49c28ae4a37b132c04485672b9146a6095806c845f087c1178036a2cf0d2c902514d8116158cab851358aa23e8a899c0330796056a88dc5d32a05028625b805d033a028493b8e9ea20b03e42c650f19ca61b9264ecc9d12d943563a0906c9fe722745d24fb18aca4f12785c5672789398e025861d1cc6554460dc4771c11305660a8c1b182621846074ea7a0d639be6038efa9cc7012c30e95da9c03422c158906c9837219c43c8c1a982b305460b8863181936d65fb8b9906022fca6d6c3550c8e2c3a6d2c45d09c6496a6d0c0fb274a50a25e1c941178603ea063c0c70cc6199c5a24d97897e153486a413b8e4e0ad409d82db0002459a6aac7db0f26221c4134d518b1643e26a4c37d2431351e1fc8d4583da49ea004c7270012537a605c7950c452dae5b585390a8a302a6a1ca9510e22a4a444c88905d50186045806128f935062b484cb253134fe15490f1283d041e08581070b692e861bf83f917420d7c08585b491e71e341048325262623ca5c6c325171a446a69cc09b05910f3e1ba83cf086d23ce1778e008c671e54785460d86d617cc121820d0f1e0c9449a893b1332265448d86310c66183413382410d2e12e417d88f327961afa69bc4b127d933d6257805d19e90d9e938846280cf019c056432786ce0c9a44bc3d5112d34d61c087c89a6707b48a64897912e480a59ac8390c3e331a4c5c375079e10e2128c7b304a20d7a375c71704a21c6a2fdc5fb0c8e113401b46e98a9a12d404085d5166a4d1c37586e9014a262c2cc4d2b896a502c26b4d298d461d2c38b4d1fa16a56e48044d1b8ea2201436d4d17882e50623aec2b505aa46a434c800500020a3489a93c68c270ab414b8e688c1f183c3ae86129927419c16a9034980f0b5416d9038938b301c7f98e6f138a398a603cff31925300e6018c069a2b50f49dd4d0b8d4612942668c6d10720e7c8ad4d098926456a682c1f5292533c6271845c99df1734675c4b52a1531f663d8c7d10e23162673d33f24a9336e2e08cd491631c1c4584cd98962171c66ad39f244a4d5a669c4331f6933463a59320990b26b4494494391ba1a5c4a1800f22ad320e16a916a88b71ed43d9845a983b1cfc6534c19990632144388c5e980b20643a8848c98073064602885918053066432885f1831301e60e8c0710e2306a249c55f093e124cab34ccf8aba1784088858c998f0dd41be823a997b32cc16295ea997732cc16095ea996f1e7427e4cb5950e01f2659c80d103e20e22b9c54d0fee15ca658d5e9060d32be3cf8338977f0a5c5df4ca38fba49e22d3c5a72735090612082f504cd327e20c82ab06111bfe41989290dfe120c31685950a1253aa64ed29712c24c542bc4c9b8d2e12d415482dd0e16001400095ff25a126a615a9149133e26a446e8f3722ae00049cf4c978b764f0a64ac59918d70b3c418871a97fb0abc82d4949929251422d2c4e30b4a15ba5efc37d048e09fa5eec77d01aa536a5edc50f08c5190604380470a3901be037864108bd2efe16b93e297771d4491640a7814e503a5dbc2db0e7e267c4d485b3001225d420a897119ca0c2443593ac8213042409c498d8d320a9c4c64bb5853634e49d54bb3901a1df25d7c6a30bd617c45d6c4c90e9a4a925d5c08129dd2ea6443931e974b0e043e34ba1880a51ba48fc78d076a0c921bdc37b0f32247ca144b9b8f2e2a1a5cbc5670b552e561ef91ae87a722341e984388737) (q (ReplayFast.packedGroup 6 0x28ac6a78a4914ce21d443b8a45147a1d2c7418c069a9f4e94a92862f029e28d471887af14561e4c7538a4510d20be45258d3b1a9d3a9e9d295250c5e053c51a8e310f5e00d4010805b0d9e1b1c3728cb3144e0dec44483b3145938c65158a3500521244af48a4710fa219443d8a3d14962914895874b180f02b421449c78f5e126c244844d005e12443f08d951c6101e656d941915c601e456b467990e221945ac86cf1699053e3179525274a053c33c8a7f138e1dacafd49c7a74a271c54b87b109361244659834f00b60bac548871910f619fc54949c790d221945488687152519e60a7862f2a4a4e9424d84910cf23a9c60387af0d0e32cc38d89c71a75301e22684492832301c56b8ae300b61d2c7338cb315a61bd46bf4ea78d5e1ec467ad5691965301ea0c8cf510ca2d1c02d86cf1966301c5374cf5969a016c3678cb314ea301e1788d3c8cf318bca9293a50052124433c876b085202b418b83c916a221f44328b231d062d621e4d3a52c0e21c442f8e8316a90c5e9d28adf15b621644378ae31d062b320a7c62f2a4a4e940a783c9062e026c7f9476b8936122434386850db510a67538429180e0b7480f44299daa0b5c76f4317a74a5494317814f079211340148491089210a418b840313621f841ac84012b5a20e405680b50f2650643b5960915ae29fc571874b1cce3a9c37a8ad28ed7112482d907d204e22247d9907f1dca107467a4429829e10a49d295250c5e0f243b5809b03ae54fc82d88891f66107452d553fa51a582455c4a9b870a453a3b5c42900521244056809b1a4a1dac444928d15720ecc54d4889a0b6409c14b8ffe8ed7296c5378a4f14ae21ec9468a6d20b63b943a58c0687931264014849100660b1ca898d251fe6296c537842910fa219443d8a6114ea100c8958a5702b602b494695b520b6409c7728c831cfd053ea92876b0c3a09e41e4827b0052124405c814f01590f2624d8489006a0084161877f079208f23b5d52504f209cc13d861d274a113401a802100521244224953f11120b0c4a28097047a192c3cf833902fe05c462791af017a1dac3ed80ad255217b45308b13150a2aecaa78b26911309ec444560bac12416c20e8fb2ac13106420d8faaaa7f09ec30e849b09121dfc444c0b9017e00a4248916c8c5f549424d84990912112c317837d11123fcca9f8439295a10ec1ac834f07fa0fdcab887ed22c2582413d877f0171582616380b52b5954fea92862f11120f547f9467989361224248874b0e3219e436d4ff38936122437086832bd52226317837d11120f6421c4d258936122434386850dbd22261a783590cb732cc901462faa4a113401a802108923fcc32d888900b61d2c36786c7144e290411c8e73145a083c7fb8d11196610e41aa864b0c5d22264448a4b1fe64e9452288611f3e291a444c65b1fe600843d883fd087232cc1eb8d3b1a4a53dc6868297144d196e7f99525274a0d341a28347070232cc523843b0cb629144308a4b2a7e1a4a32dc74b1112292c431865a9fe754949d28a492c121d2cb058a4710b221bc5258a3d07fa214c2cf8a391fe60dfc29989f2ac1754949d296090e96126c244867b0d020e0452186e307aa10e4a5691c50c5e28ac52586f520d558265248a4510da216c4398a47149628f41c081f31125581e4388877163d5816507887113f5580e3868756aba30a6481a55c983e610f2ab8c0290922077c056552588ce39be85484492a49352654a8a9710b22a4a504c4071c41196e0f98a3c8c5f290c014849107f20ff41fd8a2b14964fc405686f51cdd119e326865b0c5e282423386cf0d8e55c43338d48aae3113401a802108922cfc5998a6f0c863a743848a4704722a4c10582ef1fed475e3838642a2ff0d248bf51ab889a11245698e9d14693526363805b274a11342248b290f66190c323870719660d241aa8b3b0872219456844679412352423386738cd619cc59944678c5e1124326844d0cb628246a495c90c861c2436591ab152629bc177905f08ce41828d5c6731a932824317865b0c9a4e946a48b3f29e62d04521885910de0df45a18b131fe707cc90c4d49889a11246a486429c2f11342248b291d3a29026a4c44d08923a743838a47149221645254a098c9a11342248a090c8e0d243e64a679492217c5254a098c9a26ec3d7862f00b6196c01a80211556282436786c723421e4c659823914ce290c7f982091a922b4a504c64d0cb64e945a08a091686217c70b8ad29413196c5a0862f0c9a126c2448a0915a618cc44b86e294134e94225844910ee2c4c5e2871514122bbc2938b051b5b167c28b465f967e1984594462fa74a197c31747418936113424884491b5918be9d2864d0c5e196c2268449167a3a74323835106920d548eb8c8723562b5c21e8439196607cca3e465ba74a196c32fc7430e82418232dd3a50cbe55c432d87b9168d18be24d849118da18ba32dc64d23ae57441c08ad70cb628d2ab8c65f0c9a126c24495c50cbe46ac328864f168d46ae20693a52ae246aaae8c38523ad46ae326844b168e5304599874328321b5469d8d3d235555c63dc93a49a9f1f6c41c491f86c6247a32fc65f2ae2194e3298d4eaae3516432f95709a930ecc7ff465f8d963524326959b0cbe5742b00c0df1e4557469d287b9148d542e82f902d05363a126a4c6c70d96) (ReplayFast.packedGroup 6 0xaac14c8fee87df00d40108aa6868303fc209826b14b6119cae8908484d7026c13582c682070fbc4ca8103068509ae07f834115be254c04d814f08ce1abc9d28029092208141188ad10c1e265c48e863114fe264456d886f04d62b3403880bf277e02e24c8c49b068212244a982310db626ec33d89908c63119c10286af01fe254c1188ad10c1e263c4cc849b0682122436d814f0d822b4c31886e70eae26464a98231029e095c8fd868e8d83113422487091b390d064a9841301fe053c23386af274a113422486d50d9e2b4456b82f70e620d0453f82050c1e263c4cc863115a6448436049538136053c12b8035004246fc0a78257274a126c24480350042254c11d87830d965714a60495381360b1a45dc9fb0c5e01f40398e0690430834ada4341a74a126c226802f09220c54a1494c128321b54a7787b123c909be83f955d1ee109a6137834104d11b068fd80788cf3548c104820b155118be56f93a508961124a608ad71c5221cc42d8ad3159a2b8c2298dad15911436232905e81ff03fc209c44906bb417c19dc46520c103fe1ae840d029e095c9d2844d0042112c01482f50832107417d83010c5e03fc7d986c10a1a104c30e861b1f36466412f8ddb196a186c30e802100521b2c03e83e306f203cc19d441399fe126c24486db197a32ec3a58fa11ca23e6c2098fc68a1b107467f84191f66507c33c874b1c623f1c3408cbd19763e847288f9b0827208492a40ff8c5e053c18082fb06ba119c35793a50a1a507c33c8e310cf61a0407f841316b221ac591441390ee217c59340ff83c2095c0108029089203fc0f78a1100fa01cca2b40ff88260dac12b80210052217c5a18b3b144607bc3d682430f1217cc509807d0c1601cc07f8991194222ea286c14f06020d749d2850d169621dc306c1eb16351436418862f029e0c049d2841906ba119c4cd867b0d02143443b8b41166e18348fd8ab28a1b0d744a9862f029e0d744cd86810cf64e9420982f506d6119c357844b089207ac5428b13162246c43d682430f1217cc3e787e70c162aec4c78311133224fc4628eed01fa14349478afe93374e94348895303d6581a4a9c1eb16451a4643b887d16a118be9d2814f05ea0d74206862f0d2257ecb0194c09263581c5a8887d16451a4631793a5083a119c7e18419210a053c17d82f506ba26ec38a83dd10ee1a4238ac49b0912113437086db0582561a348c9bb178a1a44b018a768d2326ec38a8467004200cc07d8f3f03d62ba406f8a028c5f119c9d28419210a053c18082fb06ba0084019941f0cf238c44dd83dd10be2ad438a8bc501f62bf48ef8a1287bb29cc55986cb058256bc59b435d88ce4e941ae8d771ae6419c659841921090d760a793a512a618bc18a879f06ba0f7441c87db0fc21a4417d905b07522afc4328ac48d231034a0c867914de1b3c5a3467990ca19e453a43dd9a7a10646a6435d862a103412b849107ba32cc3d9835906ba1ec469e8d2905f60b9c498462f92a6053c348862e8d8334f420e8d02867f0cfc6598d3d194a097c68846918d5e33d412b87b30d2118be0a782570f06254c9d2849b0912113401784910d82266c6a688ff20b6365420e8fb313e604bc27f862f1b6207bc91249f3804200a403e499b829e095c3c18953274a126c244844d005e1244b0484191a7a3fdc6ca90630896173c4cd8cb70042112c019844901f64e140f38b1f244a271e2928afe9337418c27f899b1e5d254e0a78257274a126c244844d0042112c017849100661ebc3c9914f23f63a841a287831966365427e80fb12a610648318f2f1fee266e27a8321153d254e12b8021005201f447f433f867e34ea47fd05b1bfe097c7ff4783806a008430e823a8d8334ec20c8d4a8c5f3cd46768cb2829f28240a787930f5e266c24d8489089a0084225802f092200cc8a791fb1d420d141c289f31966365451689c709fa28bc51b80fb074e068e06f8f34829f28240a79525089a112451581a3264e448434441a3a74a1abc2339525133628ac31794191a4a2824367844d029e11243a58d9d0f062cfc02d86c11966353c2298b0914de2ccc22581a311fe254c8f7860f1b324a3c1028ab106963e9a360c4490f6a35742298b0883474e9435784672a4a266c515862f2832349450486cf089a053c224874b1b3a1e0c5aa886b163e291c1f58247167e016c24c8489089600bc24886c1196617c42f48d4f038a163c2298b09251e168407e8357143e0bb404e81a28f07112c4328b3b14ea2d0c3c185f30c16265c4618d990a8e2ad4509853b13862bf2692c49b09121b7c33c8b469457266c504862f274a1b1ca1e8a092a4a1abc22587b10fb655a48b0499b8c5e549451a899b1a4a2b6c22584490a8e27ec9c28ea6933718bc51a8a09274a1b3c56b899b153650624cdc62f141228d43678ad7029e4e94203931f13362a6c56d499b889621e4566859f15921494563879d133528260a7862f2a4a4e945158ff30ed653043a58a0915b601e456f944f10de2b342cf8ea78a5e2b22504d3a50c5e5494515876b27da3fcc50486791c632d5442f8b509413053c5159525274a18bc3b594c10e9628226a7c44920be106483e4a2b829e18bca9293a5146a2924af48a6710ea21dc5228a3d0e9646c4a2787630b3e2a1c51c853113e5053e3179525274a00a4248814f146a)))) (q (q (ReplayFast.packedGroup 6 0x46c42fe868e878707a403c80ff06e610ec0148491078602b41fd843d07ae040c53783dd07b229ca1eed3a510de21645308a750b4617ba1ebc34d00b6126c24c803500420f041eb88970fda2cd416443c383d202ea1b9c1e9070257d407f867b00f2224c9f8875485db5454ab9426b889a11248eb40ffa40601e4014849101fe07a41ea83d907a25624176837d087a57d43ac826a85db01e4ac482ed24260dcc1bd83c3144e1aec52043c38cf23fdc7f7829d14ca56c4529437b94922cdcad88ab286e723ec834900f04c22912194cb2f0d762d2a17bcc8725290bb62268035004204f43118333046909ae1fd8741180e2a420f9c0790eb1053e05a9364820757e447d40ff83d23f0c20693a50786177403c90c1274a42a481a8699010a112484e8499088200cc257873b09ae25b44b98961121a07440c8815b1eee4c2c2a88e8d030642ca03cd3a509361224233814f04ae104c03c81031aee35cc0f980ff07f209ac65981e9087a0e041ba83d50dc2484c386900d206a0a5c1bd83dc84d7480c03c40ff80f209ac21d8467020635cc6bb8cb31f8607cc20980ff029e095c9d2849b089a00d401080290922112485485df05da02b41fd843d06920dd432387190e3e225c11a83732bd647342d195f285db3f0c77b80bb192605ac04f8f7684d707a403c41f3820607cc20993a508ce430c398903505ae1d5c54841f388ce040c6b98d7700f2104c0a7849b09120fe417482e7069245fc21e8cb30166383cad282c10eae1b82081c1030e960bb417482ed065209ac081874b00f24e942148a95152621644378a97150a0ff4a50859f15060bdc0f9843c85ef0dfc29989f685db0bb403c83c305ed0cfe1fc84d12be90bde17680790652126c244810300b61d2c13581e9274a053c209846905ee126c24c844b0052124419f843d069a0d248b082e70fda3a0c05644698e96095c010802906820ff490c834906fe0b9c44b8373189e01f41f7c183017d0dce54282ef14c10d061a08373164e2164591437390c621bc5ac434196a22d5442e8b1e83e70ba42148a95152621bc0f98a8485db0ca413581030e9601e49d2843b05da0dd421c94ad07fa55c42148d4885db01e4194810300b60d04176833f89361264225835907fa0fdc3f6916085db0cfc08183410d96053c12b878300f245fc3a58413004200a421c82ed06fe01f421488ff06e60aac527433f820601e48bf843b0e960cfa1bdca6f10b229d21b9c4492a8240121a0c14f04ae040c3a5844d089201e48bf864b04d61a3a19fd4ab2ae10ca613581030e96016c03c814f04ae113422486cf0d8e0fbc73986791a2232cc8bf864b0d1d0c5ea448fee84d7040c3a5805b00f2104c0a78257006a1ebc1c0863304d61b3c65983ef06f610eca5686792ae23ffc7f784290532293a135c10300f218cc24d84890dc64e2403c8381029e095c01080350206016c3d7826b107253ec3cc86330e9612640198317087252b41fd83f72ae2056c2148a8914ee208453d4317820601e4319849b09120bde1ea86e284d7040c03c863309361224371849905ee0f0444b87ec820701e424d848902061b6c30d8d3504d50bde1c0849b0932471466b843884d7040c24d84890dc201e41ea93a528fa07cc21d410380f2053c12b810307de0c5c135834d068a196a135c0791ce6104c0a782f714da2abc177820915223434688826a85ef4e9417e82f714de293c43c95f503e6298218bc49b0912040c36f814f04ae0fbc03c8413004200a42488449070238a419482fd05ee0c5c5278b0f295a34cc03e833e865301e41c087af1ce6104c0a78a6d155e0bbc1048a911a1a09aa18bc07907021ebc209814f274a0bf417b8731149e35f4135ccb32959040e03c8f9f00f20f5c8bf814f04ae1b548dc84670d5e4e9424d8489089a00d4010802f0922112434581030c964b9c1fc94ad13160d141b08cc71b2a0c5c1358b3b165e2184599426b889608343c7860f2012265c461832901b213d4280826a862f2abc5588861156909ae57c8af710c22bf2081c14f04ae1b548dc807907ae104c24d8489089a00840178491006611241fe87db2242262c21c8783068a0dfc6ca90f901f609ac17b8b2f155e28340818af684d7008401980fb151229dc4fb8a8102070834b004079882603fc0a78257274a09ac1a0863108d201e43d8810315ae530417b873119661b5453f94b71af9040e0a780ff08d22b6c1b987a9274a0d0403c863108ce1abc36786cb0e962b7c568831710de1e0450b8acd0e2a1b048d8944f15a61f9c2cf82430be62ae4564860b0622040a38ac0290922301c53f44698c6209ac1a082c1074a03fc0a784670e2a1b3c365867b15be2b44569824308d222261ed8a9c88d311241b2878d041a401480384691b711c563d7826b0d5e33d407f863104d60d041608413029e095c24d8489004200a422486db0c3618bc543900500fa097c703463184d60d0416080ff029e119c9d28d771ae640346598631153a083456886cb0e2a5302318c26b07b60d06135841301fe053c12b8467274a296c17782fd14fe2b5c02d83411aee32ccaf58adf2b362b6c42c960315c50d0652d82fd15ae0bbc53f874b04ae0fbc174834104be184c14b80af1be10d0622490051fde401c14d8e5d08d202bc6f2426b882603fc0a7825704d6296c1a083ef1112) (q (ReplayFast.packedGroup 6 0x42cc135865d15a509069d2807919161134120846718164e9403c8241191600d401094592885119e01a80210d021a1ca214241a74a01e41f887ef01fe2b5c439885b159a2b8c1d88ac923f603fc56b80792b1207ce01a80210c5e114c11d867f15a5071e03c93a5038e21d443b9193083a4ca430693a500f2071c645824107b6119c0f99193083a4ca40b982bf10ea00d401088fb0fee40c47448f3d12f6180411d86870eb1119e9d2807923264e9403c9607083a07ac99441f3a74a01e433483f110ee21d43f7844d0892104c0f9941f16362cbc55783b1160e083452284691d3a119a334d00f0fee4022234c67f08cf114c59e43f18892427c3fb90988763112c2248dac83e701e420993a510be21dc3f7844b089223ec3fb9099201251640f98d1f0cf60ec41068a67147a290c2298dad14710ec62258449154a2ad455584531b5a2a820f9c4492132112c5888b3b03e619ec59484531b5a2c0a120d3a510ea01e412083b1082611a41f888fb0d0e1fdc80495b914ca0a8c81843f1882629b459783f10d76119c557446980f2104c2348a4514da2cbc35d820b201d11a603c8413274a23ec3fb900908d20fc435d8679148111a680480790826289c8fd867887634e9443887ef01fe01e4a608a6f11f61fdc81882a3201109069d2807910e203fc12083b12a0629bc17d9192876300d4010846884834e9403c8c8b10ea00d401082411ca608f48e88a6d165e464c1e186bb083a05dc7e24241a74a21c43f780ff00f253045378e310762350c1789192838f03fc03c93a5006a00840e3869110560f7c1f082410cd208f43cd91b328aa2092334c07910560f849d28029092219a44e28a6f10fa219443d8a6114ea29b4895932f264e02b43ce8a5d0a7e27d40f380ba8cd301e441583e1274a05dc3348a6f10fa17c45304669a7d219a481b829720d119a6157865a84831a4403c882b07c200d41ef83a5038e4e9401082351ffa09043348035004208d45168209148119a617d86791fed09065378a53144e29941b7886510f61e1c33c866914ea29b419293271276293c48d82408d23071c3594289a74a2d444328b5900f203fca6088fb14e60e4c1d88d4305e2407c1e182a70512416c561816b224d0ec6203870d1c410e4e5398205274a2d444328b590f620dbc3d480ff2982016c3488b2300f2113401a80210896292411c823505f61e8c31188392332193433a87cf158653cc18883e70762090c13389171232251c49f8959072a0e4c20f95fb03261c347418a208d674e943488b2303d617c232dd01f05463fda323c0790e1a1d52319c0791a7118c63488b230c3f0f6c1a0c61f03d60d0230fc41d09a3106c82d4341ac123eca0e3c1c7068212bc268860f87b650a2268c4af09a214061c285010f91037e06f84531e7114063cb8afb0a021e5c57d844b0892183a268cab300f2104c59b844b0892292410684d117362bec307d3850a462c2a268c44b09a21e5c27e44d1942200840198afb1b425802209c44d082512be03c844d004200a42578e530f2a2924311868116960c04543940b00fa37ea257c03500422cdc8fd8ab304760e142578b231ade2bec26885018a7a2842268c78f06c608149d2844b0892079c5e286870cfe4e145a5960916822c2c5c684530e7a417a257d3a510fe51645a54341838e01e401a802114e60d042578b37047a08e44dd868716960bfc35b9068895f00d40108e5308d347ec11a4341838e29cc03c844d07e20d04209c7950c510fc6a148b8f02fa27121a0c1c7166e29cc03c8ab30413083c268900e838f01e49d280350042112c4158793104a1f841ef83e1082611a411e834110d2071c5978aa9162229944d98ae1138a2904503817d0412141479180df15d9071e43483df07c200d4010879308d208f422483f1154a2abc5298ae111f626cc4e286b313f228b40b581770cf23d747cd90052012401c0e384af1f110fc643483df07c200d4010879308d208f41d283630f1e119c2688a6d14ae26cc513867920123fbc1928699126a1afc4a389a507e245749a544d1841e3fbc14e8ff688cf23ec807820f14d90d0603c882b07be0f8401a80210f2611a411e88250fb629d455a846716761adc1a04469889a188c31486852425119e3c98079104a1f6c41583df156a0f8453a80350f6e4e940108881169a27ac47d89b3252e1b945259519041205ac7ae934b2011104e3c98079104a00d441583e107be1f6c9d280210b6e21fc435942d14ea2d344d986e514960bec1048ff687bb016c4078d5481ff07a407f43d7806a00846bd90691d1e20e4156900f0c3e08f21e1d5f927a641a21b9c3f929f10d06107900e82071ad453240ffa712040c03c93a5093611340148491089203fc21e835507f20ff41fd871b015a10a43258a91152e2a2c376906b0e7a431a07fc43b020603fc03c93a5006a00841c0940307b20d040c18372868327141a08a7286e74e9408183810be251f21a0ca6f10da29b2081c0ff274a07a41b9810308760e941e1818307b20f441eb8349068e0d841be83dd05ce1c342f8834087bb17c432693a5189e298451e8a85154a23cc59143d7a2ce4e9424c844b0922112490c843d06820feca5885ec878707a49c4410383d24e240f483c32bea0df4360807901fe0dcc21d93a5006a0084081940314de0f64539885914ea) (ReplayFast.packedGroup 6 0x112c438886515662d648cc8ac3074e0f7431983e287bb3ffc10783dd14e50ec60e3814302824e942c383b107964f2c58d43cb90fe21f45a343b1a74a050c0e381410b0e09043d8858b01be01e4226844b00b6203c1d8887d15620f2c1078a6f07bb0b340bc960a879709047ff841b074e3e6c55f816319550ec65748b1f0a7e1494501941d15fd0dee20c9066848309045938865163d090643e886b16a9071e0a1814100f24e940e385870f2609041348d55061e486c51e886b14950c3e0a0858702864e9454d830e864b2d344358b1a861f291443f8a3c84d31ebc0a0844d0896203c1a2914e8483071c3c981410b0e037c300814300f24e9412087751a1a209c1f0867884831e4c3d7844d0896203c41c8d550fc250b41068fff074e2aec4358ac4838f037c3008143274a071c55983630f1e1404524837b041a19ac120867b1682090c2f98611132e230c48e83250832099a120ca49041a2d2c1808ff6838f037c0a1814100f24e940e38241274a01e447d87f901be1aec0a181410cd609a469c8a5284d31e242208449041a40147ff891f02f606040b7818312763e6c7918f5d2a1e39744ca891b083a020c06280910c2209a446885f5117109063c4887710ea1124a0f8aaf16360ec418783b5041a160c583900f1a1e40147ff891f15ee136c3f8817b126a24ec4628f9b1236180c20e846d04d1071e0a193a510ee21d40a081c7283e082e58d83b10b06081e583852315ed071e0a193a510ee0504a2c8a3d14ce160c1d88a370a4628e206fc143028203fc03c93a5089a00840198449040e071c1058413166e2aa4520887510ee217c5978b111676399c343858307622ca45e28aed1606281c07d80de84175304af4820b166e21c4599420b8d0604f2103c44d0b0e081ca628209962221f45994207889a112c3d78413162221fc4358b2f07ba2cea0e3c14302824e940e38b3710ee217c5888b3b0b060ec457685231605071e0a1836b01fe01e49d285fd027a104c32694c111f6071c5a88e3115621fe48d88d4311e607ce69c8a6e838f4e9403c8143089a18a43d081a390e214ec57d414381fe01e422681a3028618a420987a10481050e0a080ff15a2050c0e38adf0b0e162c5668ac703e628d44d9820883e703fc56881c715be01e40a188fb00b6068c0a0844d089607cc1f08207101e19e468841f381fe05040e38adf0b162b1c2c38acd0412068c07f81c715be05042c38acd03e62a741068fff00f21e4c41387e11572445c94641f381fe01e49d2879f2852209c56d87db10c62b8a0e3c079028623ec07f86bb14b6068c0a08079038e068c03c9116838f060c16441438346050407f8079274a112456b81c715be530435a909f201e050c51a820d04162a743078a5a828703fc9d2814322ed071e226844b0b0e2b34433887915c62b6c3d88d55101e060c1f08d79088e296a0d1c0350042071c0d183cb03e60f7c1f0823c879700d40e380210346510c1d280ff15a201e447d8207153a1e3c1e58adb0423119c8bb420787be0f6c56f86bb14b5068e07f8141274a084456f81a3040d0f2e5688205089a00d40108449153a08ec7e68e6712762b4c4ca865106cb17cc30841a3842207cc0e381410932122401a8021034616343cb91fb243608ea0d1c449274a03fc1088adf00f207cc47d87f920fa071c0a080210066160c563836513762f1454e89fb01f6068a1b2d3a5006a00840a194e683e703fc0e38ad115be01e49d2844915ae5304439885b0d6a2b34571909f07622b241b291fb03e50d9601a8021158108460a080ff0b0e162c5668535158d082629b8ada838f050407f8079274a11340e382090b0e1e6c4138acd0c461f6c571886710c62b5c3408ada841303fc9d280210052112410494c11ca61e5454388bb1469082607f8adf00f24e94225844911f61fe483e82090d0219d456d8ad310b221bc2298ae30b3e2b32104cadf11f61fe422690850c461e543dc8ada838f08140a0857101fe01e49d2844d074a071c1f083db079608a456f8a9d157228d43c687d306ca0c9446189db10060844104862323021e54120cac70a762b6a104c20915bd084607f93a508922b5c39e862f20bd071e0a080ff00f2071c52d420988ce081e56d886f159a160c29d8ac6838f060c1e1414181fe01e49d280350042071c0a08adf10560f7c1f08207046a08f43cd91b31ca62094a758ad6840f03fc0a08adf00f220ac1f08a5b07be2a747fe820915a1050607f8079274a09040a0813d15a2347c3fb88fb21822b5c3278665235505069d28079048219a41f88c8b01fe05042098ad1028628d4106820b0c19050e343867f15ae2b4c439885b08a62b3457183b1159105069d28079048219a41f88c8b0fde03fc4f8844d0882112456d94c110b223ec57187f708d2399c3418ad315a2114c22884550d761ac45648a5b0a3e0f6c1e59133142e2a7455c8f730422081c0a08143118111a607f93a515b621bc566885915c601e43f794c111f6540c32e8ad10cea11a4569465d8d760834306c88914b511a607f80790896112431684530d1e2b242fe91dc84834e9403c83f119161fbc07f80350042112c1208adb2982216443788fb15c62b343fb84690c1a510c33a8ad308a6167e564859f13ce151c4fd460d84f6520a234d3a500f21fbc07f94c111f61fdc56d885915c6))) (q (ReplayFast.packedGroup 6 0x14840b381031ef20f5c747943921690dbe1b787bb13ba3db21fbc1dd07ed09fe13f820508a914860c185a687ab0f549bb4501941a1ad45034247848e1c620d1c35707f6068a234c34b1f010bde226844908d23a7417b437b88961124280922506f62c7c2909385161117eea658b2e86cb18741b245f58f1a247c9b087fe8be722bc45689cb069e050a0d1c4990896124422494b08067126c22684910892351c93d871b23c500be01780290066068c90940ff806a00846d580ff04790f7622684490c9a19cc32983dd1c2e3a743338a468b4f05f427f459f940a40a229cc4990922104c2d545378d26111c34443db87b605021cec39d0d2505060a08b508a6714f4507452d8896529a295c54713f9149617891a71b31147e22587a113bd14163ed8793229514061bd9225283a14dc4e34467889a11242338642879714041e58b4c8a031bc437a8b3c89b7112c3d284fc896f2bec35a8af6895f1c9473e420d895e083455786b5156512be52486b51489119e24d8021005e00a4248803308921bac2fd871688ab01cc42b844d0892119c35a8b3315520da43268e9d08a9119e2268449155e2d1c1b4864d1d3a119a250c3e7186d0fc68438ff526d6204a1edc205020608941f886b507b511a622a8b4708cf115459e8651165d0fc659e8ad7168e2cbc1f88aae88ab197c327865716651146aeb906886531a14194444188820b6c16b8ed8888311047704447889a1124965444185ba408a20fc5470a622c2220dc34b06b60a121bdd22506f614fc29c8b1e86f7280c1bd8a0e87c3106c4ff83e113f9106e20d83e10a5a2ba220dcaff0a722b921fbc41b07ee2bfc2a28b088837280c507852b13fd104e24c844b0922112428b928f022616c21fbc5330a5a2c7a1f8c6511d850f86293852114050f7632995851c2d0f6e59b8ad116663b0c55443bf88d6425a194c49b091211341df879504521b843114103865229cc0818a6c86530ca435c86b7166d0f4e224946e87971bbc5a143c98dda2a2a1dfc44d2b0d0ec61f9883684230d4c1084393880e572a0a1c3fd02850dee29b920486d7032c8d443658d4e346a1b1c29929750d661fe83d28683110c4b4432589521dfa187c0652bb10c361db8ba2841721a41054105896e51c2076c10501d901a617080688513138c2d3406f898a01ba031c31500c509aea71955a81b7244406d42698b7e555a133c48b25210906398940684230d2ca74420b8e42319a088c5e10221082601e8abc83e712cca9e41e5889a112480b41c783423d5a0d1c3bf0941050e24d849906b20fdcafb41418a5e2c2a07fc44b0f4a141206fcf411e523cbc79d8a051d6101e63ce844b09f901ce07f8079274a113401a8021089605040a180df038e07cc10480730b0e09043d887db03462c7c1e5805b101e46ec0f2823c83474e9403c80ff0282050c06f81c703e6082403985870b1621f429d8ae880e7193410280350042530449888fb0b06082caf4823b24260dac33a94f30486068c5588af916a21e2c3fc8db900e201ccb0281e71141082ea60864d089a11243418e6729e6082c4cb88c303462ac448f8b508417082c4388afb166e17cc3c2861084172ccc5a8878906c9082603c93a5038e03fc104844d0c461e6c108420983e6071c06f8143028203fc03c93a5006a008411d823d04160824108c7592981082643e844d08923a742c383e104122c4c328837b2109082e0f980df006a008411e8143028201e49d2820b07c207960f2960a8417113422480df004207cc01a823b1d3a071c59f8b330be62ac43c7820502862d4448f893b132a194c30841f3838e037c0a1814101fe01e49d28035004207cca6088fb042257a4105826710e21fe4718826b29e609a4a218b330caa4212134c44d1655099e9d281c700f205040a181f3042224c406f861f0725082e10893a50286071c03c814103e624c406f820b06660d02108c079274a071c07f8141028607cca6088fb01be08ac112828910e22ccc35d8a6e8417193403c93a5038e03fc0a0814303e6530447d80df040a113422595e906d6082c1188675072653cc43887f90fe21eb41218e3114de466417d8abf04ce0c441f389171232251c49f8959225a0e5420f95fb03261c341e48a1e841724c401a802128860d020e3c0df00f200d401081c70416539c22687950d02188a105c20b0286050403c93a50422161c6aa832510fe21a45934211838e037c102814300f24e942268035004211248fd823b095e1e5471488750c462a1c59e8aaf141a2914326824306c60ed43c680731b71071e9d294590286095c18781c7283d082e0a193a504d208441059459283d08460a193a504d2037c8fd84af10ea0e941028079089a00d4010844928861e547148623150e19342338a0d155e291459e807306da1e34186420b81be08440a193a504d2071e06f84af10ee21d4105814081bf050406f81c7285206045c741c781be050c0a080ff00f24e940e3887110ca07cca60863116b223ec53986471a860bc432d41f3a74a161c1ef83b0838f037c0a1814100f24e940f981c70b0e0ec63cf91c1048107ce0c183db138a29ba0e3d3a500f203fca6088fb16a21fe47ff8d3917fa29ba06fc0ff00f24e9406f81c70762530447d83dd16a21aec0f943dd838e037c30083b102824e940a189310b061e9c07f8079089a) (q (ReplayFast.packedGroup 6 0xf4e163930e8797106418543c980421a8c2668089094a34248f243c185ba57fc82743bf8ece15ba1d8c80523b1029e16b825f052e029a1bdc983125d0dbe16e9368866f138c272925b19110ca63d0893685ef4f0c23c934e81d7418c27a8f2e81cb03ac00180e485d74c14ae042b98a2a4bb213fd2fd03e509f616a903a84e70ddc115833684a73ae405d424da2fe31da125c021049a094c01b42498042101c1254207910e0baa0f2c0211342567c42841418a161652081c8b1116d02de1da85f480e701cc7fb82b31ffd01ce15c8bfc8043040c010402f838a02fa010c3d3089200840178033aa5e426a017c02f016e008422480731cde1d3c23e875111f600cc84b905f214217249ab896d12d6354c49088dd2b823bbc0578e85176a40b2019c02f00e602dc0108449038a112c28585c50a2e2bfc45285eb0b0600ca014ca052071008601780731cde1d4447d874f0e42215c01080290892050429c85b70492079403e825704fa09d413d82071aae425c82f90050966135c157896d12e225ac6a9921f245625fc92a94df114e3a14106c0af1ddd081e390846520c2401c157820711323bc2103cd6500b61c840148491015e4aa474394cf0159079629c844908964e1403988a5253200ca0a1d1ad296905060178073112a223c225844902822c7c2a19315270a283a0a0c44b08921504297854715fe4e1450140ff8f020dba05bc0b708ca050a05bc0b707a602cc05a814300e605042f2802f0e42008422580290892427482f8eef1d0a1d443a784b511f6428409d82b505b6095c5f1807d09ae14e49c280fe834710a4a5a4143828202dc8548499092201cc2f29259005e016c29c888f107a0dec41c87a102860fdc2d64143805e01cc447874f215a1d4447d9061089a112c224928f06b6192c1e9868f016a02cc12b8e8702763bc20a0c0b70282050c853844b0892145c22490970a162bfc2a181e313fd050e2248143212e142c8534141828202dc0d1844903ca142c84e41e5805e1c8403984490ea21d3c47d83d3049202d4059850d0892142c7778e851a6e0b6c15a8be2828302dc0a1814103471124a8d4143805e01cc2258449114a07bc28b841f13fd050622584490b82145c57f40ff911e4c5205bc4491f7600d62328fbc805f00d42258449005e00cc9c280b70a562be205bc53b0a6500ce019853b0a462c22019caf90a5e2b92017c02f006a01cc24d8489089222a4448889b0066081c07f8afb158e2bf457283eb0fa202dc0f284670cee28dc32686db15da0c0425b909f08ca01cc42b844d08920ec43a489e5150102de57e849b0922112438b80b715dd03fe2918b0b093612240818e6f028219dc36d8b030d6a03fa0a0cb0d0936124438b8b050dda0922019c073005e226c4488035093600842258029092211249c283d3020601f473781e506521dac38b80ff2bae050429e8af6805f00d4039802f06f600cc4438412805f00d41bd81031cde01cc3de802e8207112403cc471077d00be3d7803500f201cc2258449107200bc41e8517006700cc29a852915c900ce57f852315d100be24880790f5e20e4039849b093222cc3f6838102861f2c106803301fe00bc12489d50e2e351c33b83c1020500ce0398489089653fc1e08d44805f01cc45983810f9608340f683d300f6126c24c80790f5e20e43f680ff005e19dc08183c1006500be226868d034618a40178d4684931124a9a90a0805f0f04017420d882600d41f041a387962a441e583c9152d044e0ce86e8806b112403c80351aba11946b24079889255dc6b04035806a147c0398079034620e440380350896140c1e980210052060407a817500fa0ca445b81431c3902de22986ed214100d60d183d300f201cc05b803508ca35846b2883902262c1c294850b163617848534035806a008422584491aba356441c8113160e14c4506807b138608ec2fd9004816f01e4039849b23a603fc22480b7212e1cfc82f40b780f202dc039849b23a603fc22581a30a060f4c24c80210052124423584651cde359438e8839100e040c10695d7107627543f687170dd60ffc0f2927326bd044e039844b0922112428b928f022620f4940420d80e6126c24c853710761fb445783c10be5068e1e9807900e6126c22584490f3a1e843cb91d307ba39bc29b8693022201ec28b80ff083e05062808a1081ff1124a0a40b79ac2307469d407989361224225844900f214b427e8db709b61d8436d879701fe02dc493909e816f068c226844b0892040c1068249016e0d2c1be8279251e3a740a042498206122424d86db089611241ad827304924a3c1ea814185ee0f6a05bc1a3050a1a2429b81030912126c36d83d50206026c0d18073089a112c0148491089222dc45781eb2242210405b80ad0a2e134c0c583a504fe0502106c48909361b6c69c41a388922f5c34989b681ff112c27e87970912126c03c852d0db6136c01a80210052112407f807d04762f5c3499385201a43041068b330a5e2c0a07fc44b09fa1e5c244849b00f214b436d8073034622dc456837d03d20ff41ea8437020603fc290900f1d1e42d48559069055a173453041a38a5a112c27e879703d617ac0d186890cb239ba0d1c4ff089613f40f585b70f2e122424d80790a5a1b6c26d91731b6e13ac039844d08923a74223827d108222bc0d1843707aa) (ReplayFast.packedGroup 6 0x1194aa0902f008a017425d846508864f1c2c888e11c12097c06d80748143005c45e8465121e251406e80a10bae05dc83f8f7120c2401c358902e8baf1194050805d09763dc49498fbc814312a423280b50a5205ac83f90611f7a028485340dd88ca3cea041c41d0bae074200bc465214a119447b80dd0f0a246c47f857708ca110caa080451c123dc483080570106031412f8017119201d408f80b11f79005e00b902e92371e1448b4919815e3bc2487c4651d0d037647b84650f0a23fc48b80dd016215da06ec46501ba15de2368dc881bb12a429488bd0e961a8c2328443099a14ac636854b0ad615b4aa08e0920c23584853805704be4584af286df205e1fbc14a8fbd03ee0214022811f0b7e01d44649297121e15dc06e8016922f1194aa248ff88ca551a3c2c4651de211940578e86815713340c880ab0f0a166247bc8bd08ca251474348c388ca230c83948f380ba11949348f4b1f15230e2378dfc918305dc05e46ed8dda4f1a45ec4652a51201e20b88071d3d22ee04988d911ae48ac48488b9883a0c2495381d0916313acacc41b1836206ccaf784d328e647f21a6c34d0f5e34b46d4936d2bea0a6c601488b85aa0a5c9ff4627a39a189a050c5bf0141189ea78856f0ece189a442c08b019a00da2e7c88b263d0dee3a184190ff6173c3dc83cb06f62212450d5910e310efe25b83bf1051226638a8ef4912f16fca5443cb8e860f2a449d5a320b522264448e27111237f41308de89123139c06b488f85320aac7f84889ab4a41cc1318ffa910f40bc14c906090ff21fc73a41e5899a022438681e50812094a440c52b0a623ec243fc6131cb921e625486a30e9a1c0c402921118da1b7c9e2856b031121c6160911e90df1d746f8486999a24d92433c2b10609115e24e84568497092c32548619aa624845da485d8ea211aa42cc38b0ff6542241cd4cd11a120de8fd8ea11b15209e158829b20551a060e28e9f082e06443408302904b0f0c53c482191fa40e2409c4fb2559203e16094fc8beb1a8c3a687168627153c2fa431186260c42403c1910d020c22311c0850aaa188a3d1c2c10f45196e252874d0cb5200e9b188110c1d1fc62a888d28d5700749c046a78d4e1aaa3eec69d28891eee3a893988f6f13cc27685848c9f13343098307059e193c6d147ad871a29523d4ce690c2632c23d1c74d27291e6620490248e8349543a0478f8ac212423c6c12d23351e1e19080e48f0b20c49734783a68e488a3c0c0b31df11dfe21480a28ef32014457476b9aa624845da8fee8ec3175490b44f183ee010c14590e90fb2120c34f91070aea1e2c278896512c627644ca87ff0c1654423acc1b119311d5e12b830127d601f23a4c74715d51d0602180910542407a38ac6a317591bd615680430e8e174c67546efa1ba34c222bc05d11ba257c051845725b91bb647282d527a11ba6425871a8dcb210470a46c18a9a16ec7ea93ba8d77503c76946b98cea1de2301c60313551ac6022844300ba190424186b08d6f175422546b5852e37c200bc045002d1ace351867509921b8c24883df103e1594af1823c8d63031404181f7071a22f447b8f868ceb132433a46ab8ace1242348c4cb2a851a1e399874721951a161778c248d070b048d24681859e326233cc11528d919de2ed86508ceb159c35584908ce70b04602466ba56e40da073c00501cd19a6a3194da8ccf525c73446658ea247ea32fd0b70e66418a29bc2d51cd10f4e26684a50d461d2c2958c6d07a64dd429b465d977e39a2320c64122a5052647a89210291196e35191b48caf1a8c3a583c9099a31b2329d2f3282d194620b94a48bf71724a5444d18bf6134483644af8e7e12ba327c19125ad191e3fe85d527f625b494b921f1f9d190e0578ed48c830a5c16a958111bd18ce4b68973252e23ac486857d01ca0ed40ea431186220a42318c4c918de4962317c41703a918a616b92d28c471a844b0461f803a4ba2307c4c9096e160a306c54f139117f619084f5024203922fdc417199917ce2ea8747083a4fec4b88973245624340e8819119320b3c30994748b07132463691590921150626b896d1242503c73443179ffe105c18b453b81064bda29cc73b0bb233aa29bc8230db514ce8ae911a88af06441678456845f1c6c05595de80430084117406180420182298c021237914be0108ca2821b0084086411580420452084c021021114b601086408a5700848ad451d80421472294c02124cd018e01080628a430084674451f8042559a285c0211295141e01093b88a03008490343c580420f1227ec0212751136e0109232896f00843ee44a380424c7224dc02125c5126601090e289270084283422d804208b2248c0210945089e0108226806f008401b44558d3251a49008454891321042f5447d9fd63f9a235c2c12731119e14f904e87a700843a584a522b6124c1e944558e6e44ba229c5f10b59113616a814c8827171c64f925f09ad05361c685570342493446f88f51242104c0a6444b88ca3eea224c299088f25b44b5892111ba26fc0069156883f1a7416b8299232e154423f8011211d104e008828a87ef43bc7ee43eb8fd60e821f0c54d0b7615e21eec47f28cd0f6e27393c48793008435184a922b61d2c266808719d20f2424986352bca474cae38d2887af206c66743d5853e5442033d2a900cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14dc857906104c21d0c2ebcc83205d14de13e8e87200e010c29b8577214e4184156809111a205847748f708a6f09f4778827d0e0a4ccc29b907f200e42a483090a52a26245c857453784fa41fc743900720c2429492a88d10a6e3dc477490a70e2a0b3c2eb902e8a6f06a48538cb902ba3cea140c2cf0e2909f613e84350e0909f6140817b0e0a0a048a693332a2614dc3d685210bc652f48a282c71b12295452f95b50bb24314836827d1a411eb6238900d20ce3ddc85c939324a914dea898e5d1d1a39fc7238e7504c214dc7458e690a4252f43d645378e8a12d40d0853725e922660d5806c85031c141408435a66624721e5d49d06bd0a0648782810e0a4ccc48f83cb08e240348338f7724aa1bd446890c51dd215dc85c43cb923e11c480690670dea43142bb90b902ba32e479f42818e0a243c48d828126663bcc7668ee51dee4dbc15b88d91aa648ac4b68edf1a4209843a283cb059e4eec44c8efc8503544c9998065123e24bc024812f08e240348338f770086023c37a85510b9a234486291071dd21d343f790b900de01f47da8435050124bea86809111ae45742388f77226a3cfa493c74521a9246e48787052a26246a48ec4711ded246e999891b0352057448e491f88e242ca48dc0932666235c8ae815d12352476a8684710a6742cc8428f3f218a023c27a853311ad246e23890b31e7e4d0485c491784c20dea487c70511ff4ccc479c4711d191c16382801711e523de6d98ff905624002479ce851dde401482f804324aa234447b88f3213523de25286a309323dbc81682d50cda05ec83e48f382c63ba47b747ad858e45143d64705802e1c1484b48e1858e1232382c0170e0a3a143a58eef200a426482f86f524aa428c46888d722ba17344708f6f26963ba43f7909b03d23ed2470c1a9213632e40ae8f388e0b005c84b80170e0a1a8c777909d200a426482f86f500860ab4690874521460b3c675874d1a6216ec84d48c3802e425c45ec4712139223e1a5851890d30a841569020900f0a5c9fe47ff88e24032382c4711d351a8616a838d0c830a649ea94cd1299175e021866d1ee1099e35184c904ce1242086c10d06bd164621985e88aef1d3440c8cd289b70b048fe43f7a2be0f821e4c6d9067712dc8d74141901a15ba06ec48d261e4bfa04bc4a50ac614aa03bd1fb191901762ab86a0806b013c0438d19012e01dc26d4017802e05044a288bc802f160c06e80170282059406e8017028202d40be85d708ca246423280351ee2017425d8465032a09bc1fb43138b72071c5c941418282243a0f2c67522c2447a06ec14108ca03740f284a50ac614ac0b68e4083cb03740a0846503ca34ec73c8ee10cae02bc46141e5889e11940f2814101ba0c4c1e4846d06750f262328576867732b465483c926c90c4e2328e411b7e332c1e989bc83cb0374252814108ca1a8c4878087016a128c0c1907f015e3b1475d8f0d1db204162e294a881bb12940a084650d46017406e8e79010e128c2c89071016a3eb40bf819d24d23cc4471890927e903760a080dd02da243a06ec6a3094a05040828917010e128c232870502821294082891708ca113c06e907f10460b1443440dd88ca037444781e481bb11940a680dd052e11320a6c4651ee104160a08465121e02d40c1907f0626071c96e88e3130e223c08281e50c820b54241814d156e3d5a189c4650282243c0c1907f0d46129404384a3016a40547c58fd9055623cc0ca88df209223d44909390820b3e940828f6283cb3d7c2268ff0838f06740e3414182820c4c19d4141828202cc2c14141811a02ec19d85830282129423286a3011214ac25185630ffe141c1a681e520fe3ef48538f71205e42bc2e594a88fff11942c18141011a54a4357956907a51e1e8fa83d2869b129429585610cb61d3430c86211a150796252852b0ac2157c04686a310460b044078d890dc24f140f2834c8f0b0b1c6c446b188ca1642350c38d17f51a7e8f093aa82831194830814106271a7c8be83128d3f1194778460b835e273a0a0c141062711948174141917a005c024805f016602342eb8465053605041898fbd200e23f413d88d911ae1a0c915890920fe17443408757100d050614d80490112017c3a586a3099a02cc06c864d08ca081492a81f711b2234445f89671f7a17443058f71019a00dc95f87191a520b3c41890e9051611ec241838b2a720504853460b8ba211946af8d6324aa235c8ae890911a2259c26686af020a4d2ca2690a709e613b419382cf015a1c540c88e49215d0c9e92a88d71212236445f891503ee010c14d90e90cda1a7c35088c5126a263c4e9860b0ffe085c1938d808baf1194852401788ca4294232801720c103762368df2802f119406e801722fa40ba06ec46501ba4182191c4650645037606e858388ca54da191ce091f7a015ca0043138c3a401a06ec01701ba462c46a8eb30082119477883131ee2031405992851f790c4e8c588d722ba242446a8eb311b222fc02086af08ca04fc0598fbd06260ab427a81210ba24a14acc878724ae36040ea857d0022120c19184a1052240ba189c0b31f7a462c46b915d12121abc817829b09ea04842e8959924ae36040ea8651062615f206dc48b0db5005e23280172149028633a8582802f005c23280a1122e036c2c8c46d1bf9036e45e88ff128a) (ReplayFast.packedGroup 6 0x40bc16785b5042a174427a8121247e14243308548864f41841569532863f020c743428b8336020c0598fbc84fb14dc041c08304fa4ccc3ff427d802e4014041c19b015e0a2c1bd819b010609f402193330d5e017c266808907a6495415688d111ae259c8ae84711eee35d46b8831f0bb642e429090b30aa202acacc9135220e431427984ed0e2a0b3c193903487a74ccc14f437b8106066c238933301663f0a14fc47120cd0a2e47f8082815717543a388ba8107066c145827d0112005c05585212132005c2258e8520be495446b915d12121abc2ea84711ede356c6ab8551269651343c5829f01b213b404182cf064e40b2041c01719321c540c8808321450a7e7d18f388157005c0cd827d0516112c742905f24aa235c8ae88d112ce44e402186af194e22f4326874b07a63dbc84d8d5b1aae40b484c8551096217248fc92c722261f5405580c90f160b3c193428b8166066a055c0ab193109f613e819b012e02cc00b86af053e06d464c82cf06f64ccc2388e8d216635c46ba9067206a495415685d503ee236446b922b122a22fc8ae947509e20a2ca9d8f3e86f7025c35790990f0a40b47428d5b1aae417c2ea809303ee348446c88d72456245445f915d28ea13c4145953b1e710a7e13e819b012e02cc357805f099a0a7c999837b1d1a42e48598d711aea419c92a82ad096217242a688d911a2235c53c85f3122a22fc4b3915d0e42490c0559035257e326415b82cf09e23cfa1bdc097027e1abc1bd874504c20fa40219255055a236446b8d531a2e48ac45f915d12da0c2c9e7929f2162175453c847908f640cc883857503ee1e2c250829087d3025c1bd82610e8a1a8c7448e8b0baa12c42a693bb12e225ac91589670c9e1d347498613279d0dee8328e7509621724021808f242e236448a8533203d0a7e04b80b3002e11c484e874b1d0a417c84d90990086495415684b10b92153446888d70faa4d342f9896712121fbc8519099213615342f5853d0a4607542ca8281881a538213ec19b012e02cc225933304fa06d464c82cf1f863eac6908e5084fb02cc22593331f7e3f0c7d58e511f821d1493f925483370a7c13e914d121e021c290819b030641fc83090a7200e3bc47b882ab089a40ba13ec27d03360a7c99984c50d460fa404384a9134e418485490071de242942a582610b323dc40ca828120fe05f49088f3b215e43ac670808285034ccc85482610556105c30d90a70ba20dec04f8281215d186e0ca84bf0b7e186ca354599a0c212a4351816b0a5241fc85382ab082e067425f85bf03a2242c481922b12ce0c2c18185990e4231aa1f4c19b053e4ccc1f490a88cc71544acc43e98336401c0cd8e87214a3bc413e8043011e2364915891507d2429c83082ad04c24f3c8578715059e45ac3318215205d18ae19084f50242495a1f4c8d722ba24244688967033a12fc1f4911284fb066c13e8fbc8c37241448188f511ba4d420cdc29f086a0a7c0cd8087266609f430d914d03061484315847120ce3ddc84290b91f2a172477489031d3d18ae25a8f9b1f863eac7d98fc104c21d1415581c725ea0b547d0461b896a066c14f933304fa19dc23890b320ce175430d8f77032a34ac3a390c524225044842461b8baa4ccc83384a9098a05ac29490b9210a067474f862b12050c7e25885c9284e14247aa419b863e0a7c0cd914d2666186c43484711eee403481a819500860a8404888d111ba4da416a90668ce30ab4675442185aa4bd20cdc19b063f10d414f42b7809222120cdc29f2666247c14f861b056e0e9425a933300ca17544348f550a1211c48068043011e485c46888d511ae237489c8977121245747568f7702ce40d479f82a126b628fc09084f50906066c92b81d50a9215f4385831f05f221d42104533854219c215bc29f2666247c14f892f0c364ccc03288690eae11c42ea84b5098a40348428043056e4dbc90b88d911a21c844a888dd22723d547568f770a5224dcaef88410a66431442c91f2926f06442d49369059e4b9a3abc29f098a09f42f88baf108217d416784b526660194238900d210a010c9b788d111aa237489c8eb326f6002c9428f3f00921d5c7568f76926b15a4aef8403276524c60248756925f24bc14f9333123d24be14f93330ffe186c14f9333098a21a4021808f11a218ac48dc471217121a647f829e8eaf4afc4424677a666185230dc29f266609f430ac4711f850a7e14f8537802e425a14fc017053e3bba189c75706050a7e00b900504fa243c25480870d5e329c461874b002e1a8c14f82c5242205ac0c1911f19a217c482f861b0c2a183c0de902d2132426c14b8312853f09f4225890f010e005c14f88690a42246c816907d0a6e426c16a8169033a4da479c88e3121219da48dc01720bd21a6254801720be112c816907d248e0b5420b809f1ede14a4434909a8cef19dc82f4917983e1d22487c27d017521a60ce8e9f24ee4da23d6c349086d1e164348e77052e39aa14fc29f20520a5c82d429f853e0aac81043e9a5560fa2382ceef0a6e417a13ec0b504f9190683f8ef104de40bc83090af214a3dc416a86408a6f41f48168f6f089a426a13ec53702f609f22ebc2610bad09f6382853704fa4ccc3c2907f200e3a1c85490af20c2544c0218743083209844be80908a6f09f4778827d0e0a4ccc8038e872152)) (q (ReplayFast.packedGroup 6 0x1ac12742018e9613143518639161e021c254925b0ad215ac100820f86a60d445f841e581060264704819b810611dcaed40998106026400b8e07231e026613e8087013214843578ca709521a8c262925b0abe0fa43a5820f18da147c32d40a18532113204cc083002e0264278827d0142484416286af194e12a4043925b03ca066c10741e58132020c0f28de4814302640418017014213c2131c7eb1c3502863578ca704fa12a41c885290142098c12740a184fa0e443578ca70132020c05081e51bd6378c6e18de1095214a46e884211bbe1a846f640a18132403413e86af194e0e442548529010e496c04180b107d60284493843b03ca37b46f58de31ba237846ef87fb08320e3414c8c4d17e61b3c62543918722020c04c8de4872309f43578ca703ca08061318201049d098e04384a924b601ac298859c83cb02641c840a3903e1df204cc6af194e0264051827d058a0fa40cdc4a90d46021c26484910aca1d2c63681e48147020c00b80a31c0e020c0518e0b010609f404c80a32422021c254925b041e37ec70a87471c1a4eec4b8922b0336376c0588e0f04c2371c4038df08337383c3a393bb12e248ac13086b5279d028e8c7827d0132484404384a924b6083cab0827d0132484404384a924b6083c0cd80b104c6028c27e84b500aa11d48628747111640d20cdc27d0132484404384a924b6083c04185ed0335083e26286a30e9618e4ac7419ba4223fac04384a924b61a8c14182630146066c0b5862683370b145ce829709521b8c5e5820f176239cc5de903b083a3e82051c47520cd02660cd808304fa12a404c85290146093caa844218e9a17da051c08304fa026404384a924b614a4035859d2aa102863a680a08133020c13e80990bfe093c14180a3084237ec15585f304c21d14302874d1c5e17a404d8b9c8c0b026c5cf44219b8a3814841905b1ba6224c6f784b50e8a068414b8420849f021c254925b098a1a8c7ad874b049d17fe04c827d0d5e329c1f48201810e12a492d856b0ada1314351874b0c7231b4ac79161040257921dfc74d077d17ce6e58e331bb211346fa42898806511c70d4201902208048f340998d5e329c2f9809884071a8c3a689331e01026613e80870952496c035859d26721314313806f270e47ac10184e3051214742b78f510ec6026438492308be709f43578ca701065544298c0870952496c2b5856d26721d2c8b0809b261d028e04180a30e965542051c0a30a6209f404384a924b6131404186a30be655422fbc4c50d4631b404384a924b6159433a871510821c5c375863f05ca1df41fc8811115e1e54af245338a662ef22f9cf5b049f18e42ce824f114114c613e80870952496c29885f70a621d34041827d010e12a492d80a300d6167414185f28bef47ac38491ed1ea114c613e80870952496c05186af194e1a8c29880870952496c035859d098a1a8c31395e5096e15bc2d2c4e3270d167626286391a52118c3f285a48a6314c4050809b0b331b7c8e3937c814309f404384a924b6131435188410bea18fc05088112bca1e54456859d270d028e051874b0e9a09f404384a924b6020c141856902be16622f9c0b10b3317b421d82630b322ef42d4c4d12c163f221f0c8a106b61464a4e40a3898a1a8c636827d010e12a492d856d0ad21abc65383e10dbe4df43cd87ef23ce4ebc0514263ab4a098c8334599a216313c7e44595924e43143a390668403131431f85ff040222821f0c09b04f9028e3518c6d0d5e329c2b591e722c217dc38c82cf09fa12d402a80a311be4a5c23a90b907c242ca27ec4751ded09f627e827d0a6d15d603788a089fb020c27e80b88a7b479c92d44fd96ee13f2299cbd110be2f4a0d3c06b034e02fa27ec27d0106382413e954c89e311cc6f3427d8106005c2398e07098a09f43578ca70d460fa43a586391a522c3c250802313251286351874b18da129424884fd26ea196a13ec08308e609f46f2439188ea403213ec08304fa0a2e2398e0a84fb11c4239839104fa066c26280831b8e12842dd854d1c1e18e46fd8d2910620a2a250c4c51c1e18e47068dfb1a521bd4372428b89624954468896705150fa604195508723066c041837b96ee5542193c5a908c50c7e28485948517165428490e684fb11cc0418dba84db12d446e8967192a4da20cdc083002e025e2398e068107066c057831f04da09f40cd80890a42025c145933301063dc48539061200e42a40cc8043055a098404888d911a248ac48a9139279e4a6c857801121b2196a136c083200e0c7c145837b064e09f499980830336010c15683e9214a3dc48548d5f1ac6024c250855104c2236446888d7214e48ac48a8909279e42bc2e8959909e61c54883868109da0b3c91f902f042a50fc1c886050fae09b2250c58f00920ab4021808f25f216fc46c88d111ae4d3448a9139121213ac7b890a9253a4b94130801125790fa618f837b055a010c14583270106024446a8eb31ee23cec062928521490dee0419060864f0c7c145827d2666020c0cd805f0d46429483090072152010c15682610122236446b922b12124f3c857874d12660c9c79d80cd056e07d4898860106f6429c0da8167058e03721bdc5bf0d02059c83f4327899a4ccc854906104c20ab4021809111b248ac9e790af11aa25dc48a8327214e15a40da87151082) (q (ReplayFast.packedGroup 6 0x42c2068c08b00b6131403284210da2089c92d815901a2102ca394497892e0242127c24f0105151606680650106012c01286a30db61234247848b246a1514059818d03ae07ac330863f031a0344262806508421aaca398f550d03273c5a94661898a0f340ad840305121c6c1cc82e48b2b020c12780cc8a8b00940c7445b898a1014a2d424f80ca012c03e421f8806511c8a2420ba7f23d420eecc7d03ba320443d8c5c83bb21d4439886d18b504a610590c4819b554460d95da804b1314012805b019a087c037845b025204bc05c81dd28b5087e012824f019a087c36684c50e9a46bc25b87df0fb61b3c4dd81eb2406075c8ba85b1241613c452f44598e3e11645c1421f804a1d3412789bb0106033402d80511b1a03bc07c81d703d61654032821f2bda151401b464f97722ef45e7895b17a1087e2628421066a014410f80212be2190490592a3208a16c2320cae7163a14fc500463f844a01f2302c6050c4f407c1528e748c3741fc309c4712109181614c82b11cd117de262850f0aca118c38385b4849f093c1ab80cd0bee057403280250e9a131490181d703d6490c7aa87090e0e102c1f583a10b621dcc28c44f1a0da422c7008e708403134c10042dfa1fa3e4c78a905105be43d21f4caa3016e2c821b5d07f21161764269424f810603342fb815d0d461264012874d00b64514278827728e610e47f68065098a075c0f592431eaa0dac38395a1049e45cc1f4920b09a6422a278c12f09e117fe2b3948a8bef03340128595898a165405c45f3aaa21902193c4c50e0e0c9a2cac06b27f245b20d9c1b32049033604180bf00ca0334028818b01e60adc2a2c21b00f9134e60c95751902217c62d44218f6a4c8a066c0cd0842516c05d42018402422a210c0cd031606cc05d40cd8d46020c0288499017e0194012805b0316022c06682b7079a007c07a84d309e2089ca39842122e61e7470d924f276513c602895a689a7009402d8083017e1a8c02884990316022c06683cd19e6269c368823704ee066a24cc4c52672490223ec93509310ebe49383af20c110b656a83a715590ebe3a190ae81b71de48ec88ae804b020c01284c50d46036c0328405204a014405d812f085a03bc1d7442d804a019435184c501b6101481280bb03d60d5c7aa842d09be1464127884b2bbe1b6a216c02500ca11f47aa86a3098a036c2029025017607ac0ae8347085a04bc041805101f62d4c42593310f9a134c238864089a702ec0f584d320fe44049c7907289a7134c8339085218a1d1c20c8c5889a717642e6910c88fb009403286a3098a036c2029025017604bc041805100f90fa69058d510751036e012806501061a8c02880db01de03cc1d7c4fd00f9036e1d78083098a1a8c636802501b602cc09781e907d20dac23e94732afe337a23ec05128f608ec9c181fd05ca0d7c38a94f487d3036c0f581e90106014426286a318da0094059812f00ca36341f4827105ca3d54973877b16a651cc07d8bc30a2645cc29b885087d3036c0418051004a0ede09795a6875f075c06d428597ea2d842a28bf881b7020c028802500ca13143518c6d0316022c06682b72ada0f3400f828501b50ea61d495b318a10ea61d483b5075e31221d4cc39075630fa06dc18b011655b406684c50d4631b46c691730512036a142c18b0116020c02880252ada13143518c6d019a0f3403280bb24a6134a012c4c50d4613c40124247880a31b4a6d83990511036ea6d93b30f3a036a012c083050a13143518025065a091c23e402581060a1426286a318da014405f83b70b2a00945a483e9270500963518083098a014414280bf02ba451463683b70ad6009407883a88b2b0d240fe824704750ea604184c50d4631b405c81e903d60224035916d006e47ac38988b50b2a08641d44595a3d61c4c0358389255e10843ce8bd703b243121d4c8b5075241fc83090af182a0a641d6c2b11cd90ea645a80990b2a17cc1d48c41075a312a2f9cdaf124e43122cac59517de2fdc1d38c00804b020c02880bf050a13143518c6d076e03ec9c180250d461314123837d017207ac8b685f3116a554483f9061215e36bc20c8b750a8631622f9c71323d50a161a882848b3b1bac172871a8767026483f43a987660ea461d44a1894241fa2b5c1d7017d128625090828a6f22dc41d91d8850b0d141428d1c87d32d2400c83e88a6304bc03e44fd8436089401b848f0dbd13c6202945b017103de07b871a848f106c1238284885b10b4a5683fd25cd101620484050e35091e8948246894322dc82d908b0e8e171c63e447d928211365eb95da88434cb408b43e9ab4211721dcc6d31cc6471c25b802d04690ede0378128872321042f288b4861b145422e427d8a261172127c79d2659083e6d7918318f6219462c4099813237fa0f2c1e517d20c3462183ad1899082e23a8e1483b3318c0ec8c8f041621b463442018402083c62383b318b9083e1dc83b7187d08065f68c11076a2ffa00fc01f1fda47fa0f2c40d187a2fa20cdd1d524e23d5208dd10b08f9026623a90848107020c04c8536810709f425480870d46131492d81e50a42157c041874b0c7234a4587820f0941020e13e81e50306026483f8083033637a413e81e51bfa0aac3518e4d11120a0c04384a924b60fac08d809b1731079613e81e5010e12a492d82010b3a) (ReplayFast.packedGroup 6 0x34604180cd0da609dc1a4834b0096019491a86c9098a108406883b8877f316460682fb17990ee636986c9241638641d9c1dd075d0346068807c875f42bc1c1c47121890da662d8c3f177a3164337836886db1a8c636848d06d7207c5d943398efa143c22e433585f641b2193c405109616d2011c4c50a1e15942d689a70b56008c193432da672220218ac5651e150b861be84da846726ec8bb8236821b0cac111823302190a26364848b098a1a8c37595df0e3644748f44285866e117208dc11b2aaa3f82133c10f08b908b62e585bd1fad08861808bfe8037006c01690f10381082e2ef8feb0b8e3f8a0cdcc0f171230bc63c8c5b188a0db42924189825242ba0abc40128b503d641d8843278a49c401b80d309ca0f2a077d20b03b900d67d785c920ed00960418d8d098a1a8c012808709520b0c92d803500ca55ec05a842101de14a413385650cea06242cc93c50efa0c9419a879d033601ec71140ef804a020c01a80b52af612a4043925b009e0b0c6c684c50d4603bc43c8189240617b41cc856d02ae18842cc83250f3e1e74921920b0e12186c0aa80f50532221c0c6c471206903d60758c29203d03be04180af016a55ec254808724b60b0c262816507d606f407780f526421c0c0d39203098a0194210924300de494c384840b24e6033a07ac4c500ca108492d84b7278a138c7aa40ef858612a404386a3064a0efc36f4035804a12a4043925b01061a8c35780ef2ad2126401a856501e900d6077818d0d8e020c01282c30952021c92d803502be0fac0b881e904420e6c105422180de03bc0c686c70e9a020c3518025058612a4043925b006a057c1f581e302e202c40f581e90c421314105833906960d1c07c82e513421162105c1e50765063604186a3004a0b0c254808724b600d405884c5009e1abc07795690c42126437084b7278a139c1e684e109c6078c0f589c10a0a1c6c17283470f9500d604180ef0c420094254808724b60b0c6c68035017a01ac99c8881051206241f5818d0e9a1b1c901820b05c217b40f2876d20fe422c7db84d284171c34aa989a0831b12a40419339010e496c16184c50d461b8425b85a5278903be01284a9010e496c041804f0586131435183250dbe12dc3a6819b21f246bc11e81fd0706388c077815f016217ca0a8d06d05323d9c6fc8f2d20a2565c82a40ef8d461b7c05e818902a2082a065c4c500ca108402590df006e0f6c92d402581960334032808300960094077822b256601f207cc50b1122496a077c0cb019a020c02580250c42363407786c90732063207ac675278903be0659119019a03bc05980cb00ca020c02580250c423634351818d03ae07ac045839921be122c36b80f5045a3d5434080ce81eb022c00e866081df032c0c740cf898a0194210804b00fa3d5410e811528e5032e06580cf0e9a480a067c0cb098a033403280830d460dcc0f49253086d032e07a80cd010600944a080650096088c442823101961d3436380f301de03e40c5803703d6070432084f116d5032e07a80cd0106009411580650096088c44284c50d46087c06586a900f9032e1968231062a131421086a326424df4247850b019e032c9e285ff0fda2d4c42483ca81eb0334041804b004a18846c682050d461abc11080f50e9a1b243638399031607ac3b6828503ca100c1f583a1134e1f3c8ba84f114a2296405b8a70850b422c0e081a706d503d611080cd0106009426280f5025e05740f5841b084a1b4c1dc91c71ca61f8425b8b1709e20a1453483af1f2d109626280250d46087c0f2907f211638642ec81dc883703d406680b3025e020c1108f99098a0194210804b004a1abc20d8805084a4f141a78ca71a76437c9108c2105ca2932212c0650096188406780fb265a117220dc0f503d6057411088b31956079430d40f5810603341108f99098a0194210804b004a1a8c0c580bb056e141c22d821d003e03d403e4221819a0194041804b004a08a411088850a62062a1d3c8b7091222ba1ccc4c500ca108404590df05110cee201859c85c303bc285401d803a517a144c08b0a79093e3839242834f019426287070926118a0cdc6cf0d9a0cec11b415385121f9c1cc86eb233d03765a98f5480c701bc0cd4025804a446403140d1916622dc421893880c7009426286a300c61fbc0c7818d03d207ac045815301ba1c8436786cd0a52269c25b8157172a3544414879301a2482c0aa84f1271e189a0aacbf517da0e9c5ff40dd804a0634045818f03ae018c04186a301ba012c03280b3049e055413b930f195e08f4018866081bb13143518c6d02a600940c781d7031a018c04180b9034e01ac22d82e11362113420d842502aa037400e948682ab022c35186d902aa089a226c0832ade13143518c6d01163634226879f079247dca6d444d810655bc26286a318da363435594db0f2611320a9c025031a022c0c781eb03ae07a403180831b1a1a8c3a694e3102220140d481530096019405990df1eaa479c5a9866082a7063c0f581e90e9a538c0eb818d0106363435180b908b6535cab78bdc81a341fc84186c12101018e01284c50106033403284210a8a1d340c7818d2406075c0f5824f04ee490c384870701a248ec03187cd0401018e045804b0436018c01b815308150806905820082ab05544d3463f821e00da0acc5d30b8e)))) (q (q (ReplayFast.packedGroup 6 0x57b203dc083019a012c00d802505821e8c08d906d022a01b405a93b7098a01942108d8d00f63d540cd881f101a1df426f81090195066e06680830096006c01282c1047a07d43d180b5023641b405983e307160e0c08482de8237045403680830036033408d821b00ca012c26286a324863d54087803709fa1c1c8ba411b80da033403d80cd01060094160801b2bde012c2628065084202cc0368115023608f40168277038a4edc1d28d8d24863d540d3881f101a1df428984df066e091436683e5033631542a3887b170d069e246870709a5046e26282e5080e083c3849242822b020c036802500361e8c8bb41099d260a6c81d40cb98122d9a036c083019a00c6025802383c6569a00dc0cd0062008c00d8083098a019421086a300da0cb418a9215134d006e0118083019a00c401282c1241a1314351801b019609dc10e9379087a0ff41fd871f28b602ec032852d08b9032e04180250046006c066804b01960d5c1a383fb28b603e403292b881ef046c105822d21da3f6207ac0f51dea3f040ca8f7481eb071c76081991d6d032e04180250582033402594f700624834310801b174a008c2f684c500ca10848b3843d1f220dfc016925b01964f14067c4e309c22702065c77322e6399200dc083004a0b040188023019a006c115821d019e03d490780ca81eb20341cb83e2819f020c10e84c50d46033c40686c7238603dc06540cf81060b0410e822b07c6483c1d1406daaf6141c05d401b810600941608031241a008c2f68d8d019a012c262806508420e9435194f71c32482c067801b101a1b1c9e28b0f00da2c5c142406d898a0194210804b29ee4f1470c906d077e01b456582ff14bd01b60258d8d040a496c065833709c2088c5e0830106d1006e0418025058203340188023241a3634310804b07323864067835700da482c2f680652642006c07a833507c503d62628083004a0b04018920d24b6033499081a706ae386402594f7004601942108d8d0d46055c1ff83970e3e4f1419b84e101ea03e60be80ba81eb17b409c89c0819f020c6c6862100960e6403682c129ee131403284210d46033c40686c723864f14375827d06bd033e0418d8d0c42012c1cc806d0582483490585ed00ca4c84187801b0662088c07c811509fe04244e0406d80ca012c16084c5068e3e44195802d061e496c4068cf10add008e04180cd0c4200c401282c1241a1abc06787c701ea008c21581db2ad2131403284210d4607b418a9473134e06ac015806c83b710ac160920d098a0194210804b0d4653dc18a8173134e13fcae481df00564a849b985b08047020c02584c500ca10843578023046a55a413884c500ca108405986a3062a269c01581db101a1b1c9e2850f064e1e342d1859c83b71a8c262806508420c544d3802b04560b0499083e303ce076c03685f7051108d616086a329ee0c544d3802b005a08d458084ff25424f1440683b88047020c1608d8d0c42012c262806508421a8c1a4822b04e20f1c02d86c700460c541f193c50c1646645cb8515233d0f1e041804b098a019421082c10692087490686a30d5e1b8440680cb0056127c58b860b215e01ec0eb8ca700da09121a4c2c10d4653dc18a89a7005a08d41a486c700464f141dcc3c70bfd0d261ef86e081eb07a40418025058200c490685e90106033426280b3004a0b04018920d0d460d2437080f5101a0d3c428859c8693020c01282c100624834066920b0c42033c3e382050d5e1b1c1a4822b043a0f8c5a784d307462b2c5908b250fa20fa21d1d25b0fd6032a1a4c6c7010600941608031241a03349058621019e1f1c00d81a709a60eba19ac33101f1006e52f8acb1476006c19a430f858208d41f1802d07461fac92d4187898a0194210806f025a01f207ac083004a0b0401880cd098a019421086a30dc220349e280250062020c160920d019a188426280cf0f8e01941d78b171b49033e70c810c8063020c31084c5019a0194210804b0d46123c24586c90da648d401880f503d62ebc2f888410dd6061c3e583a706e62e840674187819a03d40418025091e1b24369804b00ca48d40f585f1068e10c41d38387019d043613b832b085e04d41c440f5819a00c4041802501ea04340c3430d861a0d7a0c3c0830096019491a84c50842061a144d3c5072e51ca0c3c6c90952122c26280830d4602ec1178847278a143ca4e92a90b5904360418025019a00c407a804b00ca48d436984a90c42131421082c11b1a0d241a382771f220cac1e583e3021a007c0b394b2821b0f8c27f91c9030e577c9cb919881eb012c03292350916123c26284210aee182c1448e19108e4f14287949d0b5a04b408681ab28e60d7c21783888063009401880f50b2217aa07ac0830c420f6c06687cb0d461314364803106e6012c03292350da6123c21083b9087a22b407a883b03fa4f141af8513061d0ee604180cd0d461314364803106e6012c0329235091e07b406740d182e610cc1d784ff01a203ac20283b918f510163a1874721510f6e0188083019a0194025827707970dfc03e43b98a7e2e1a068cc7318e900c604180cd0096019491a86d30d92122c2478621098a108401280d10f960ee42f485eb115e05cc07a883b108613fc01881fd278a49f41af43b98106188406887cb0d921b4c45b920b0765034606881eb0bd5) (q (ReplayFast.packedGroup 6 0x45649614153810601ec4a2874b1f6a02ea06ac08300f6061c30e874b04f61a4c00b801b00f61d2c0418945030e09ec30e81a70f461abc08691b90f861a3431d81531086035403687ef035d06c61cd84ff0d5613a20d7d09721323a1484d83f70125054e13d804b26be04b405d40d58d4601ec3a580830c3a069c3d181870f861b6c243815326c61ef400b801b128a01b413d91b90c2e1abc086859d0fda1df438280d5048d069e041807b0c3a1d2c0c3827b0d2601ec041861d030e09ec4a291fb1b16078c05d419b84f620da0c3c0170036558a0a9c33b043e0d5c0a94157a3f6453c13c8236828333248664109899a1a8c1b980b30211046e5d386851779045698f8409080e3262086cca71b05042621d82e1087903b62258fca81bb1aac3d394c92569031e4dd9177178a362a051c0c7014614ca063cc1317fe217c60840a3974e1a12036c06d20b63a0414d902880db01b473b82a5204101ee00d88c280db0a641588e6a805717a4100402593762e940f2401b81061a8c262801b1eb61d2c31c8b0f004a00ac1a88b7705c900ae26286391a521f6c3a586a3161e31b430e8d8d00560844420823f0d1647ec3c9801917b61df2015c74b098a1a8c31c8b0f1a5231b430e8f5b1b1a4c7c2e78ba9111a52dc29b8279047e144c1b340258d5e55a400d874b0d46020c30e84c50c7234a45878c6d128a4ccc6c6802504222104423823f0d1647ec00c84630a1e1f0403480b8804b006c3a586a30106187436d848f2732131431c8d29161e31b46c68025107615d431c84c500d601a42318b53044e1a2c3e187bd06be144c3be4025898a18e458788510ee61d8c1f084c50c722c3c035806908c62fc45a9834b044e34ba00dc6af2ad2131401280cd00ca108400d802b101620740418d8d067100ae3579569003600942908089010e02ec00d84a501060094290802d005603348a68d8d0d4605eca5e91450bfe15742f1858d297a131403284210096078c0eb889911b651cc07683290475009604180cd0096006c8a686af004a0d4c1a78351194e34ec28390df1b2633dc671922103860b9450a4025804a006c041806d00f60d346c482c3017501ee26280cd00ca1084041801b094a3634351843b101e060c310839f0a5602ea036c1e9004b009404480870176033400d806d0106009401680a3009601ec36386cf047a08e41bb8175195d01ee00d806d0106028c0128817222201ec2c38b17018e431203dc01b0106205c88880dd229a461c36a8587010e2c5c83684f114d201ec52a40dda0fe416c8458b170e8e16040f78af3168a14fc505406d804a021c04480bb00360334036874d0106196c6c482290096179c4598843030d01eeadb874504dd01b601280870112028c041801b094a1a8c05d807b0dc61b6c036822501ba022404380bb019a019400d914d1eaa07ac845849f094a16340ba882f0ec60e8454c83a90212369a06ec08322220374066406d804a0224043806d017503b62c6910528650376262824f15b901ee0418621004a028c00d914d098a1a8c3e2807b04621b2c10f8ad920da422c54c8f971b4e1d14216407b810618843e280cd003645342529321010e131403d822b24861c1c56e84f1211629c452c83b514a101ee043807b01ba13c48458a7114b20eac52a40dd83d6070203dccab284a2b7403d906c804b020c06684c500ca108400d84a50d4636346ca89a70ac2157c9e2865b0dc60e7c051914d004a03741134025894a158403284210abe4f143718025021a0084076861e821b15fc3d340258ac20194210855f278a00943e641098b8242fa051c4c5019a01942108083003612946c686a3101e060c310839f0a5605ec05d407b80f6028c51282f11451028e17d82f5149901ee52c8a3105de29f2031c3730b3900963b3834b065e146400c845c8037020c6c684c50d46009416080cd00960194210801b0f464edc03d80630be20424170843d07fa0fec1b9811b247617dc051410981061e8c2f8804b05824edc262806508423634084884b023604343be850f281904361608333103e0f8c200923a8213020c084827702290426041804b05824edcaf784c500ca108426d8239005a04242628065084202eca2e830c82130b049db84a90d65018e3518083004a006c084814105c21e8c03d80cd098a57d4086806307f6094a0a0c3d90649043616083d1046d0426012801b00f60334084808300ca0b0426292431eaa0504271810d02ae1b3492d852b2429055e35186df08b612a405d410d81060b04246870902190506041804b05824edc2628065084236341b6870906d60436041804b05824edc262806508421a8c19280bb04a606c40ab943707c50426012801b00f6033408480638106012c16093b7098a0194210947304ee363435192431eaa018c289836d0e12094c04384a902d60c940a0925a8213020c01282c1019a006caf784c500ca108402593b709b60d7c50d859480f7020c066804b004a0b0400d93b70f46131403284211b1a05cc03d84ff046604340848115098a212c0d7811b0efa143ca80411b8d4620341cb85fe822b012c16093b72bde13140328421061901ee0f48083004a006c3d185e900f50426199881f0f4d01ee0418025003605840b987a3241601b404180cd0096131403280250582006c03d821b0212099c01b410987be) (ReplayFast.packedGroup 6 0x31944318c608047008c012402d8036208c05c839b005a09ec8d0402d8f5e02e4025801b002e019c30e815704761b1401681ff00f64792033c81d0f8900ae0f480b9002e006c8e78067025e05cc01587931052453c3e291fb04f218748b9938280cf005c00d91cf005602e4025801b002e1e4c033861d04f6055c16095cd0db20e6c414823b0fbe00b4248807b80c6133a033d4530035018e75095a6806300ec7044025804a42a2015d20b0bd2083a00fc72f20d5006e0f4801b08d6005c00f931300560ba41ae8419006242b43988441184d00c620c82e90e8e10a4613402bab2641fa00fc01b27320b0c30e8063017201949a4804b04f601f4646813517d6279a00dc01b02f207a400f4021894a12742b0855f278a1b6a00fc3af0036005c00f81d915b21ec442687730ec61dc428084cf094a005c0ec95bf0db6214c1aa9155017201941438460803f007c70c8020803f005c03380b8803707a400d814f003d0096394874320e9008e3a389270e5e41ea010c0c726c9007e00f801b002e008442995bf109a0d541a387630fca19243e38017099e4c4c56c84910dae1964a9540218036008405c8e19018d007e00d8211003d006e00d81c5002e1abc01184a903d60b0c5ad86e103d2057c246949f0c420ba401281d9094241b40f282732416193c1df811b0441009672980252116416c8b780a2804707a401580b9004600c4138821900c6005c0258065248611742fc86db091e1472011c02b0172012c114802280db098c8a2808b0921019e70c806322ee26ec0258065047610fc3e287cd08c61d9c4474063890e562a015c01b002e395c24686190c4202e403280631a0e48241398463050e00aa031c7c5241617a40ee906d077e0ba408d8bff05f22f92010c1d92625007e98981eb01dd006e0bd82c1091a188400d8ba5241617a40f680d080370b0424686210f8a482c2f483b2802f019c041807b0c2e018c04486a30e96006c3578017021a006400f88110c1e187401089451082133405f822f04f6226c6464067802e006c03d80830c3a1d2c30b86af021a018c00c801f004225143d184cd108217d4351806d18da4d8c1018067115238746464067908201a42668791115e0d7c33f8107017e012c9af40219082022435185e5035a2744aef8802803f006403d806300361abc00b810d0e961a8c2668c6d0436020c4a2801f01a617c40c581b508f9007e351807b0e96018c00c806d00361abc00b810d099a31b410d808300d2185c30e820b05820db400f80210916019a036c4cd05c61ba2033c1b70a22114a010c61d06be08fc26d401f810601ec105848b0c3a185c00d86af002e04343a582c100c613341b6846b00321a8c6368069035a055c646868904f2007c425871300cd007e26692e70b6a0b8c2888250803301ec031801b0d5e005c086874b0d46133463680830c2e187400f837300421e8c00c8811100a228c44e877d01a610dc93d837d06ea08dc36c80cf0a55006603d808300361abc00b810d00c6251430e80210f4601b43a586a3099a007c1b9840d18da086c044939926c6034c21b80ed08d238741e78381003217ac1018403107652dc05680bf037e012c95d80dd09d603544829179245e171486740d59aa64a5c0498e9921ca3a5a069c0630166061a010c01b002e01ec041861d003e018c3a581092ac5007e03d806300361abc00b810d0e961a8c2668c6d0436020c30e8021003e1e8c0c3827b01a6141464640d380f6018c00d86af002e04343a586a3099a31b410d8083030e09ec00f861d016617ac02587a3126625142fa92e7116a1f0c9af82510256446200fc02100f6018c00d86af002e04343a586a3099a31b410d808300d202244a2861d030e012c13d80b301ee03b42f6811525ce0b8c069806d09a22ffc36c83c9096e08ec87c801f031d034e4068b9503750086041807b0c2e018c26686a300361abc00b810d01121d2c636821b00d218749cc86db08d6122c06a8933030e017c059827b074e17ac3e187bd11660d7c41d877d01a600846c5951f025606c206ac08300c601ec3a5846b022e1334351801b0d5e005c0868c6d0436035402f80b301ee03b42f684d10f3221443b9876322e6428c28b8c5318ae07743e483870a4e2dca06ac08300c601ec3a5846b0d464e6414a84cd00361abc00b810d18da086c4a290a301aa050208bc063099a01ec3a586a3010611ac00d86af002e0434636821b2ac602cc851920b0bd203b42688c5d18b2216c62f40d5a0fa1fec0d7406380f6020c4a2935d00f61d2c041861d0d46018c25286db02a63e7c646406380f61d2c35180d50992054c1b98083002e006c357810d00c6210408b91c508720df4646411790821d2c35184c918da0dcc30b861d04160b0423582e106da122c0ef843d046e4cdc11f851101a606ac2d681f1022d087e13d8c8c843b527c10f421b8cae1e1a108ce190465082e30e8870840312945dd41e78546115207fc86501fd077e1ba835883b71c9c45341c7897a1bfa0e1ccf9250507060408942834f01444f1419b8d3234fa0a9c08300f6061c0a9861d0e9609ec349808300f61874351874b094a1b6c32d819a82a701ec041874b030e09ec4a286a3034e035426488410b3a054c1c880ba82a71c54264808300f618743a591b90c2e1abc00b801b021a1ef40a9889b100a))) (q (ReplayFast.packedGroup 6 0x415a0acc44b08ca435c8708f030baa055e502904082ab03b485380af01ed03b683290bb214e03b405d4153801248ac4bf81da82a323644bf922b11a235b477a81db217903b607b846521363a2c39f933301d9053e02185db0ce1050615a87270d2e0b6c26089a90276455c6728f0925aa501437d82431dda01641fa912482370ba461641178fe214d42bd410d917e48ac15a869901a60b54a618f0e81a70ad434c949b05aa520491e40d181a2429c086801b10ae034c2ef811702821cbc08d414181a6215c00d810d022e03442ef801720f21d1c08d411781a6177c08680d10036215c00b85ed217a1cbc08b816b217a1cbc2ef84a910ae045c1628b5b18fe12cc832841d18b207cc4b68b19067e30b416b86f320a614ec7b2410d81a2006c00b810d21f63f6475290710e621074824811585ae0a6c4309264821b006c00b80d1217a1cbc05d8e8b01da419207bc4731c1903be152939081a7006c7e080d181de034c00d801710ae17bc2e5885720c242b4398841d10660342077c0d300363ef2069c01b10ae005c077874701ee03bc08680d30e8e171c00d8857022a046e2f7811a826b4ce46c7411b8306045a08ac0ef021a034c25487470b8e006c42b80170bda2c5458c8117058a12c42e390b70a9a32743a4410d81de1d1c2e3801b0896043408d8114825756fc42687e50921045608688330036034c07787470b8e215c00b85ef0229032e4b880cb12d50456254885701a231fcace841916b60b6c1628ebe821b006c06ec0171f8d034e00d80ef0e8e034c00b811501761194095810d08ca1d1c94f896d020e0372095c7471d224a7c4b689731aa624348c594311e8605a47bd41158176112c3a385c702363f1a069c0ef0e8e006c42b80170bda02ec08a929f01a625b44198d5310423a4208dc10721290456225874709623efc7e381070e9103de41985ef01a7171c42b80d281df03dc077801b10ae005c2f78114821b12c42e3810d1d09045e21d84d118b104562e388571cea3eac83584a9106631fc0688b5b058a1342086c4d7020f131c03588330962171c08640ef81ee041c25885c7002e41ac419846509ae417c4b5806b098e03ba086c96b01df03bc9e08967059e18b47a8935508c5041e00d80c681ef1cbc01640c7811a02ea00dc0c7214e031c00d80f701623a2a07bc0c70036005c832874701db11949da90bd2066426c430806b098e26b4a4c40d590c225b2063c0c701aa03dc00d40c781aa031c083902f0e6203b2084c8611359041e06a906081ef02c474340ef898e01ac39785c7097a20cc4b8896b278225fc4b3862d1252118c241831e81ab0354063801b016611cc39780b11b7637c4076c69d05ae218464240dd90c240b206ac473003602cc6fd40d381a231fc20691cf0dba0772063c083002e006c01685c709621d1c0588e9109ae25b46a980c70166384a063c03b275640e2016c01720d5006e01690a7005a006c06380d30e6220cc2208857002e05dc83f841901aa513c1268c6481ab30d4a508c2680cf4dbc8b28c9e80571a74015940e8037031c0698731097a20cc01688570d5e55a47438ef10036019c80340d3805a4182063c02d0107005c856402d805a05e4063801710ae1abc653801b010642f425990b120161d244b68921281e40ca063d065010700b40bc8083005a215c3578ca70036031c069817710661cbc25885c709ae25b44b889212456262406a84191106522476d40d58d763b2a069c17705b620cc39784b101a6104c84093bb12d602d446e908d1bfd034e2e390091ffe4eecaa48882818f3b7c0168083002e1cbc2589063277625ac46e80b51bf601543bf4083805a215c3578ca70036005c77d801720d640443a380b50962384c02a825f111640e2016c02d1d16215c3578ca70036020c0168017018e41940698ed124aa236445f940f1db9034e259872f10ae005c16d900b055a495467388d92456327c184916f10ee208c1748c32818f41e480d8eaf1e321d1c045c5d9015900b642b86af194e006c00b808b018e033c01640d198fe528462c40cf8b8e12c43978ce70a8100b673a80c7002e215c3578ca70036022c41984b11dbe1cbc016901e818f005c42b86af194e006c041808b0e5e12c42e38ff7018e38ec05c82db09ae11944b8896b1cbe032e4bf8967038d031e39784b10b8e135c4b688611d9212c439785c709ae25ac4b388dd12e225fc4b68d5308ca02e416d8f4912520a5434a8e4f038e23da045c4b10b8e404404585c720d61d1c74880ad808619c2051c5d319cd022e7718e430e8e339a041c8570d5e329c00d801702b24ed403d872f09ae25b46a9808320ca3a2c92a900a8107056400b88570d5e329c00d807b0e5e4ed426b896d1aa625c44bf8083002e10a4494869d0e8239a2041cff70ed6397203dd06b1d223bec85b86f52021019e817802d8d3a0b74914802ba7c21bf200dc01b0056021c25481eb016a0b0c0bb81e902be05e40b89187005a422c033861d227e12dc5ca920b02a20552033c02b005a02d40c4406396d6032a016c02b02ee006c254801702f245040f482c303d6473c01287af0f2600b4918402b803602e40158063043e0eba031c04b28a609ec857846500c6428a016c61d1c3100ae0158175003600ac00b91cf005a07a42c380259b5e083c012887d10d63242012c20f1b5e) (q (ReplayFast.packedGroup 6 0x66e09f84b126ae25b4490921f1aa60e9439f8571056a33541158005000e3ca49d091890c46066c99d878910020b4c89b9450847f4ce46ae423d816600cc0d585c1045e08ee2589357046725b46a99344845f38f45028e6884570ad47e842239dde1d7481641b583561cfc01984b100621d6c111822b036a08bc9ab896d12e6354c48680931cfe391ca358e50845f12c42e48fb31eae155c1658fa114d612120dac05f0eb612c42e0935712da25c44b98d53245624340b48465036a131c39f822f1cfe39449788100845f3f4415e8f34845702ec111c1ab006200cc3ad873f096217049ab896d1aa6083c2f380931d2506d674282bd20f906ae0d58ef1015e00cc01881ab1de202cc11181b4845307ec4d542239d0e0ad47de816f1ee2155c0cc809503023cea0dace87056a3ef483f809311ae24244689139205e4bbc7b881691e76171432841ab806200cc1148223212e08ac0da81ab0e7208ccaeb42239f7a067425f92dd11c624241118183045e41fa0d5c18320fe3ef425f81ab205d08ce99990a8845f3ef42e2865102fe3cea114c033097e02d4111c2291d0d02662e48098843f1714a3541d984f6569a018c033006242ac0ec81df88e638420ecd0b5215612c4232909f03b23be40ef8fc5043e430405793331d1e431c3998824843f11c485541dfa1561e040ecc465213e42d42dd847121824ccc863909512d623748ab800f0cd502661759094810b00048ab403f836e0e72018c033006200fc04c80852bce40c45028ef3015e0a2a042d031010a02c47794099807e00c401981d903be15342dd873f09624eec4b6823d046608ec04c821f0e7e4eec4b5896d08ca153425892db205a088c5bb9038813312c439f93bb12da487c11f854d01320afc117829d14d64b6a11fc73f0566191c4c68fa0847b1cfc9dd896d0a9a12c411980af0477487c76a829d25b6263453582bf1dc908d67778a05205908be6f8847520690766019854d007e16ec39f84b10062077c11793bb12da17ac58c92db03b1088e2a685bb0e7e17ac111422f845e153439f84b108ca4eec4b68233015e3b5477795c3045908be2a6873f096208cc057822e84671cfc9dd896b08ca15342dd84b1140a07047d0902d20720674aca84c50d2a09b2117c13d1daa39ec59692de83bf00cc01f873f00624eec4b6921f03be02c476a898d02ee3b92116c0af26663bea0efc03f006616ec0188a05016a07662398df0810b1704502403f806200cc0ef822d007e02c4817829d1c123ef485285bf0bd604940e3907f057e2d9c0be8136807f08b40ef8e09214a00c4019900703b202c481780850d3200fc84b8b77215a5754053403f9c123ef401f942f0e2241fc463832302fa3cea116c1df1c1242940198ef100aa365c81741df806200cc05a8919214a3ef42a684bf033a077c8174221a692490c95f852c83c30b5496941dfa1260b5446f80a4836f22dc1fe88ac806306dc01880332a2e1cfc15a846503c242620dbc031006642947439097056a01fc04988d10e221a648174031836e00c439f8033045a3a249dd896b044238f40ef8e6884431cfc74493bb12da16ec25880b31cd21534110422d836e00c401984b1045a08bc0598ef304631d74818422f856a1cfc7df8a63253d08b615a873f03c3298c9dd41b7806200cc0db8e89017e1cfc9dd896d0a9a16ec2588e6925b6078458c41b7806600c425881b71c1600ec66d41b78e7e12c42dd854d277633544b6800700764b6c6f84031806200cc1178e87214a08b4743900724aa23442a684c704624ccc9a491eb215a142431681b7016616fc7de4231a00e3a1c85480f703ee40ba112c225038108be018803300963a1c85282b5045e3ef404985bf037e234446b84eb227224248ae93a320fe08cc1188f3a8467059c19892e51ee108c665c8e86845f3a1c059822c845708ac74341d9850604f485490070e720762018c031017d08b6778822b897e08a63ae902e806300cc74390a500624e7c2a688d722ba16e465c88d31e7605cc83f42278536125a0e9c41703a50896672859325a9088e58a8b1926b1088696d821f8bd62c6210dd3530fde070a10cc5c1041f275c1658c0c83c3248496d801525a602e40f0901884171fbc14042038ca201048ed890483e345f482641df8a9a1a646cb800f175507768668f7d07ba40f20edd3c911a507663048bd4838f105c70141bf8a9a56620dbc4bd12ce25d42cb9461170906d6159818320fd06c641f88b48067429c019891a835f065474f41ab882e1a6416a86ed020200340c4d491125903de15a8261262d00ce83290bb214e00cc0c490a7035603dca8d93331d163bd40aa90bc8357429c01980b301ed062605a80f682b30b3c8b641558276095c16d82b513521804346862d296a26b44da8d5311ce3d220a9c5cd05b650ea08dc97102a625aa019d065006642ea076d41729461942019cfc1214e00cc08d815501da02f40ac93330e7e062477a90bd05b6402c0c1827b21060404496892b243e25d4a6e89012969062685e85db0311056615981832105046e85d8155017a429c0768155023605620c5c2db2969061e88485d5030d062615793ad12da25c44b5921f245625fc77a8d6d03b6537a08dd3330e7e17ac917818b201609ec5e6818905de046a0c4c73f0311062e39f82af0313026c6064187940a) (ReplayFast.packedGroup 6 0x76c71e8e91197e00220edc5cd03b5091600c81170ae212ac23280b30342427c7b587fd0489098e0ae812f009209cc0ec81a1221e3de472395d31ef509166ab8eef001242820d8c2cd0ae212ac08b80190bca04bc024827700ca130c21081a104c64d24ad392430e3a145413a867f04e2366c1229237108a06c428d41a18ae217940d0427788ca179413b42718e7e083e2e6820e84c70b34887827107e2098a13bd09f0e7e09c2139c4651edd09c672d82638b9a3032129c4b50eb9009e22e80270c7d045e05a811720c109469a482512485045e08b8e8684a31454287820b8c6e082a127c01703ad082e31e9237076209aa08bc117002e02cc77881d784c642b208bd0611d0e42bc08b820b220602cc0eb420b8432006408b820a843b01241db420b856a179404988d90b6648ac4bf90ad0e4e0b6c9a98ce504160c220a5c2b92691045e85581170032052c2198fb5103642920a5c0b31de241fc0a581f191b20af20a5c8bf003206a41274117803202cc0a59333022e10cc7da87ef21563bc4854873901a7034c81741178032052c9998065035221042f28631099241fc15881171b363e3c7aa851500de48dc165821d209a4cc41c68db4822f02cc778907f0ffa0ac400c81a902964ccc04988d722ba07c42a88116849f40bc1378f1c83e33d8c7c6873901a5052e059814b1e2207c4868414b83520ad40a584331f6a1fbc10c81dd1efa154404988d722ba15ec27a81731e8d08660598ef083bb0ad410c414b856a15c40d480b320fe052c77f8f7d0126236445f81dd207a0b54931414ba0fe1ff40d482b5099202cc10c8ebb0aa20b2c10e8ed90d320e345fd814b1d6a26040978b9116c1086642085e509760864049819111a2115c40a41d79e22021482641a183ae07a440a849f0d71006605a81a11cea06840188019049e3a44745817502c6391472380c50166273471e424f834200c400c824f1d223a2c744873304a213fcabe8af515e23a24a98878284a33a2c05987331c7a0b6c68a815d1c8d093e74381a181660684127816302ea4194ac18f692b9e3cba127c1a1006200641288253049e3bd2129c253006200640d082510e6609c2128c16302ea05ec413825084e334dc4b68d5302ea05ec047809300820ac479a426d896a541a0d0c253034209b483290631dbe119465c905f1e5e012409781d91fee010c0ae8e591ed109b60d0829f04a50686018801903423bd485e824f810a40ca0d0c253006200640d0824f0b8209b4138909484db3d0c65c90b6849f12c42328049025e17041278733212a339c4b6886104da0764816424f825e01242328efb21420764808925511a23ba40ae8f7a8343006413381a1049e34dc138c96d10c240c465c8f288343006413384b10b8234dc4b6896b1aa623740ae81730342485c04980010562455c772426d9d9a40440428fee84cf1ccc3a290c284a702cc018906104a63bc4131d02f010b0b6c260869d0536218438588df0109094e00c90ac84a33bec85e8f4322e23dea127d3b5218642f47a1824f216d06869da8efb21863dec85e90b70e8a068499e93ba849f1d1464b423d836e30aa11dd0611e123bc210cd2eb012500cea1393f3130900c6019803120d102066709142806700c410c9061049e08f401890630066086411d90611f5617041ae8edf035602040ce816d037a3da42ab829f2666575c8358a1d2af108f610c8031047a4184127c0af035508f6019803104760d742b885eb0a9a41842dd8edf010208f4835829f266606aa11dc03120c206ac05a8219806239d411d8031035600cc0188219047508f6392823c84331704258846520be086426b824792da4c2c80f42198e6e0864228423b8062418210cd33320cd06ae2398dfa820b1ecc2304031806600c408281ab030600cc0188105035642ac84381791f8a08647bc85fb206d08660b681aba15612c47478465213e06ac10c8fc50b9208ec7bc84731c2204a49fb423b9f8a3a3c232909f078608ec3998745218e43049998e1124c2234446e8b7713d23be211dd29f12da354c7e881671e8108660bd81aba1563a3c232909f210e1d6c0d58fc50b92105c04988d71aa624244b681d1253e42540ce8745218e502477c41ab8eb6421c74781631ef2155c81b838d17f605d47a041298e661d148639333218104160188129030604120cdc2b3053a409a082c1050356066c01980bd08e6119439f8ddb1bfe381c2e4929f12e225cc915890d02020b3c7a881911d3d04160198031025206ac0c18fbd20fe05b47b88105205d06ae01881790253066c05f803102f604a20acc9ad0fb904a611d81ab0066066c10c8e151d26119409890a311b2131c035812912fe47ac4c9862d219605645c2423d963255e210cc0310bce06ac39f8219006508ee0cd80b8836b48ac4bf88dd028106ae0cd8033006202fc0b1817b1ee2155c7048e87056a4984468913911b222fc817826f274d066e0cd80af035600c40cd80b5030600cc258817f0b824d5c06f8973121a06d43288ee5140a409a0dacec1140a3e820cdc1ab006612c40188465036a08f42e0935712d6259c05d819b04763a147238e51098e509c2849348833712c42e0935712da248490f83a50e7e15c40b3819b198632fc73493a129361e241268e910c5200540fd8246849b119447f8e84848f12c431189b925b5))))) (q (q (q (ReplayFast.packedGroup 6 0x6c3a8874f215642b405986971d0e0ad46b18d5f1de2109c83f801f1fa205cc79d401f91b206d4468401b81663a1c778824f1de242a474390a5215e0024390875321560ad400d804b003e41fc0b98f3b1fa232e446c90a7117e13242f28841035207747b890970aa2025403281910b6216bc24f810f006e40bc0fa81e0803f429439087fd01a5006e7788e870033175c803400980ee006400b8009003602cc04185e320c2007c0d04083816a01dc73a80830032002403b8017003e006400b800901660ba4041807720d6418c80f842909662a340a0869d151e25b4797853b02ba3da2041d06100ef006400b8009003602cc03b87470106178c0d0c2e9085217646164083816a002403b8747003202cc00b82e901063a2421485d303d630b2041c0090032005c05981a100ee020c0d88ed51de621844b68a8c8363021410c9030810702cc03d8e9100961d1c85b81411e8604bc0ec81c280ef02d4059808303623a1c778801901661104004873110ae02141078211037609ec03b42118582005c42b821105d2412c3dc8c30841f41fc20c81ed8562253c04941b1810602cc0f68ecf036239020f6c1a10012006404181ed1cc21cc400d84c3248618b42608bbf1cd9020e04180188343068428681a120c107be15880412835068600c8017001207bc1178747016a05ec0598465034238fc7838ee70832045476b41a188ca02d410781a11d0908be004801903de05ec83f8419016a02cc00b822f1c823c4c39881151db108be004801903de05ec83f8419016a020c398909705b63c24472922b061252241d641ef83de02cc2328eef0032005c00481ef08ca02d4742820f010a119481f8219951a25b44b58d5311ba4c648ab420f88ca42820f7c0b31de2006405a81ef1d0e02cc04190970476120479d41ef803202d400b815d03da3a8c74a8eab1c963c242a888e7068239b20f6c24f003106c692a88d9117e503c76c411780860aec98d925d267d022e3169242803302d404590690116006473a829f022e119482f933320d6055664d901e822f02cc76f408b803200243a3808b022e012c74785d908ca427c9ee827b016607649998ef903de07b48638bcd18b20b6c84a82fb17c5045e045801900123a3c3a3900f00861764338878081170064004808b0bb202cc117408b8032002423281170116012c0aa820f266602cc0ec85d91df604bc2598eb1008233520aac08b00960ad40d8933303b205540978f43008214e2045c08b04324ccc05987471d9a3bec2ec84b319cd022e3a38245266605540459010848b11943a3808b2009045e00c81170032086e25a875d03190866232820f81663bba105cce71fdd06c625a809d08ca088a08bc47101663bda00cd061016a42ac10c8e87022e002400c87f702f6429200cc0190011045e743800920fe1fe400cc73d01a5002605a800900323a4c00b80b31dfa41b48658085207500660d8811700121abc65380190a1a083c14f41b18032002408b86af194e06c410788f30362002400b811704160062107c065098610842f282508417019426184210bca1abc65380b32486117428a850f041624740edc1c3010a06320e1c471218506c608b84651d0a045c00480b308ca005c8508eef0343119406f414b85b61ccc92a916b11a2095c46e807d00a6455a06fc0852059002606f906901be002408b80191cea41b40598edf0296143403284c30842179469d81a1053e4d2492185150a1e18f431b923704d6076c3f790031fa22364a76906a83433ccc64d8f2682970f4c286414189ea173417b40df822e006406f81411b36119485a909f21920194261855d20ba178c6bd847108ba117c86085150a1e06c20a0c1170166050423290a31d26068477e41418032179408b873f01be02cc23281411d123a146608cc51c7a157403284c320ba11c4746933308be3a449f2863d05b630b4096854316dd050608b84650032179406f80090166083c2ae814b00ca130c82e81411d62337411588d90b6611c477b93492666117c28a81c31df505062ae84c320ba019421085e502824d24999815508be14542878d7d036318f431b81b08283086c122822b11b22344238922b12fe23748618d711aea0502122c4711e7d086e25a875d056a1cfc4ae81911e5201041158ceb227623542a18535001623b20a5c0b30295083e2328f3d213235ac6b38ef3045623644688471245625fc46e90b302824ccc85b41c38c7a086a0d8d23703860ef49b3414b9dde12d411140df8012045c00c80df219215c49de84ff08ca179484f81290295037e00481170166037c749873f056a3d140d88efc81bf002400c85e50ae213fc08b873f0166173463884f501bd076ea71955e83630104677414b8b9a31c2004c17303620064004811720da143403284c3084234ec831855d20ba11c40a59066836300248348009022e057473a905b2006024c46b915d0b9a1fc47b441a18706055499990ca801305cc00490c900123a4c004908b0566045c39f80b3025e01240498d5312da48b477e84b509ae0e0c0d081d90599002608b80b3001239fc8438ee5096a1d748134009801206c40ba90b48363006408b82b30e7e179409782cb181a06862a18b688013045c00c8009210e1cfc2f2820e801306c42b884ab022e04bc02480190166098c2a8824503b206849ee82b30ffa) (q (ReplayFast.packedGroup 6 0x8ec0bc84731bb6075c6e381ab012e37c42ed8a0483af01ac0eb81de83c308c469b41df88e608ec0f0822f02f2077a117c473048608ba0f0c4731c2606ac12281e11b75091611784730162090e2ed8dda845f11cc04b844f045e384a11dc4731c1617342398097035608ec6e38a051be108ee239844f04760dec709423b88e6025c117c4b3275a25b44b8921f124248ac4bf822f1be108c64b8896b12fe089646e8224845f025c0d5873f053a0b5c9d0940f27b60c1c32a81f284471c8c08d421b8566086a107c25f041d087690f892112fe07ca10dc835250d07ce8a3949b0f1218a49ed81f903e508663a786ee841f096c0f9c423276104be357909b00ce3364851409788ca025c2398e11025e083cad581f2841f04bc23981f3017a057c4608017041d084614c8be0841f06ac6e38e131c1637fc6ea8df1096a107a029c733096a0a5c5df8053078107ce097847303e5077e0ef81aa83e706ac00b81df9b8e36ec70980851be104be0ef8473025e06ac00b8e130e6602c46ed81f31c1637c416b818302da37fc9ef8dd483e706ac0588ddb002e384c39984b327f625b44b89297245637c4a4b8dff02fa05ac6e691351ba904be0d5847303e601ac6e08df7021238e44c9812e83e7005c0d58dbb1c2607866f88109821207820f8c73328ee42520f3cf571e3e0d8c0be8fb283c312cc3998d68821f05fc0b6810e83bb17542e48f1680a7014c5ab41db883207ba0ebc9932aa105261c681950292237c981800d0016472c1484145871a06540a241c1819e51fa0a2c69d05ba0dbc46f88f512420a4c0a241a1898606820dac7b10491028e34c80a283631cec96741a1905e11720aac195147d054e26380890a3e143c9c341058f6a0412051c551054e028a083c1f30e5e041a0a5c7210e7600c203fc55100fe052a067c8dd019d05466a988f528f2023a0a5c69d054a0e3423f9300825f11c471b40cf833a04bc06741438d3a20b209dc8dd05ba508495b412f96624da2036ce1b0fd201b2096c4b10b762ce2051c0a311a50436478926c819f1534aca40a3871a24f2041c2a707b901de0b284fe80cf215c3a780308037130c9218065126100662b493b2801302cc05a801920c2006c0048e7502f601da00dc0b50032416c004801b00ce1d44836801720c23b7c25a87211cea176426b896d12d6354c46e901f08520a947a440778e42418c0a081731e5d019e05a801920d2006c033933320d6418476f81551ce9019e00c835c80b309ec8fb401b80320a7c83040198166006405a80090036019c232805901063a1200dc067003602d4479401b80ce006c03b817b0852058c05181db1daa3b9475b94cd2085028e158829b204d01de0338009002e23ec10d891c80cf02d47438ef103ae3bc400d817b0012005c47d80b51d0e1c8483f902f021a07c202cc04b03c60762015c4b104d9006605a800900ee006443f8e5d016602d465f8cc31d0e39a42278721038a38f425a82d500ce3a349998e910d3a503c5df802b233a0f043d4892322c618b412183f500b2095c12e89111256490c49f8343043a0c242618955133a39147458eed019e0f5499240679c7a0b540fb8e8704c2079c61188fb00b7005c7484019816601dc00480190146016c76a8ecd227a3bea02dc00900ee006c00c80a308521c8402d812d0ea204bc04290112196019c0bd9088825f3fbc81d806702f6409a096c12d010a404469090c2825b40e47f7958d2069016e0048077003602d400c80a30ea623ec17682c90eaa05ec02d40a38e42005c99988fb031a1a641298ef722a23b3200cc07700121c84817900700324ccc89e90ac80ef02d4a8e8009016601dc2328083a05a3bbc25a875d010a23ec00b90a080ef3bc484b902f200e010c34f40199de20064854405b90ae019405a805b0e4205d4a87809119d601dc2ae84c320ba10849a492430a2a19ec33e863d06be48dc0968389067a1e945b5407791a2237446c897f0b6612d403b81c129be339496a859302a101de2e090bc803702d400d401f88ca426200dc0b3003e3a24779801b216e0214818401b8036007c77984b51d12002400b823111f5007e00d846500121c8400f8e3d1d0a12d403b8e9105b6020c05187511d26174c3a48971019625fc74584c32486037e31680d3a7b639a2051c01b003e23ca041ce9105b612d42328e850e423a3c03d8e8b0986490c2e6862d0286135a03dc4b5277615340e0896a80ef006c126801f803600243908077003e3bec03d80830966119477780090e420124097891d0ea2076477e80a31d9901ee00d8efb00121c8447d8697084e3b940b98082803f01dc00d8009003e1c8403d808502823ca203dc1411e85007e00f807700360024024812f01be1d4406981d900f6432c0a5901280f7086403d40df825e012400d80090e42034c03281730386037c158861281bf489c9ec40d388ca037c850401f803612d403b80090e4223ec3a982b5003e034c02081531e85034e15a8cee803f1c84024812f003e08740ec82570cfa04ec80880ad0b76490c26190bc803f0ad423290a11aae356c00f809280ef006c2328077012b10d4777408382823ac203bc009002e23ec00d8465096a01dc999822280ef002400b88fb0436006e05a80b31d0e3bc41278ef11d0e4294004801b0e4242ac3fb80d28037002439090af214a) (ReplayFast.packedGroup 6 0x176c105404d805201ec0458095012e017c23282b50e7e023480295271aae356c92a85db11b2235c67381170b6648ac45f890922ba11e425684b3096201349ce87892142426c1d286071172428c3a78841059240b460b81f725a60fcc99591a30fa227843db8ace8193176c04b805f08ca04840a089791172007c0c8895d2145025604b805f00121cfc7cd844b0c2a340467e9255098e4ccc46c8d531e6e117c22e8fc70b6625fc4b6862d0a1212cc34b93532aca52d437b9095036234dc3c487d10c0e0b64418944b0b6e14d47e089e11a8216147ab855901921372045c02b012d01ee04b850d005200247d585db053e4ccc8358247275901ce16d92d503920c22015c08d03e100a604b8029012a066c004814b011601cc0698155266602bc0158ef51daa1a6414e8ec103ba4a7c7e9896d243e526c3c4822d053a1a644b689210622487ca4d897112fe48ac16b95c30c52525c3d580cb0a9a15542a9822880e7022c03980290296025c004819b008e02540c180d302aa113c99981d9015e046403d8e351d8e3bac2e4929f082e25cc48681d480f7025c02381d9023202bc999802b089e060c102864d00f6055c2e4929f12da25c44b9921f124225fc48681f30c5e3b4a0abc18321063b74a4a816d1d790556069819b00520552069c19b0436022e04b8095001200a40a5819b013a062c232808b01a606ac10e81ab012e055c99981868357025c22593331fca3fa4af08fa881a7078406994651409034e04c905301a649e4841816b1ec9055e23290d70d6e055a045c18b00e600a40a580970336011c04a8183041a091404585c9033a4a7c5028973121a06ac99981d9205604640e941ab8b9206742328e9f0355022e122818308ca025c84182b3011641049999056848b060c04b800908964ccc7dc8fe91f5208d6050816d1ead08360cd8183031612d4014814b05b6083404c90830566105c04593e7032a05b47b2420d831600a40a581e1812e00247e084b503c1062e0c58465012e0254014814b20ca417c0ce929f266625ac83588dd06de407a03dc07b012d046e057809680e701cc0cd80950236119404b822d0419046e014819b029601cc08d8235012e091494f896d12420924a0786428493025c0578ecc848b025c0578ef4846b066c039821b812e02bc76f411b812e002403dc0af1d8101ce03980950052052c08d807b033a4a7c4b588dd26d211942e4809d0435089604b90052666404203dc0970012112c999818b1f8e01ec7df421d8b92067494f896b11ba4da410dc09708524ccc11a905e8237066c0c180950052052c08d80728317025c0048faa8237025c08d9333096a062c2e484d7013a025c999819d12d623742149368831712d404b80091f5607847e3411b896a025c004844b0b920674ac984d708ca25cc82f890d1d3d01ce014814b0336025403984b5012e00248058d6d20ca3f04157846521364ccc85e82db030642c448b811b27f501ce0149083012e00248328fc100e6062a0cdc0950052025c74584b1048639440a58e75253e11944b8896b1d0a25fc9998e91044a38f406fc0df23d5063625583c48317022c8194155812e002422584652136172423280af04690256014829f11e6025c057891b0b820252080c155012d034e2ea873f043500a60808029012e066c2e6818b031a02bc232873f012e3a149998e9123d612cc9d6862d12e225fc06941a3812e02bc728418d8336062c04b80af1ce9062e04b85cd03461cfc10e818d00ca130c999845f0c5a062c11684b3275a25c44bf93db0c86025a0c5c4b5140a4d5c4b8897f031640e210ec09703e3002405d41a3812e1734232905f00ca130c999845f20d618b49d6897112fe068a0cdc09700123a24831924508ca426403284c3266602bc22f90b71de618b49d691ad03150636232823482ab002430a4101805223cc48f80970b9a02bc14f809588e255aa014c243005204042328097015e0254232809702aa066c0f893330bb628140c641f18bb608d20cdc0970cee112a0aac09707a6417a045c73f05aa022a080c029049a025a014c243005207c2045c101048a24aa014c08b012e3f1c83580af1df6176c014408b83061c9404b80af02aa022c7608ee50bb642544b8922b08520402045c097043a02bc0aa84c30336022c04b821d00ca130c05781550336129c043855d0922060c7d98cfd176e537c39187ef1f921784238858d02fe3f0c0d092430c6e1ab20cdc183033505567d58edf0bb64eb44b9890d02fe05b479781551ed10876232818326fe0872045c09701161c9425982db031626d44bf841511ce25c418492d503924d5a111c467203d087683e84651aae417c2258097015e176c7779095176e088a0f8c243095e09241029517089e07c432692491d2239d484a84b312da25c410e8e6883e307c40e14249895e545c1248e9083e3090c9248e751d1a07c473442498966130c04b92430c5a397432e8e74848b23748b194bf26f5090e00480968477025c05a9516821b13d4090810d226908c620b8f7f282507c684a897112fe1ccc25982d727b60a749d0865503e108be4b588dd024213d41188633000208ba118c96b11ba25b4475812109ea4a14319800b045f455c82d41dfa91a455a0ebc73320bd06ae2cf905a812f11cca498473012e06ac0eb8dc7096a077c4378dba83bf))) (q (ReplayFast.packedGroup 6 0x3eac7df82db030605fc0b68fb31e3e3d5c5e48fc109861a9c1748fa120b20e84108400f8072003c04e81c5018d003e0078029002e3a440078029002e006c85b8039013a009c390901120d6099c3438013217a06742e484b5006a3d0c0be90891d3e240c4b789670a4604b201ac4b509ea25ba00dc0390052005c007809d004e1c84808906b04ce1a1c00990bd0306422481c80a102da3dea009c0970052005c23290a100ca12a40438d7f20d61abc65384c32692117c35390390852143c31b916103ee0a5cade877d058a1ef440890890d26579420b82570d2a0624181400f8036011c01c81c50bd6009c399803508ca02740148017012e197c83281d7033a044c0678065000e003c0098a1911d2189494281bd0a123cbc49884608037014c01387330e5e41b4023872b0072119401486af194e005c04b865f1fee34f40eb90671cea130c2549349203e143cade8295058a4674827905b032a248c7b48eb3003617f47974047808e014e0138733096a3fdc0a1901e808f011c013873302da060c82d80391ed2051480f4047804e1ccc73a402780a6009c0168047004e00e425a809d0052005c85b8e91202249e49fd8f7b12e205ac91590890852505a029c02700de00b2023c053008e01be01380390052005c0a7901080a7009c01640478072009c016809d0052005c74890110852176c0c1908902fe03b47a1402d805a00a2013c053004e00e425a806f0086011c3b0906280df01bc029c027007207140398053245e01ec25a84d700fa0264819407b896a418c0e0906480a7009c039803900f6014c01c808b012e019426184b50bb6117c3168bbf206249e49fd8f6102d6006c1178f288117119425a9099205a4fec03ec297088d014ea8b8e690986014a03dc4b520c639d493c93fb1ed225b40b589210446416a039c039096a39748048ff724f24fec7ae897102d648ac18b4047815a495415688d911a248ac46e8072804f00e425a8027008e050c2ed84b519ce407a023c06f004f00e40e2809d0052005c03d807d004e011c04581830bb60ba421480c9087613442f78c248193025c11084950052026c100408b9cea02647454047812e019401484b5013a005c26184292692117c31692bf009a021c023810f006d013643f804c804f009c2388e8d20ce42e40c182db2b82194c842402780fa23cc014809700ca130c043817f008e005c0b6802680fb119425a8e8520be060c16d907d082e0aac9f3819502da3dba03dc03908ca12d404b8e5d200a3fdc0c18fff0132402c2618fef2486525c316892b12ea4f6a037c03908ca12d404b90050bb6135c4b6896b1aa6462c791806f201249e40678f5d0036402a037c96b11ba00e47f7836f032a05a47ae40698052005c0348fc68073090c01c84b50052005c7e38f9b02863e8201cc2430052005c7e38039048601a63998faa807300e41218069096a00a400b8fc71f7e3f049dd896b02763e82034c069030600e41218fc11f563ecc11a8fa080d3090c7284039896a00e4261809700ca117c31682430052005c7e38f9b1f422efc7d5404d8052005c72e8e6927c63a4201cc23b089500a60148097007201347478465213e01a477c847121824ccc8638109206d01a60148097007200247e285db009a3a3c232909f025212d426b896d12d6354c49088dd044e40da026c029012e01340148097007200247e285db08ca427c09484b509ae00a404b803900123f14232909f025225cc486806f24f23de40148097007200247e285db00d205ac84340698ca201a2037c029012e00e40048fc50bb642d40c19087035e19447bc806982ca3d02026c0af1df100e68348029812e01ec00480390052119415a873f011608fc026804b019601bc13d810100d2131c99981d9269247ac08c810b0bb618f403e8f4325da4d1446c88d71aa616cc45f890912da4a7c26b90bd08f606e435e90391ea21804167862f25a642240fa919480fb176c08c8097001203644bc813903220d1c1738f5080d3040404b827b0196012c232823f00be002401c873f214201a40648f39268a354c4b6929f213650d403e925324e503262668465056a1cfc020918b025e236446b922b12120322037c02900f6022c0268103012e017c232823f0196549c069800900721cfc08b8d5312da4a7c23881c31e7e42e49c3806f24a650d4a6c411780524d1403d40d38196549c26380d2820700a403d808b0203040411993ac8203176c065c0970012112c08093331f8e02560848fa0809b00a403d8465011608fc04b805f001200e415a873f012a0134081933323d618f4065822524aa176c46c88d719ce045c91588bf12124ed43f781331e861c749548f5120720b3c0fb92d28267025c26393490a2a176c8f5863d2666017c00480390242050451f88b903aa42dc0c890cb081a3d4494085e1072609aa081c04d005201ec04580950196052c014807b08ca08fc04b805f001200e415a873f0bb611c48068f3f2186495467381170092236425887ef245642e4a1a938723d601bc28a835f026601f412b838506fa45ac18582cf083a3d4486285a10205052e065802900f6022c02684c7012a034e15a873f2316354c4b6929f2316235c48488d92456025c02f85db028228fc23888b903220e0c0e190b312ba42e2065c04d005201ec0458095021212cc03d873f0052) (q (ReplayFast.packedGroup 6 0x6c85b85db0082462c9ad8121021a23542a589791ef63acc0c89285018200aa00dc01f0052005c007800108ca42849c38509004e176c00d93b5217a00b47a1816900663dea016c01f000e00a400b800f00021194850938700362d4c85e80270bb647ac31e94c702423dec4bc8563032200ae7a8946302b5006e0038029002e003c00d84652142025c00f91eb0c7a131c09a805f0112009c25286af194e157481c849100563d0c38e816910264aa47bd8181203a3d448448687291d00ae2ae8029003e009c2ed8007002e003c00d800108ca42848f5863d098e462c09088d712f224240c881d51ea2107417390cb0bc24b0a013c0970012003c06e8028800311940078007000200a400b80971d2208b4850401f801e00a400b80011df5006e007802c8027159c3f6400f8056007c009800f096600d4013801b0e66042484a8ce712da003c6a9918b000e00a404b8fef1e52187413d868300b5006e00780350056025c003801f270e14248f5863d0c6e017c0828013096600a43578ca7002e418c80f803920ca2d4c0838cb920da3cbc02493ef0c3a09ec0ec801b0d06046482d826900fe06447b486691ea100e604b802b203e1a7401a8007003e47ac31e8637270e017c08280290d5e329c01c85150a1e1c84397906d007e3fdc13d8c8d00361f0c3be923925520d7c402883d0ace1fb41ff8f50807f025c015901f0d3a001c00f91eb0c7a017c082800f00521abc6538043054200fc047871d11b24aa445f95051ea100fe009802b20c600d40078043011e235c8ae88d512ee09fc0138007003e4e1c284864d00521abc79780eb0c563e8c090857d0a92183492b401f8a1a1ccc00780970012112c2328013011a12cc00f950b14f1006e04b800704f600a43a887bd1919004e015800f096600d4009869d0036172401f9387021214240238ff700860a8404888d911a2354c45f896712da43a494f82cf0de2166c7a840478052003c009802b006a006c01f8109012e041c8368817000e1d449c385090b920024259804b04f6076464687bb02161f0c14a813902d2024c9628f68807f003c232905f03ae035494f401b80261a74015800f006a119411f80970112001c01486af194e006c26391eb270e042431b906502a614542878501103a00e4390872f20da1ef42f0803e8073025c01580070bb647ac31e862d001e119411f805f096600a43578ca709ae25b44b88d5312fe462c37d8f2f059e1c7412a401b8026003c01a846520be21844b6801a8027003c01a8465005612cc00380290026172480f902d0e664a7c0838ce712da40ec7f7805b102e2172009c035001e12cc01c901f0bb6004a01cc02b012e001c007803508ca40b49c384c7047e00a425280890d5e329c80f90331fde176c0a986a70a1e012c13d909512da011c02d4035812e00ac004800f1f560254225402b812e00ac00740138e66339a007c097006a02bc0078035012e00240d184b31cea3a2439993fb08ca004a007c097006a02bc01c804d0bb6025c01a84b31d1639d439984651d0a131c9a491eb0a1218b473493db135e26d44c38415284e003c0b78e46809b00e401484a5012e00d404484b3000e1abc65384cb015e1a9c6628e751cd21ccc16b84651d0a4d240a991eb0a1e18b402693db009609ec4da8415001e011e16088f88073025c01a8009034500d62598001012e38f401a873300123b040238ef327f625b44b888f524560194029803880cb12cc000809700123b0439993fb12e225fc2328eef00ca130c22f862d27b63b52023c001012e0024760873303063b9476a949502da3ada003c007008d014e04b8009000205f40b58eb11d6e03d49a1403580023b7a003c29f0e6612cc01a805300d2009c26b896d1aa64a5c47a88612316016c04783a50006001c8188d231a4e3ca40b38f6102a251349a591150a76065c27984ed231a1f6434d875e80d30a7c01a806912da354c430805b23160604794406980a6006c14f405b9aa62184a09902680a700d404b829f0012000422580951d8100e677294971da900d600088f302362472009ce8512e225fc06f400f8e66199c73f4001812e0004046809d03e100060008097001e012c014801700121194009861d04f600d41618237007203cc0ec90a0807300040078029002e428404b827b0052187411b804b03b20de401c40478052005c0e140358002016c01440138052005c0e18001812e003c000827b0052187400981c5009600d41618237008e003c01480010c3a025c13d804b006a0b0c11c81ff046e57bc00b864b0d1a1994347404783b20de407980398d5204e48f8810b269100d600981c524e9006e2ed9094800311c40009067010a40d2000c013096a006c23890671d1a42cc39993fb24f200040b28f768003027401480170852004c01384b512da25ac47588dd26f60294000800b032a00d40b58f73250a3c6a01ac973121a25b44758035250a3cbc79484491e6900d68318f3d0ca24202013c1c50baa491200dc01308e2419c74682db0e66060c0b690851eee4f7c81a4013812e027400980090176003c04b80090896012c25a8fab00d2173426b896d12d623ac49088dd22ae0004005801b09ea038c238811903b23f0a00dc09700123eac78f816503ce3e82009c09d012e002405d8029001e0b0c2548087012e0024225809d002e) (ReplayFast.packedGroup 6 0x9ec30e95dd09b6301495485f11f0616c496481b48117022c04a415f8ba24d6c069414d80d200a4081817d004e02ac0cb833102ce06ec06d800f012e1cb416b829b048223f408a80dd11a2103440c943f07161dba045d13d0115040e034817d017d01f689e802c80d304240898069005203b40078179015501a6084806900fa02bc0c7407d805201a408980b5082e17440ea89050202034c055800f000200f427a807c80af015c08040a581be003ca15809680d301a405280e3815e009a052c0ab005201a4013810102261354482892108ee02948c74057806603ac12f80572b750296089800100d6022406d800f281e26fc01981f50586187424d407d8d3a0b5c0714069811a063c08481130562024c46c88bf02be01a402f82b10156003c0ca89bf029a07d415b406982be044c158809311b222fc468819d014a381c2218069032a28cc95b807d071654e4081415f82265344024802900d60ac404988d71212174474f81911ea20b3c0af419d811a066e03880be8293052400d416185ae1c9c2d9922b117e452418389bf0c023412053c033014e003a0a4c18b029205cc0a081610076025c04788d50ed2034a0cbc033227a003a0a4c0b10292009a071c8eb12424b340714149803602ac089814902820424158926111b22354069800f117e3acc27a89bf0022054a0a4c1490281065616b9197000619b20a4c11302120ac493088d9117e003c1b18148831702c401341798e4e4b84a11949682ef0a6c01d84bd0a9a48749d580152321016630e805882e3005c076414b812e044c3fe800f02360dc404140878b52021a0a2c2b30609027620b87fd0775021e089882b087605149354085a2be15ca003c0850156005c003938b0012021a02ad49f07d61242003c09d000e05c40434007800e042402a809d010e05e400d81770226003c06984f5024600f4159808705aa052c39e80dd0352025c18d818b11d105de04381770139062e16a94cc80631c8439e8030828b1fe43fe810680ab062c0898145000e054402a80df0212037425f82b30e7a1064376800e8317001c02a819501be04240c5800e832b060c04e418b9b2e006a0a2c145000d062606d86090065001e04e8007010d03e627a954b1fa10326004810281731a64154923c80e711dc039409d810e027400480b8810f00a40648017010d02f615a88b0810f02140558109031202f404380ed01f2062c08940f9813a03e20c5c01b0ba2025c3f88d9f035d05360a6807a8313021c0b29274817b021c0bf9274810f034c07680870242042400d85d109ea255c0c48097022605ac00d802726b611e43ae800e810f02f4076810924ea021c253818b0992128c0cb816d01d6003c14e9091032a0f5c08d4197a666490c06d800f0e021c3c9b8829d05aa026c5f3418b831649d20cac0eb001e037416a95fc8317048406f85c502da073c04b40bd813a02f20c4c417289104be008928481930214055404788da011a04fd1b70125021604280c9005102162608109010a027c00d8183001e044c0b6869d053204ba04fc085013e034c09081090ba2255c04b816b02261944482890311d623740ef418782d6044a0afc417056207b404988d911ae48ac4848312813f021404f815b82fe006a04fc109010a05f4089841705b6174404f8165012d055e0be8112827f13d4069404d809a4032064c08502ee0214004809d1b0e04240a081c5010a023409480c902be025a064d08d11be24844758113027e0c6c0644155853a003a042c027021202140074153807a4c1a0a8c01700cd053e2c780d082972634153899f1346458c75995588293057404b41438286051603880cc828700a40a0c009020104ee062813982c6025a09ac41705560c0a099c3f90f5904be04b8149001d02d6092812101690136a07804c825b0d6c3228bd881cf04840734129803600a40bc802680731ac401c40c99e360d8c06440018002221a08dc00104dd045e00083188227000483f410f80023f7a086c0011ca9042e00090fe821300048304107800243d2082c0011d49040e0008e248203000470440f58002357a079c0011ac503b600090aa81d7000484b40df8002429a06ec001215d036e00090a881ab000477840d380023cea067c0011ac1032e0008d648193000479540c780023d3a05dc0011ea502d60008dce815b000479040ab800242b2052c0011c55028600090f2813300047f0409780023dc204ac0011ec5022e0008f5e80ff00047c5407d8002375a03dc0011ef901ce00090f680df00047ed4069800237ca032c001208d016e000903c80a70004824404d8002412a023c00121a500fe00090cc807300048374035800238b2019c001200d00b60008f9c80570004792402980023ef2009c013004f0004743401f89861574248401b80024292009c0b52bb611dc003400f800240ba003c001016a3822000c001004e119400785db012e007c0038029002e41ac85091eb0c6e00ac7a1804900264fbc30e827b03b21a0c08c82312111004e0038097003e017c0148017001e00040138465214200ac7a1871d23d618f431b9387098e006c85b906b026a176c3578ca70a2a143c954903925da3d4414d88fd1d520ffc1fc80ab11ae54e4865915d1ef61d4406d934b0f7a1fbc3be9239002500ae0038029002e003c000802708ca428400f91eb0c7a)))) (q (q (ReplayFast.packedGroup 6 0xad4390874f22d2036a070c109000604040b8813111b248ac2d982b500c21cf40a28113001e1a6486d817b0035018602480df0212000c080803b011a035416795a901d6018415a813108de236406d85b3001e0b5c34c80ab000a06b410c80dd0e7a436c05c801b0ff2044c0bd8005800a00a2030c02b02110126084858f001e018405d817100920b5c05540bb8d5e00c2024c00f0212000c0808171009202aa030c00f0212000c08080610176044c14d803b01e603d404888d911a216cc915897f117e44e418394050612027c12f825b04ca0f9c01980db01c21a6405c86bd25a61f4c3c4801103f618444c78947127e0e540cf929a81c305c407680ab0582187434e8929180a037205dc061001e042400181010076024c05d80b902e202ac00281770052058c00d40bb853602ec04f83ab283502ee45f88d90121027e99a828f01561a640b84093874a003c14d809702363614a1f88d080c3003c08482d70156000c0808061231e035426694d480c3003c2c78003020200ec04680d500c202ac0b880b901260b3c04f80dd02a2036c23780eb0ad63d4204fc109000604040558171026223642d9800f0d32023414d90db0ff2006c089800302f602fa049c00f0006040401d8061015605c405c810905361a6409888d90b661af43c488bf2456163c07980f521d245a4183940506124b4c147825b03f60f9c3e98611131e24fc46280fd09b21462024c1770092006a030c00f0212000c080817700360b5c024c0050052042414d8003020200ec0bd811302c6024441c8096805f042c007401d82e202ac076802b060e0c0c396801d01b500ae0b880ab05ae003a00ec61d083a105c06e867302250016046802f00070354044805f001203fc0158017099a344c0768029019603cc0848027056a024c46c88d111ae48ac45f8909000a025c00e80d3009201f406e806100361544acc84f309da000c0c881931b46003c167943f25a207d40fc81fb0cf20e3c1b092ae80070354015801701da017c26680090052042407f8027056a024c46c922b11ae242403e80dd00c2006c2e8915d000a025c2a885790fe6566427684f3003a034c02488d12272245407980f5013e051c0e88119024e047406080110006104407d81a7063a00cc10982170c0e096203ec5dd0e7a22e2030c02b002e001404b80ff004e042407682b5001200a404988d71212234489c88d9117e0184089821f001e037c92880ee80c300ac0048029021203fc0138005012e03e400ec01701da0ad404988d71212235475988d1227223642d980f301ea010406292c702424a1406f926d271a006c27b84ef01ba17844ae8841032227bc0e694850906156c2068113103622cc390874f13da1afc30180da800b03fc06a802b002e009c08480ed056a0024014809311ae242446a8eb311b222fc02f801d0036001403080d300fa0b3c968800e80c30354015801701fe009c08480ed056a0024014809311aa3acc00e801b000a174402f800f056a024c46b890911b222fc96882cf1b46064474f81670225001606a80090052017c002801103ea4a1415b80d2803b03fc06a802b002e009c08480ed056a0024014809311ae242402f816901a6048403e82cf01aa005c0138041021203b415a809311aa3acc46c88bf0196344c007869921d20a34019801103ea038418e804b00be06cc044803700c251cc00e816f059501f66d1869103224fd406f4007800e3bea015c00f0056042202cd4d301d100ae00480290056040c055824101b900ae08180690012016401580ed005202acaeb8115082e05bc089402b80d201642b181030012129440b816902de163408985b700520024015829b082e080c05d82d700960a6c06a805f10c20454482892d062500ae14d950d00fa024446b89090ca200ac89e80ba80b3040c0348059203a00240148103053601a4055809701be02940cc81131eb203e60c080d280b30a6c06a800900be022407680290156025caeb934505ae525446c88d527ae042c08985b3117e3acc12b804b229218a402c8601000a07d4198803701f2034a085c033227a02aa03ec07d021d040e07f802680d3001c03440ff815e0352033c84100cd008e011801701fe042c39e906681ff1d0c39a906881ab001c06a40f982424ac205bc10101be034c2078096816b2064162848c81470714094409584be04d203dd26f051d01c608f92c10411015e03880d30212047c02b405b80b60d8c03d408f8ba2028a045ceb302a501a606a804d803604240a4808b015e05240268069005203b406980ab004e010415a822b11b2235445f8eb3001e04bc4df408b80d2013409b84ff01da5754014813f0ba202d45bd8b79019a1d54455889f112a22942f5864d16e22dfc5c08b7d0b1e03fa034c04d020601a4076800f01560124071829d032e0cc402cc09302c22362026c109009a00a40a6806901c604fc27f85d1026e02d45bc80cd0be220643a8846b16f601645b282c5004d016617f82fd05e62dc45ae8bdf16d90136055814d005217440af854d29a2037c2a7855100be1abc02c804d040a025c34882cf01a6003c06d84f502420a6c12088610e5a495c07c892d016e0c22026c15f0aa25434045808f0d22236416788bf009a1cb491f803280b301a40a6802902be1534a6880df0996045c2a580cb0112065c160804b00b2) (q (ReplayFast.packedGroup 6 0x360148109000600cc025800b015600042758041001a1abc01580110226105c15881ef01221cb446c88d501b622fc759861d04f6003c34e80e70519004635784eb0582003c084802b0082012c14d869d0122236446a922b117e3acc00e828d04ae00440fa8058801b010408480030066012c00580ab000213ac07682b50456236446a88bf1d66003c0b089bf063a5102005c02901aa005c0b8800b00be042400680d301fe009c1e1822b0082236491588bf006200bc0898417007a326400782cf012607b470f809f017603741c5895d003100f601480d50016042402f800d01a603fc0138171002e0f0c018802f0226105c11588d7121206447a6403181aa06cca1a9025012e54b406f402f800213ac00181710016042400680d3005203fc0138041002e08ac46a8eb3001e0e941e1802f1e0a03540058109002e003407f802702e2034c11588d9117e0f0c00880c525a2025c1678758805f1a6406a81090456235475988d9117e0104019804b00be022407980f50196033c78280c100220314061803725124b4404b81fd07da0b3c1af869106c200c416889492479003600580d501c60354005810900be05c42668017000213ac014808d056a003400d84ab037e037ca1a802f0aa2025c0b3806d2a7100be08480bd02e1003606780cb000213e427d8d9101aa002c00180330096017c266808901e253241cf85890921002e00583ef001600042d3801b001a025c2a88171001e00042758029004e0aa4acc400d817e05ac005c0010052044c05f8109082e002c00d8077022605c43fe800f054e1a6400b80d5012e046c0a58083034a01ea005c0bf001e044c01481090016105c00084eb001a00bc0bf80d2805f025c080817101b2047c05b925101c100360b680be801700a40898109082e003c0b882a701aa133400b80010112037421d87f90016129c297926a801705c400b80868007081400084eb0052035400781f702120a5c00580d3008a000c013810b012205c446c88d511ae03dc45f88cb1d66242406d92d3059e32640c8800d0202017c090810901aa49b40e68097083a1a44052400d840a00ba001c00b000213fc014800b01a6000c0848045001a03fc080811f04be05c400b8205000213ac01e8189027a0a0c09b8b5e807b034c08f802f119223ac936816f012d00be06a8b7700ad003606a800d001e02aca07892312220a5c102825f014e085439080612baa180406e80b501d9002e001817d0015003605781008017003c084829703ee000c102800109d600a406a80270086059c04b810b012205c446c88d70d3203dc91588bf121243a406d82cf1932002c0b880d5099a04240148001017e02a4999807d01ba04440a8400b8cc6006a001c1090006034c005815b0226002c00680970052003c44b80df01aa02bc02a400d8016000c0b280d28017000c06981130556081400084eb0052035401380430122236446b895122ba002c00d911301be00bc04b953907160274006402f80360aac021809111ae457400084eb040a15442bd87fd001b05c4017400b82260aac01380430122235c48488d12272236445f8417040a03540b48097043e037c005800d03aa04940808f83059e024a006c55d01aa132c01385b70bba16c406e8841005d002e0138113032203bc00740038052000427581210226000c0808321008a039447788d701aa0aac04880e280070c8402282ab04be047c00580e5042623bc00688cd00e9000601480030202023c04a80d3007a047c040811302120004027803304be0c840058213001a004403a8f852a41002e08f8913122a23bc4679521001656ea027c005004e044c00080030202047c06f8109082e377404b803d009e003c07486af002e0b0c01580ab02da1a7400d85bf03aa241448388eb1242232c146800d002207d403840e98006001401381090202047c06f8113082e377404b80ed038e05b400d408180520254069808f01be0014013808102d6025a040c0030202001401380810306006a04dc103001d02062df92c70332020204ac029011e0014013809b02ae042406f8095012e06640028027279a056a052c15101b9026e014808f012a0424002802702e202ac0be80a5022502560028165004d023e08480fb013600140138095021204540748171000a009c0848095022a03f404741158002061a081c29d01d90256081809b000a009c084808f02da0252081c115020605c4084809b01d10456002816b004d040e002802701fb060c034409b800a026c01340fb800a009c0b2817d011d03e6002802681d305540028027011e05f40c180958052000c08080d3023e006c09b813f16c9023e00280270006015608080290226105c04b800f0236000402a80ab292a1a741b182d70e42575c396916300f603b406d892b0fde025401982c327310156089800f0052105c04b817100aa023c00d405582e2044c000811b001e025c06a84cb00520224253817f00aa034c08f80e10322257421d8dbc81c34e6c48281cc80c31cf4398817101550016002804900c202e60bd806880c30124030800302020424089803b0126058c034404980c2012406f81090006040401d8171056a04c446c88bf01c203740d480e9001e027c08d884101aa003c26581ad102a127438b856502e2032c06784331f6a1fbc404863501721ce406d40e982e2) (ReplayFast.packedGroup 5 0x176005810c80b709ec080404b8096040201ec03d020100de01b81a080b300e409640578176042202ac019019101460a080008047215c011404f8012034a026c009018d012605680098092002407540498002012401f817500d101260058142807700ec000400980120002002c10901be0014013401b8032037a002c0ed000a006c06e813109d60212004c0090b05007e00f824a808f1a4406a4045803e04aa021d2fb01a900fe5bb80d4807b017c06a403b8162035201cc4c701a900de03580d4806b034406e4033854a0172018c01f10aa1f8c3c7402fa70e0352015c0190001007e04480d4803b1ddc3b285028033035400c801d0ae2013200ec18b003e1ec4418802b003a006405981ad09960224017844f00d63d4475482cf109e1dcc3b1877100d2140406e80ab021203b408080610d2e0ad4098803b247a45a446c87f50b6648ac4bf9149060e083c37c402f805e02cc01c402f8166040400e8019003e20c4017801902c605ec08982b124c2236445f804708da016a017c107014200fc39884b900ca21840ac401f8032007a015c01d00320d3c3ba884f003f1114034401d83d2132c00c80690aba41740d680b1003e044c30285e52516100c00e82c7005600bc0ba92a4805707940f182070b16018a00fc0190171007600e802f09d600ac00c80b3016201a40188051105e2d8c3d0879d0f4a007c08080ed0212009c06981310276022c46a401f8996157482e81ad1ea2179400c8089094a388400f81e9046e1b0c45b40318bca06b4265802b003201a4945883d0aba41747a88515005e137ca57808919f600c43be84fb02c60b9c06b83cc806300ac0d68f51059e02c401780b30eca20bc0ae81730226040408480270076024a017c0b101f100ae2f281ad262201a400cc01900d60076059946e803302c40d680270092007400c9173108e2f1a00ec0170162009c02494b9035a132c04484e109be16d4492818c8033005c0b8800f016202cc08480cd078600742f2801901b9007600b8171001e52e416780b1004e02cc08081090262236445f94690066032c06780490786185c3be879d0f2e006406e80670e9e22b200cc0b1004e02cc080813111b248ac2d9869929720b3c39e90db10ce006c0bd8112802300d400580090131001e02082d70cd9000e00180b10001000e0018017000d000e3738003011a028c000400d826652aa005c1c50001000e2b880688003002c03480290006009c0c180d502120004275817f02da02bc02a80b68007534400580030002003406981090066003c00888d911f9004606a81090156003c16b869d0536012c02f8089117e0a340fa80f1006d))) (q (ReplayFast.packedGroup 4 0x2400180f900a22d8c017918e802b053c2c780170022037400a80210ec6188411e93090f7e4b62010c017001212940108023249608f2011c7730ac2072a010ccf9002e002425288b711661f2c1a2834700422154a72858c802b000c00b88e1239a08f43ca87cb068e0e048bd4011902e00447cf843b001a006406e814f00e60152008c817002e202c2c38003002a00347508113021200440a784190046015401840238212066c00c90bd009a1cc40918b748023000c40b80110336006401a40158226514c06e81090832008c0128c5918c221342ee87b9003201ba006c4a5002e000c0198817001a00f42f381b7002a22b201ec003002e04240cd805d0016043c7d0913d005a016c646400d8066178400640338226000c00b8035003200c60cd80278212002c008805d0092043c7d0873105ae076a006c817115a4c340db8003002e12940068015847a00c41b282c71cad00360048003002e00640cd800d030a00f4023400f803200ec03080ed01be009c027800f00ca00540898033027100562b886990212014400c8057009e010491e813111b216cc8a38789117e25fc07a80f301be0e9401f80ab05ae18a425e87dd125200540fd921d0fa226e201fc051231e014423b803f01b5019601d806381f2002427f40618136042202fc0190335) (q (ReplayFast.packedGroup 3 0x66c0278051231e014400380170012048c3a880190006129401c802f008a03e406e80ab01be461441985c303d62e2a004c0190006005c06d800901f201e40179123003a0162003c00702f60002003c00b001a00540088017001204240018113004204340248fc1021e3e8403780070e5a0b5c7ab81ed0062103480e85e1116e2d8c021400d8022006c25286db0d4a005c00680150012000c089839b11c200847e0805f004e012c02d87bd203a1a3401b86ab003d00860848019020a013485e8053000e058c03f401b802a187400d8003002e0424086802d021e44f47d04015802a163c06880dd0bce00a200ac015001a) (ReplayFast.packedGroup 1 0x2c0148005002600040018019014a01a2002c001011a018a001c02b000201a400b803b10ae000400280508003000400780510006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39456 : (runProg 6 (evenMask 217) (s39456,get4 s39456 0) p39456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h78 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3181,Z7513,(R u1 Z3 1)⟩,⟨(R u65 Z872 65),Z4094,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1591 91),Z5460,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,Z6830,Z2541,Z2541⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3285,(R (R Z7691 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1037 u88 88),Z4388,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1883 37),Z5850,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2684,Z6983,Z2684,Z2684⟩⟩,⟨⟨(R u27 Z524 27),Z3465,(R Z7814 u104 104),(R u27 Z524 27)⟩,⟨Z1219,Z4626,Z1219,Z1219⟩,⟨(R Z2166 u108 108),(R (R Z6311 u34 34) u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2833,Z7139,Z2833,Z2833⟩⟩,⟨⟨(R u78 Z716 78),Z3749,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u91 Z1427 91),Z5028,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2367,(R (R Z6566 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u57 Z2947 57),Z7365,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3203,(R (R Z7569 u85 85) u88 88),(R u65 Z23 65)⟩,⟨Z916,Z4248,Z916,Z916⟩,⟨Z1628,Z5521,Z1628,Z1628⟩,⟨Z2585,Z6855,Z2585,Z2585⟩⟩,⟨⟨(R Z322 u8 8),Z3305,(R (R Z7739 u34 34) u98 98),(R Z322 u8 8)⟩,⟨Z1101,Z4440,Z1101,Z1101⟩,⟨(R u101 Z1903 101),(R (R Z5989 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 Z2720 37),Z7008,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u44 Z578 44),Z3519,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1324,Z4666,Z1324,Z1324⟩,⟨(R u44 Z2224 44),(R Z6406 u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2859,(R Z7194 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z739,Z3811,Z739,Z739⟩,⟨(R Z1498 u85 85),Z5327,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2415,(R Z6622 u104 104),Z2415,Z2415⟩,⟨(R u121 Z2980 121),(R (R (R Z7413 u34 34) u85 85) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3245,(R Z7600 u85 85),(R u1 Z40 1)⟩,⟨(R u27 Z941 27),Z4292,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1659,Z5604,Z1659,Z1659⟩,⟨Z2639,(R Z6893 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z406,Z3327,(R (R Z7763 u34 34) u98 98),Z406⟩,⟨Z1139,Z4506,Z1139,Z1139⟩,⟨(R u37 Z1974 37),(R (R Z6062 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2781,(R (R Z7072 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨Z630,Z3574,Z630,Z630⟩,⟨(R u27 Z1364 27),Z4704,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6462 u88 88) u104 104),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z2876,(R (R Z7254 u34 34) u98 98),Z2876,Z2876⟩⟩,⟨⟨Z774,Z3839,Z774,Z774⟩,⟨Z1528,Z5382,Z1528,Z1528⟩,⟨(R u44 Z2440 44),Z6728,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3093,(R (R Z7448 u34 34) u98 98),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3269,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),(R u65 Z116 65)⟩,⟨Z1002,Z4344,Z1002,Z1002⟩,⟨(R Z1815 u100 100),Z5747,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2658,(R Z6951 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R Z480 u14 14),Z3385,Z7788,(R Z480 u14 14)⟩,⟨Z1193,Z4550,Z1193,Z1193⟩,⟨(R u121 Z2096 121),Z6136,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2803,(R (R Z7110 u88 88) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u78 Z700 78),Z3661,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1394,Z4954,Z1394,Z1394⟩,⟨(R u101 Z2310 101),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2930 121),(R (R (R Z7322 u34 34) u85 85) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u72 Z812 72),Z3882,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u78 Z1546 78),Z5419,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2464,(R Z6794 u88 88),Z2464,Z2464⟩,⟨(R u121 Z3138 121),(R Z7467 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3188,(R (R Z7525 u34 34) u98 98),(R u1 Z8 1)⟩,⟨Z894,Z4104,Z894,Z894⟩,⟨(R u91 Z1598 91),Z5474,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2554,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2554,Z2554⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3292,(R (R Z7695 u34 34) u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1044,Z4400,Z1044,Z1044⟩,⟨(R u101 Z1890 101),Z5854,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2694 u100 100),(R (R Z6995 u34 34) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u91 Z546 91),Z3472,Z7835,(R u91 Z546 91)⟩,⟨(R Z1225 u8 8),Z4640,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2170,(R Z6350 u85 85),Z2170,Z2170⟩,⟨Z2839,Z7144,Z2839,Z2839⟩⟩,⟨⟨(R u78 Z720 78),Z3756,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1446,Z5039,Z1446,Z1446⟩,⟨(R u78 Z2373 78),Z6586,(R u78 Z2373 78),(R u78 Z2373 78)⟩,⟨(R u57 Z2951 57),(R Z7371 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3207,(R Z7579 u85 85),(R u65 Z27 65)⟩,⟨Z922,Z4258,Z922,Z922⟩,⟨Z1632,Z5552,Z1632,Z1632⟩,⟨(R Z2592 u98 98),(R Z6860 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u72 Z331 72),Z3309,(R (R (R Z7744 u34 34) u98 98) u104 104),(R u72 Z331 72)⟩,⟨Z1105,Z4448,Z1105,Z1105⟩,⟨(R u101 Z1941 101),(R Z5998 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2738 101),(R Z7013 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z592,Z3539,Z592,Z592⟩,⟨Z1331,Z4676,Z1331,Z1331⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6414 u85 85),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2864,(R (R (R Z7217 u34 34) u85 85) u98 98),Z2864,Z2864⟩⟩,⟨⟨Z754,Z3817,Z754,Z754⟩,⟨Z1502,Z5338,Z1502,Z1502⟩,⟨Z2427,(R Z6628 u104 104),Z2427,Z2427⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7421 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3252,(R (R Z7607 u85 85) u104 104),(R u65 Z63 65)⟩,⟨(R u91 Z971 91),Z4308,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5656,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2645,Z6923,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z424 1),Z3352,(R (R Z7767 u34 34) u98 98),(R u1 Z424 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4524,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1998 101),Z6068,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2791,(R Z7082 u85 85),Z2791,Z2791⟩⟩,⟨⟨(R Z642 u14 14),Z3591,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1380 91),Z4714,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2246 44),(R Z6486 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2884,Z7262,Z2884,Z2884⟩⟩,⟨⟨Z787,Z3859,Z787,Z787⟩,⟨Z1533,Z5394,Z1533,Z1533⟩,⟨Z2444,(R Z6740 u104 104),Z2444,Z2444⟩,⟨(R Z3101 u108 108),(R (R Z7452 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3273,(R (R (R Z7649 u34 34) u88 88) u98 98),(R u65 Z126 65)⟩,⟨Z1012,Z4354,Z1012,Z1012⟩,⟨(R u36 Z1825 36),Z5751,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2662,(R (R (R Z6961 u34 34) u85 85) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R Z484 u14 14),Z3412,Z7795,(R Z484 u14 14)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4596,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2112,Z6162,Z2112,Z2112⟩,⟨Z2808,(R Z7120 u104 104),Z2808,Z2808⟩⟩,⟨⟨(R u78 Z704 78),Z3670,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u27 Z1398 27),Z4962,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),(R (R Z6546 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2934 121),(R (R (R Z7333 u34 34) u88 88) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 (R u72 Z817 72) 78),Z3886,(R u78 (R u72 Z817 72) 78),(R u78 (R u72 Z817 72) 78)⟩,⟨(R u27 Z1558 27),Z5431,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6798 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u121 Z3149 121),Z7481,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3195,(R (R Z7529 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z903,Z4116,Z903,Z903⟩,⟨Z1614,Z5492,Z1614,Z1614⟩,⟨(R Z2565 u34 34),(R (R Z6845 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3296,Z7702,(R (R Z270 u8 8) u38 38)⟩,⟨Z1067,Z4408,Z1067,Z1067⟩,⟨(R u101 Z1894 101),Z5870,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2698 u100 100),(R (R Z6999 u34 34) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u91 Z555 91),Z3491,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4652,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2209,(R (R Z6364 u34 34) u98 98),Z2209,Z2209⟩,⟨Z2847,(R Z7149 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z724,Z3776,Z724,Z724⟩,⟨Z1467,Z5211,Z1467,Z1467⟩,⟨Z2392,Z6598,Z2392,Z2392⟩,⟨(R u57 Z2956 57),(R Z7375 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3211,(R (R (R Z7591 u34 34) u85 85) u98 98),(R u65 Z31 65)⟩,⟨Z927,Z4270,Z927,Z927⟩,⟨Z1645,Z5581,Z1645,Z1645⟩,⟨Z2616,Z6873,Z2616,Z2616⟩⟩,⟨⟨(R u72 Z381 72),Z3313,(R (R Z7754 u34 34) u98 98),(R u72 Z381 72)⟩,⟨Z1109,Z4460,Z1109,Z1109⟩,⟨(R u37 Z1960 37),Z6026,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2758,(R (R Z7043 u34 34) u98 98),Z2758,Z2758⟩⟩,⟨⟨Z603,Z3550,Z603,Z603⟩,⟨Z1350,Z4682,Z1350,Z1350⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6430 u85 85),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z2868,(R (R Z7230 u88 88) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z761,Z3823,Z761,Z761⟩,⟨Z1509,Z5345,Z1509,Z1509⟩,⟨Z2432,Z6674,Z2432,Z2432⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7429 u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3260,(R (R Z7611 u85 85) u104 104),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z4318,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1771 36),Z5691,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2649,(R (R Z6936 u34 34) u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z443 65),Z3372,(R Z7773 u104 104),(R u65 Z443 65)⟩,⟨Z1149,Z4532,Z1149,Z1149⟩,⟨(R u36 Z2016 36),Z6086,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2795,Z7090,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z648 78),Z3603,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u91 Z1384 91),Z4724,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2285 37),Z6510,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2896,(R Z7269 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z3868,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u78 Z1538 78),Z5401,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u44 Z2448 44),Z6765,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u57 Z3106 57),Z7458,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z141,Z3277,(R (R Z7662 u88 88) u104 104),Z141⟩,⟨Z1018,Z4362,Z1018,Z1018⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5798,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2666 36),(R Z6970 u85 85),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u78 Z492 78),Z3420,(R Z7805 u104 104),(R u78 Z492 78)⟩,⟨Z1203,Z4605,Z1203,Z1203⟩,⟨Z2124,(R Z6246 u88 88),Z2124,Z2124⟩,⟨Z2815,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z708 78),Z3694,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u27 Z1402 27),Z5003,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,(R (R Z6553 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u121 Z2939 121),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z822,Z3930,Z822,Z822⟩,⟨(R u27 Z1566 27),Z5441,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R Z6808 u34 34) u85 85) u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3160,(R (R Z7493 u85 85) u104 104),Z3160,Z3160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3199,(R Z7544 u104 104),(R u65 Z19 65)⟩,⟨Z910,Z4227,Z910,Z910⟩,⟨Z1621,Z5506,Z1621,Z1621⟩,⟨Z2574,Z6850,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z285 72),Z3301,(R (R Z7735 u34 34) u98 98),(R u72 Z285 72)⟩,⟨Z1097,Z4422,Z1097,Z1097⟩,⟨(R u101 Z1898 101),Z5919,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2710 37),Z7004,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z565,Z3510,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4659,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2219 u108 108),Z6382,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2855,Z7165,Z2855,Z2855⟩⟩,⟨⟨Z728,Z3784,Z728,Z728⟩,⟨Z1489,Z5315,Z1489,Z1489⟩,⟨Z2406,(R Z6617 u104 104),Z2406,Z2406⟩,⟨(R u121 Z2976 121),(R Z7398 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨Z35,Z3234,(R (R (R Z7595 u34 34) u85 85) u98 98),Z35⟩,⟨Z932,Z4284,Z932,Z932⟩,⟨(R Z1654 u88 88),Z5591,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2626,Z6881,Z2626,Z2626⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3317,(R (R Z7759 u34 34) u98 98),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1113,Z4472,Z1113,Z1113⟩,⟨(R u37 Z1970 37),(R Z6052 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2768,Z7059,Z2768,Z2768⟩⟩,⟨⟨(R Z614 u108 108),Z3566,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1356,Z4690,Z1356,Z1356⟩,⟨(R u44 Z2236 44),(R Z6446 u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2872,(R (R Z7248 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨Z770,Z3830,Z770,Z770⟩,⟨Z1518,Z5356,Z1518,Z1518⟩,⟨(R u44 Z2436 44),Z6710,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u44 Z3069 44),Z7442,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3265,(R Z7629 u85 85),(R u1 Z99 1)⟩,⟨Z990,Z4326,Z990,Z990⟩,⟨Z1811,Z5734,Z1811,Z1811⟩,⟨(R u36 Z2653 36),(R Z6947 u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z459,Z3378,Z7783,Z459⟩,⟨Z1157,Z4542,Z1157,Z1157⟩,⟨Z2064,Z6114,Z2064,Z2064⟩,⟨Z2799,(R (R Z7099 u85 85) u104 104),Z2799,Z2799⟩⟩,⟨⟨Z663,Z3616,Z663,Z663⟩,⟨(R u91 Z1389 91),Z4732,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2294 37),(R (R Z6534 u34 34) u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7298,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z806 78),Z3876,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u78 Z1542 78),Z5412,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u44 Z2452 44),Z6775,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u57 Z3123 57),(R Z7463 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3281,(R Z7680 u88 88),(R u72 Z178 72)⟩,⟨Z1030,Z4374,Z1030,Z1030⟩,⟨(R u37 Z1879 37),Z5840,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2677,(R (R Z6974 u88 88) u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z504 78),Z3446,(R Z7809 u104 104),(R u78 Z504 78)⟩,⟨Z1210,Z4612,Z1210,Z1210⟩,⟨Z2150,(R Z6263 u104 104),Z2150,Z2150⟩,⟨Z2828,(R (R Z7134 u34 34) u98 98),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z712 78),Z3742,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u91 Z1423 91),Z5022,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z6558 u34 34) u98 98),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z2943 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z842 1),Z4072,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1584 91),Z5451,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),(R Z6817 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3173,(R Z7503 u88 88),Z3173,Z3173⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3183,Z7519,(R u1 Z5 1)⟩,⟨(R Z878 u85 85),Z4096,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1592 91),Z5461,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2542,(R Z6831 u104 104),Z2542,Z2542⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3288,(R (R Z7692 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1038 u88 88),Z4392,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1885 37),Z5851,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2686,Z6989,Z2686,Z2686⟩⟩,⟨⟨(R u27 Z531 27),Z3469,(R Z7815 u104 104),(R u27 Z531 27)⟩,⟨(R Z1222 u8 8),Z4628,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6312 u34 34) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2834,Z7140,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z717 78),Z3750,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u91 Z1428 91),Z5029,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u78 Z2368 78),(R Z6570 u104 104),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u57 Z2948 57),Z7367,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3204,(R (R (R Z7570 u85 85) u88 88) u104 104),(R u65 Z24 65)⟩,⟨Z918,Z4252,Z918,Z918⟩,⟨Z1629,Z5528,Z1629,Z1629⟩,⟨(R Z2588 u98 98),(R Z6857 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R Z323 u8 8),Z3306,(R (R Z7740 u34 34) u98 98),(R Z323 u8 8)⟩,⟨Z1102,Z4442,Z1102,Z1102⟩,⟨(R u101 Z1904 101),(R (R Z5990 u34 34) u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2729 101),(R Z7010 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u44 Z580 44),Z3521,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1327,Z4668,Z1327,Z1327⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R (R Z6409 u34 34) u85 85) u98 98),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2861,(R (R Z7205 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨Z749,Z3813,Z749,Z749⟩,⟨(R Z1499 u85 85),Z5328,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2418,(R Z6625 u104 104),Z2418,Z2418⟩,⟨(R u121 Z2981 121),(R Z7414 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3246,(R Z7602 u85 85),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z4296,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5606,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2641,Z6899,Z2641,Z2641⟩⟩,⟨⟨(R u1 Z408 1),Z3339,(R (R Z7764 u34 34) u98 98),(R u1 Z408 1)⟩,⟨Z1140,Z4508,Z1140,Z1140⟩,⟨(R u101 Z1995 101),(R (R Z6063 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2783,Z7073,Z2783,Z2783⟩⟩,⟨⟨Z634,Z3575,Z634,Z634⟩,⟨(R u27 Z1377 27),Z4708,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6470 u88 88),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z2877,(R (R Z7255 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨Z776,Z3841,Z776,Z776⟩,⟨(R u78 Z1529 78),Z5383,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u44 Z2441 44),Z6734,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3096,(R (R Z7449 u34 34) u98 98),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3270,(R (R (R Z7646 u34 34) u88 88) u98 98),(R u65 Z117 65)⟩,⟨Z1005,Z4346,Z1005,Z1005⟩,⟨Z1817,Z5748,Z1817,Z1817⟩,⟨(R u36 Z2659 36),Z6956,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R Z481 u14 14),Z3386,Z7789,(R Z481 u14 14)⟩,⟨Z1194,Z4552,Z1194,Z1194⟩,⟨(R u121 Z2102 121),(R Z6138 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2804,(R Z7116 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u78 Z701 78),Z3663,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u27 Z1395 27),Z4955,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2931 121),(R (R Z7324 u85 85) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 (R u72 Z814 72) 78),Z3883,(R u78 (R u72 Z814 72) 78),(R u78 (R u72 Z814 72) 78)⟩,⟨Z1548,Z5420,Z1548,Z1548⟩,⟨Z2465,Z6795,Z2465,Z2465⟩,⟨(R u121 Z3142 121),Z7474,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3192,(R (R Z7526 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z896,Z4106,Z896,Z896⟩,⟨Z1603,Z5478,Z1603,Z1603⟩,⟨(R Z2562 u34 34),(R (R Z6842 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3293,(R (R Z7696 u34 34) u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1063,Z4404,Z1063,Z1063⟩,⟨(R u101 Z1891 101),Z5857,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2695,(R (R Z6996 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨(R u91 Z548 91),Z3473,Z7836,(R u91 Z548 91)⟩,⟨(R Z1227 u8 8),Z4644,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2175 44),(R Z6354 u88 88),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2840,(R Z7146 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z721 78),Z3757,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1447,Z5041,Z1447,Z1447⟩,⟨(R u78 Z2374 78),Z6590,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u57 Z2952 57),(R Z7372 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3208,(R Z7586 u85 85),(R u65 Z28 65)⟩,⟨Z924,Z4260,Z924,Z924⟩,⟨Z1635,Z5555,Z1635,Z1635⟩,⟨(R Z2593 u98 98),(R Z6861 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u72 Z334 72),Z3310,(R (R (R Z7745 u34 34) u98 98) u104 104),(R u72 Z334 72)⟩,⟨Z1106,Z4452,Z1106,Z1106⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5999 u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u101 Z2740 101),(R Z7014 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z593,Z3545,Z593,Z593⟩,⟨Z1344,Z4678,Z1344,Z1344⟩,⟨(R u44 Z2229 44),(R (R Z6418 u85 85) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2865,(R (R Z7219 u85 85) u104 104),Z2865,Z2865⟩⟩,⟨⟨Z757,Z3818,Z757,Z757⟩,⟨Z1504,Z5339,Z1504,Z1504⟩,⟨Z2429,Z6658,Z2429,Z2429⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7424 u34 34) u88 88) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3257,(R (R Z7608 u85 85) u104 104),(R u65 Z64 65)⟩,⟨(R u91 Z973 91),Z4312,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5659,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,(R Z6924 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z434 65),Z3353,(R (R Z7768 u34 34) u98 98),(R u65 Z434 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4526,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1999 101),(R Z6070 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2792,Z7084,Z2792,Z2792⟩⟩,⟨⟨(R Z643 u14 14),Z3596,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1381 91),Z4716,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,(R (R Z6494 u34 34) u98 98),Z2276,Z2276⟩,⟨Z2886,Z7263,Z2886,Z2886⟩⟩,⟨⟨Z796,Z3860,Z796,Z796⟩,⟨(R u78 Z1534 78),Z5397,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2445,Z6744,Z2445,Z2445⟩,⟨(R Z3102 u108 108),(R Z7453 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3274,(R (R (R Z7650 u34 34) u88 88) u98 98),(R u65 Z127 65)⟩,⟨Z1013,Z4355,Z1013,Z1013⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5752,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u36 Z2663 36),(R Z6962 u85 85),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R Z485 u14 14),Z3413,Z7796,(R Z485 u14 14)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4598,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2117,(R Z6186 u88 88),Z2117,Z2117⟩,⟨Z2810,Z7126,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z705 78),Z3689,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u27 Z1399 27),Z4963,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),(R (R Z6547 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2935 121),Z7344,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 (R u72 Z818 72) 78),Z3888,(R u78 (R u72 Z818 72) 78),(R u78 (R u72 Z818 72) 78)⟩,⟨(R u27 Z1560 27),Z5432,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6800,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u121 Z3150 121),Z7482,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3196,(R (R Z7530 u34 34) u98 98),(R u1 Z16 1)⟩,⟨Z904,Z4120,Z904,Z904⟩,⟨Z1615,Z5493,Z1615,Z1615⟩,⟨(R Z2567 u34 34),(R (R Z6846 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3297,Z7703,(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1068,Z4412,Z1068,Z1068⟩,⟨(R u101 Z1895 101),Z5871,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2699 u100 100),(R (R Z7000 u34 34) u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u91 Z557 91),Z3493,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4656,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2211,Z6366,Z2211,Z2211⟩,⟨Z2850,(R Z7150 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z725,Z3778,Z725,Z725⟩,⟨Z1469,Z5215,Z1469,Z1469⟩,⟨Z2398,(R Z6610 u104 104),Z2398,Z2398⟩,⟨(R u121 Z2973 121),(R Z7376 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3219,(R (R (R Z7592 u34 34) u85 85) u98 98),(R u65 Z32 65)⟩,⟨Z929,Z4271,Z929,Z929⟩,⟨Z1648,Z5582,Z1648,Z1648⟩,⟨Z2618,Z6874,Z2618,Z2618⟩⟩,⟨⟨(R u72 Z384 72),Z3314,(R (R Z7755 u34 34) u98 98),(R u72 Z384 72)⟩,⟨Z1110,Z4464,Z1110,Z1110⟩,⟨(R u37 Z1961 37),Z6030,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2760,Z7044,Z2760,Z2760⟩⟩,⟨⟨Z605,Z3551,Z605,Z605⟩,⟨Z1351,Z4684,Z1351,Z1351⟩,⟨(R u44 Z2233 44),(R Z6434 u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2869,(R Z7236 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z764,Z3824,Z764,Z764⟩,⟨Z1511,Z5349,Z1511,Z1511⟩,⟨Z2433,Z6682,Z2433,Z2433⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7434 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3262,(R Z7618 u85 85),Z88⟩,⟨(R u91 Z982 91),Z4320,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1773 36),Z5718,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2650 36),Z6937,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u65 Z447 65),Z3373,(R Z7774 u104 104),(R u65 Z447 65)⟩,⟨Z1150,Z4536,Z1150,Z1150⟩,⟨(R u36 Z2017 36),Z6090,(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨Z2796,(R Z7096 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z650 78),Z3613,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨(R u91 Z1385 91),Z4726,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2287 37),Z6512,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7270 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z802 u8 8),Z3873,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1539,Z5402,Z1539,Z1539⟩,⟨Z2449,Z6768,Z2449,Z2449⟩,⟨(R u57 Z3112 57),Z7459,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3278,(R (R Z7663 u88 88) u104 104),(R u36 Z161 36)⟩,⟨Z1019,Z4364,Z1019,Z1019⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5799,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u36 Z2667 36),(R Z6971 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u78 Z497 78),Z3441,(R Z7806 u104 104),(R u78 Z497 78)⟩,⟨Z1205,Z4606,Z1205,Z1205⟩,⟨(R u44 Z2129 44),(R (R Z6254 u34 34) u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2821,(R (R Z7131 u34 34) u98 98),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z709 78),Z3696,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u27 Z1403 27),Z5005,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2350 u38 38),(R (R Z6554 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2940 121),(R (R Z7356 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z823 72),Z4060,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u27 Z1571 27),Z5443,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),(R (R Z6810 u85 85) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3166,(R Z7498 u85 85),Z3166,Z3166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3200,Z7559,(R u65 Z20 65)⟩,⟨Z911,Z4230,Z911,Z911⟩,⟨Z1622,Z5507,Z1622,Z1622⟩,⟨Z2578,Z6851,Z2578,Z2578⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3302,(R (R Z7736 u34 34) u98 98),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1098,Z4424,Z1098,Z1098⟩,⟨(R u101 Z1899 101),Z5958,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2712 37),Z7005,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z570,Z3512,Z570,Z570⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4660,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2220 u108 108),Z6390,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2856,(R (R Z7178 u34 34) u98 98),Z2856,Z2856⟩⟩,⟨⟨Z732,Z3786,Z732,Z732⟩,⟨(R Z1494 u85 85),Z5316,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2407,(R Z6618 u104 104),Z2407,Z2407⟩,⟨(R u121 Z2977 121),(R (R Z7401 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3239,(R (R (R Z7596 u34 34) u85 85) u98 98),(R u1 Z36 1)⟩,⟨Z933,Z4286,Z933,Z933⟩,⟨(R Z1656 u88 88),Z5594,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2627,Z6887,Z2627,Z2627⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z3319,(R (R Z7760 u34 34) u98 98),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1114,Z4488,Z1114,Z1114⟩,⟨(R u37 Z1971 37),(R Z6054 u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2771,(R Z7060 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z616 u108 108),Z3568,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1357,Z4692,Z1357,Z1357⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R (R Z6454 u34 34) u88 88) u98 98),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z2873,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2873,Z2873⟩⟩,⟨⟨Z771,Z3833,Z771,Z771⟩,⟨(R Z1524 u14 14),Z5361,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2437,(R (R Z6721 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3074,(R (R Z7444 u34 34) u98 98),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3266,(R (R (R Z7633 u34 34) u88 88) u98 98),(R u1 Z100 1)⟩,⟨Z995,Z4328,Z995,Z995⟩,⟨(R Z1812 u100 100),Z5735,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2654,Z6948,Z2654,Z2654⟩⟩,⟨⟨Z462,Z3380,Z7784,Z462⟩,⟨Z1158,Z4544,Z1158,Z1158⟩,⟨(R u57 Z2067 57),(R Z6118 u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2800,(R Z7101 u85 85),Z2800,Z2800⟩⟩,⟨⟨Z670,Z3619,Z670,Z670⟩,⟨(R u91 Z1390 91),Z4939,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2296 37),(R (R Z6535 u34 34) u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2914 57),(R Z7299 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z807 78),Z3879,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u78 Z1543 78),Z5415,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u44 Z2453 44),(R (R Z6783 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R u121 Z3132 121),(R Z7464 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3282,(R Z7683 u88 88),(R u72 Z184 72)⟩,⟨Z1031,Z4376,Z1031,Z1031⟩,⟨(R u37 Z1880 37),Z5847,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2678,(R Z6979 u88 88),Z2678,Z2678⟩⟩,⟨⟨Z509,Z3447,(R Z7810 u104 104),Z509⟩,⟨Z1212,Z4616,Z1212,Z1212⟩,⟨Z2162,Z6286,Z2162,Z2162⟩,⟨Z2829,(R (R Z7135 u34 34) u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u78 Z713 78),Z3743,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u91 Z1424 91),Z5025,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z6560 u34 34) u98 98),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z2944 121),(R (R Z7360 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z849 1),Z4080,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1585 91),Z5452,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),(R (R (R Z6819 u34 34) u88 88) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3174,(R (R Z7504 u88 88) u104 104),Z3174,Z3174⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3186,(R (R Z7522 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z883,Z4098,Z883,Z883⟩,⟨(R u91 Z1596 91),Z5462,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2545,Z6835,Z2545,Z2545⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3290,(R (R Z7693 u34 34) u98 98),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1040 u88 88),Z4396,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5852,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2688,(R (R Z6992 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z541 91),Z3470,(R Z7816 u104 104),(R u91 Z541 91)⟩,⟨Z1223,Z4632,Z1223,Z1223⟩,⟨(R Z2168 u98 98),(R Z6318 u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2836,Z7142,Z2836,Z2836⟩⟩,⟨⟨(R u78 Z718 78),Z3752,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u91 Z1429 91),Z5033,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u78 Z2370 78),Z6578,(R u78 Z2370 78),(R u78 Z2370 78)⟩,⟨(R u57 Z2949 57),Z7368,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3205,(R (R Z7575 u85 85) u88 88),(R u65 Z25 65)⟩,⟨Z920,Z4254,Z920,Z920⟩,⟨Z1630,Z5535,Z1630,Z1630⟩,⟨(R Z2590 u98 98),(R Z6858 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R Z324 u8 8),Z3307,(R (R (R Z7742 u34 34) u98 98) u104 104),(R Z324 u8 8)⟩,⟨Z1103,Z4444,Z1103,Z1103⟩,⟨(R u101 Z1939 101),(R (R Z5992 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2732 101),(R Z7011 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u44 Z583 44),Z3524,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1329,Z4670,Z1329,Z1329⟩,⟨(R u44 Z2226 44),(R (R (R Z6410 u34 34) u85 85) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2862,(R Z7207 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z750,Z3814,Z750,Z750⟩,⟨Z1500,Z5329,Z1500,Z1500⟩,⟨Z2420,(R Z6626 u104 104),Z2420,Z2420⟩,⟨(R u121 Z2982 121),(R (R Z7415 u85 85) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3247,(R Z7604 u85 85),(R u1 Z43 1)⟩,⟨(R u91 Z964 91),Z4300,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5635,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2642,(R (R Z6907 u34 34) u98 98),Z2642,Z2642⟩⟩,⟨⟨(R u1 Z411 1),Z3341,(R (R Z7765 u34 34) u98 98),(R u1 Z411 1)⟩,⟨Z1141,Z4512,Z1141,Z1141⟩,⟨(R u101 Z1996 101),(R (R Z6064 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2788,(R Z7074 u104 104),Z2788,Z2788⟩⟩,⟨⟨(R Z639 u14 14),Z3577,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u91 Z1378 91),Z4710,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2242 44),(R Z6478 u88 88),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2878,(R (R Z7256 u34 34) u98 98),Z2878,Z2878⟩⟩,⟨⟨Z777,Z3854,Z777,Z777⟩,⟨Z1531,Z5387,Z1531,Z1531⟩,⟨(R u44 Z2442 44),Z6737,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3099 u108 108),(R (R Z7450 u34 34) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3271,(R (R (R Z7647 u34 34) u88 88) u98 98),(R u65 Z118 65)⟩,⟨Z1008,Z4348,Z1008,Z1008⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5749,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2660,(R (R Z6959 u85 85) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z482 u14 14),Z3388,Z7791,(R Z482 u14 14)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4592,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R Z6140 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2805,(R (R Z7118 u34 34) u98 98),Z2805,Z2805⟩⟩,⟨⟨(R u78 Z702 78),Z3666,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u27 Z1396 27),Z4957,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2932 121),(R Z7327 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z815 78),Z3884,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨Z2471,(R (R Z6796 u34 34) u98 98),Z2471,Z2471⟩,⟨(R u121 Z3143 121),Z7477,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3193,(R (R Z7527 u34 34) u98 98),(R u1 Z10 1)⟩,⟨Z898,Z4108,Z898,Z898⟩,⟨Z1606,Z5490,Z1606,Z1606⟩,⟨Z2563,(R (R Z6843 u34 34) u98 98),Z2563,Z2563⟩⟩,⟨⟨Z247,Z3294,Z7699,Z247⟩,⟨Z1065,Z4406,Z1065,Z1065⟩,⟨(R u101 Z1892 101),Z5863,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2696 u100 100),(R (R Z6997 u34 34) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u91 Z550 91),Z3475,Z7839,(R u91 Z550 91)⟩,⟨Z1254,Z4648,Z1254,Z1254⟩,⟨Z2185,(R (R Z6362 u34 34) u98 98),Z2185,Z2185⟩,⟨Z2841,(R Z7147 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z722 78),Z3763,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1455,Z5206,Z1455,Z1455⟩,⟨Z2376,Z6594,Z2376,Z2376⟩,⟨(R u57 Z2953 57),(R Z7373 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3209,(R (R (R Z7588 u34 34) u85 85) u98 98),(R u65 Z29 65)⟩,⟨Z925,Z4264,Z925,Z925⟩,⟨Z1642,Z5568,Z1642,Z1642⟩,⟨Z2594,(R Z6862 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z352,Z3311,(R (R (R Z7746 u34 34) u98 98) u104 104),Z352⟩,⟨Z1107,Z4454,Z1107,Z1107⟩,⟨Z1958,(R Z6000 u104 104),Z1958,Z1958⟩,⟨(R Z2748 u85 85),(R Z7015 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z596,Z3546,Z596,Z596⟩,⟨Z1347,Z4679,Z1347,Z1347⟩,⟨(R u44 Z2230 44),(R (R Z6420 u85 85) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2866,(R Z7226 u85 85),Z2866,Z2866⟩⟩,⟨⟨Z759,Z3820,Z759,Z759⟩,⟨Z1505,Z5340,Z1505,Z1505⟩,⟨Z2430,Z6666,Z2430,Z2430⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7426 u88 88) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3258,(R (R Z7609 u85 85) u104 104),(R u65 Z66 65)⟩,⟨(R u91 Z977 91),Z4314,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5661,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2647,Z6932,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z437 65),Z3355,(R Z7770 u104 104),(R u65 Z437 65)⟩,⟨(R Z1147 u88 88),Z4528,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z2000 101),(R Z6071 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2793,(R (R Z7085 u34 34) u98 98),Z2793,Z2793⟩⟩,⟨⟨Z644,Z3598,Z644,Z644⟩,⟨(R u91 Z1382 91),Z4720,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),(R (R Z6496 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2887,Z7264,Z2887,Z2887⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z3861,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1535,Z5399,Z1535,Z1535⟩,⟨(R u44 Z2446 44),(R (R Z6754 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3103 u108 108),Z7455,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3275,(R (R (R Z7651 u34 34) u88 88) u98 98),(R u65 Z129 65)⟩,⟨Z1014,Z4356,Z1014,Z1014⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5789,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u36 Z2664 36),(R (R Z6963 u85 85) u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z488,Z3415,(R Z7803 u104 104),Z488⟩,⟨(R Z1199 u88 88),Z4600,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2118 44),(R (R Z6194 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2811,Z7127,Z2811,Z2811⟩⟩,⟨⟨(R u78 Z706 78),Z3690,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u27 Z1400 27),Z4970,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),(R (R Z6549 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2937 121),Z7352,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u72 Z820 72),Z3890,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u27 Z1564 27),Z5436,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2485 u104 104),Z6805,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3155,(R (R Z7489 u85 85) u88 88),Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3197,(R Z7541 u104 104),(R u1 Z17 1)⟩,⟨Z906,Z4198,Z906,Z906⟩,⟨Z1617,Z5503,Z1617,Z1617⟩,⟨Z2568,(R (R Z6847 u34 34) u98 98),Z2568,Z2568⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3298,Z7704,(R (R Z272 u14 14) u38 38)⟩,⟨Z1095,Z4416,Z1095,Z1095⟩,⟨(R u101 Z1896 101),Z5872,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2700,(R Z7001 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z558 91),Z3495,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4657,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,(R Z6370 u104 104),Z2214,Z2214⟩,⟨Z2852,(R Z7151 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z726,Z3780,Z726,Z726⟩,⟨Z1470,Z5313,Z1470,Z1470⟩,⟨Z2403,(R Z6612 u104 104),Z2403,Z2403⟩,⟨(R u121 Z2974 121),Z7388,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3232,(R (R (R Z7593 u34 34) u85 85) u98 98),(R u65 Z33 65)⟩,⟨Z930,Z4272,Z930,Z930⟩,⟨Z1651,Z5583,Z1651,Z1651⟩,⟨Z2621,Z6877,Z2621,Z2621⟩⟩,⟨⟨(R u72 Z390 72),Z3315,(R (R Z7756 u34 34) u98 98),(R u72 Z390 72)⟩,⟨Z1111,Z4468,Z1111,Z1111⟩,⟨(R u37 Z1962 37),Z6046,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2764,(R Z7045 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z608,Z3563,Z608,Z608⟩,⟨Z1353,Z4686,Z1353,Z1353⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6438 u85 85),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z2870,(R (R Z7238 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z765,Z3825,Z765,Z765⟩,⟨Z1513,Z5350,Z1513,Z1513⟩,⟨Z2434,Z6690,Z2434,Z2434⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7435,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3263,(R Z7622 u85 85),(R u1 Z89 1)⟩,⟨Z985,Z4322,Z985,Z985⟩,⟨(R u36 Z1775 36),Z5722,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2651,(R Z6938 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z450 65),Z3375,(R Z7775 u104 104),(R u65 Z450 65)⟩,⟨Z1151,Z4538,Z1151,Z1151⟩,⟨Z2019,Z6094,Z2019,Z2019⟩,⟨Z2797,(R (R (R Z7097 u34 34) u85 85) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z651 78),Z3614,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u91 Z1387 91),Z4728,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),Z6526,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7271 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z3874,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u78 Z1540 78),Z5404,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2450,(R (R Z6769 u34 34) u98 98),Z2450,Z2450⟩,⟨(R u57 Z3117 57),Z7460,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3279,(R (R Z7665 u88 88) u104 104),(R Z162 u8 8)⟩,⟨Z1025,Z4368,Z1025,Z1025⟩,⟨(R u36 Z1837 36),Z5800,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2674,(R (R (R Z6972 u34 34) u88 88) u98 98),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z498 78),Z3443,(R Z7807 u104 104),(R u78 Z498 78)⟩,⟨Z1206,Z4607,Z1206,Z1206⟩,⟨(R u44 Z2130 44),Z6258,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2824,(R (R Z7132 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u78 Z710 78),Z3706,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u91 Z1421 91),Z5008,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z6555 u34 34) u98 98),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z2941 121),(R (R Z7357 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z830,Z4064,Z830,Z830⟩,⟨(R u27 Z1572 27),Z5447,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2497 57),(R Z6814 u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3169,(R Z7501 u88 88),Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3201,(R (R Z7567 u85 85) u88 88),(R u65 Z21 65)⟩,⟨Z913,Z4239,Z913,Z913⟩,⟨Z1626,Z5508,Z1626,Z1626⟩,⟨Z2580,Z6853,Z2580,Z2580⟩⟩,⟨⟨Z300,Z3303,(R (R Z7737 u34 34) u98 98),Z300⟩,⟨Z1099,Z4428,Z1099,Z1099⟩,⟨(R u101 Z1901 101),(R Z5978 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2716 37),Z7006,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u44 Z572 44),Z3515,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1307,Z4662,Z1307,Z1307⟩,⟨(R Z2221 u108 108),Z6398,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2857,(R Z7180 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z733,Z3789,Z733,Z733⟩,⟨(R Z1495 u85 85),Z5320,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2409,(R Z6619 u104 104),Z2409,Z2409⟩,⟨(R u121 Z2978 121),(R Z7403 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3240,(R (R Z7597 u85 85) u104 104),(R u1 Z37 1)⟩,⟨Z934,Z4288,Z934,Z934⟩,⟨(R Z1657 u88 88),Z5596,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2630,(R (R Z6891 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z3321,(R (R Z7761 u34 34) u98 98),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1115,Z4490,Z1115,Z1115⟩,⟨(R u37 Z1972 37),Z6058,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2776 u38 38),Z7063,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z617 u108 108),Z3570,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1358,Z4696,Z1358,Z1358⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R (R Z6456 u34 34) u88 88) u98 98),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z2874,(R (R Z7251 u34 34) u98 98),Z2874,Z2874⟩⟩,⟨⟨Z772,Z3835,Z772,Z772⟩,⟨(R Z1526 u14 14),Z5366,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2438,Z6722,Z2438,Z2438⟩,⟨Z3089,(R (R (R Z7445 u34 34) u98 98) u104 104),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3267,(R Z7640 u88 88),(R u1 Z101 1)⟩,⟨Z1000,Z4336,Z1000,Z1000⟩,⟨(R Z1813 u100 100),Z5736,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2655 36),(R (R Z6949 u34 34) u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z469,Z3382,Z7785,Z469⟩,⟨Z1164,Z4546,Z1164,Z1164⟩,⟨Z2086,(R (R Z6130 u34 34) u98 98),Z2086,Z2086⟩,⟨Z2801,(R Z7102 u85 85),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z698 78),Z3620,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1391 91),Z4943,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2304 101),(R (R Z6536 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2916 57),(R (R Z7310 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u72 Z808 72),Z3880,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1544,Z5417,Z1544,Z1544⟩,⟨(R u44 Z2454 44),Z6784,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u121 Z3136 121),(R Z7465 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3283,(R (R Z7688 u34 34) u98 98),(R Z191 u100 100)⟩,⟨Z1035,Z4378,Z1035,Z1035⟩,⟨(R u37 Z1881 37),Z5848,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2680,(R Z6980 u88 88),Z2680,Z2680⟩⟩,⟨⟨Z512,Z3449,(R Z7811 u104 104),Z512⟩,⟨Z1214,Z4620,Z1214,Z1214⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6309 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2830,(R (R Z7136 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z714 78),Z3746,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u91 Z1425 91),Z5026,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z6562 u34 34) u98 98),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 Z2945 121),(R Z7362 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4088,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z5455,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2532 121),(R (R Z6821 u88 88) u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3178,(R Z7509 u88 88),Z3178,Z3178⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3187,(R (R (R Z7523 u34 34) u98 98) u104 104),(R u1 Z7 1)⟩,⟨Z892,Z4100,Z892,Z892⟩,⟨(R u91 Z1597 91),Z5463,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2548,(R (R Z6839 u34 34) u98 98),Z2548,Z2548⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3291,(R (R Z7694 u34 34) u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1041 u88 88),Z4398,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1889 101),Z5853,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2691,(R (R (R Z6993 u34 34) u98 98) u104 104),Z2691,Z2691⟩⟩,⟨⟨(R u91 Z544 91),Z3471,(R Z7817 u104 104),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),Z4636,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6320 u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2837,Z7143,Z2837,Z2837⟩⟩,⟨⟨(R u78 Z719 78),Z3754,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u91 Z1430 91),Z5038,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u78 Z2371 78),Z6582,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u57 Z2950 57),Z7369,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3206,(R (R (R Z7578 u34 34) u85 85) u98 98),(R u65 Z26 65)⟩,⟨Z921,Z4256,Z921,Z921⟩,⟨Z1631,Z5538,Z1631,Z1631⟩,⟨(R Z2591 u98 98),(R Z6859 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z326,Z3308,(R (R (R Z7743 u34 34) u98 98) u104 104),Z326⟩,⟨Z1104,Z4446,Z1104,Z1104⟩,⟨(R u101 Z1940 101),Z5994,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2734 101),(R Z7012 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u44 Z584 44),Z3525,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1330,Z4672,Z1330,Z1330⟩,⟨(R u44 Z2227 44),(R (R (R Z6411 u34 34) u85 85) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2863,(R (R Z7215 u85 85) u88 88),Z2863,Z2863⟩⟩,⟨⟨Z752,Z3816,Z752,Z752⟩,⟨Z1501,Z5333,Z1501,Z1501⟩,⟨Z2421,(R Z6627 u104 104),Z2421,Z2421⟩,⟨Z2998,(R Z7420 u85 85),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3251,(R (R Z7606 u85 85) u104 104),(R u65 Z62 65)⟩,⟨(R u91 Z967 91),Z4304,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5636,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2644,(R (R Z6922 u34 34) u98 98),Z2644,Z2644⟩⟩,⟨⟨(R u1 Z417 1),Z3351,(R (R Z7766 u34 34) u98 98),(R u1 Z417 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4520,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1997 101),Z6066,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2790,Z7080,Z2790,Z2790⟩⟩,⟨⟨(R Z640 u14 14),Z3589,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1379 91),Z4712,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z6482 u88 88),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z2879,(R Z7257 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z783,Z3858,Z783,Z783⟩,⟨(R u78 Z1532 78),Z5390,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2443,(R (R Z6738 u34 34) u98 98),Z2443,Z2443⟩,⟨Z3100,(R (R Z7451 u34 34) u98 98),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3272,(R (R (R Z7648 u34 34) u88 88) u98 98),(R u65 Z125 65)⟩,⟨Z1011,Z4352,Z1011,Z1011⟩,⟨(R u36 Z1824 36),Z5750,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2661 36),(R Z6960 u85 85),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z483,Z3390,Z7794,Z483⟩,⟨(R (R Z1196 u85 85) u88 88),Z4594,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2109 121),Z6154,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2806,Z7119,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z703 78),Z3668,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u27 Z1397 27),Z4959,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),(R (R Z6545 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2933 121),(R Z7331 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z816 78),Z3885,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u27 Z1554 27),Z5427,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2477,Z6797,Z2477,Z2477⟩,⟨(R u121 Z3144 121),Z7478,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3194,(R (R Z7528 u34 34) u98 98),(R u1 Z11 1)⟩,⟨Z901,Z4112,Z901,Z901⟩,⟨Z1608,Z5491,Z1608,Z1608⟩,⟨(R Z2564 u34 34),(R (R Z6844 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3295,Z7700,(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1066,Z4407,Z1066,Z1066⟩,⟨(R u101 Z1893 101),Z5869,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2697 u100 100),(R (R Z6998 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u91 Z554 91),Z3489,Z7849,(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4650,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2207,(R (R Z6363 u34 34) u98 98),Z2207,Z2207⟩,⟨Z2845,(R Z7148 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u78 Z723 78),Z3775,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1461,Z5208,Z1461,Z1461⟩,⟨Z2382,Z6596,Z2382,Z2382⟩,⟨(R u57 Z2955 57),(R Z7374 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3210,(R (R (R (R Z7589 u34 34) u85 85) u98 98) u104 104),(R u65 Z30 65)⟩,⟨Z926,Z4268,Z926,Z926⟩,⟨Z1644,Z5569,Z1644,Z1644⟩,⟨Z2600,Z6869,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z380 72),Z3312,(R (R (R Z7747 u34 34) u98 98) u104 104),(R u72 Z380 72)⟩,⟨Z1108,Z4456,Z1108,Z1108⟩,⟨(R u37 Z1959 37),Z6022,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2753,Z7029,Z2753,Z2753⟩⟩,⟨⟨Z602,Z3548,Z602,Z602⟩,⟨Z1348,Z4680,Z1348,Z1348⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6426 u85 85),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z2867,(R (R (R Z7228 u34 34) u88 88) u98 98),Z2867,Z2867⟩⟩,⟨⟨Z760,Z3822,Z760,Z760⟩,⟨Z1507,Z5341,Z1507,Z1507⟩,⟨Z2431,Z6670,Z2431,Z2431⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7428 u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3259,(R (R Z7610 u85 85) u104 104),(R u65 Z67 65)⟩,⟨(R u91 Z979 91),Z4316,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,Z5673,Z1765,Z1765⟩,⟨Z2648,(R Z6933 u85 85),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z441 65),Z3357,(R Z7771 u104 104),(R u65 Z441 65)⟩,⟨Z1148,Z4530,Z1148,Z1148⟩,⟨(R Z2009 u104 104),Z6078,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2794,(R Z7087 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u78 Z647 78),Z3602,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1383 91),Z4722,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2284 37),Z6498,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2890,(R Z7267 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z3866,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1537,Z5400,Z1537,Z1537⟩,⟨(R u44 Z2447 44),(R Z6756 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3105,Z7456,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3276,(R (R Z7652 u88 88) u104 104),(R u65 Z130 65)⟩,⟨Z1015,Z4360,Z1015,Z1015⟩,⟨(R u36 Z1828 36),Z5793,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2665,(R Z6968 u85 85),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z491 78),Z3417,(R Z7804 u104 104),(R u78 Z491 78)⟩,⟨Z1202,Z4604,Z1202,Z1202⟩,⟨(R u44 Z2121 44),Z6210,(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨Z2813,(R (R Z7128 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨(R u78 Z707 78),Z3692,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u27 Z1401 27),Z4975,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2325,(R (R Z6550 u34 34) u98 98),Z2325,Z2325⟩,⟨(R u121 Z2938 121),(R (R Z7353 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u72 Z821 72),Z3891,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u27 Z1565 27),Z5439,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6807 u85 85),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3158,(R (R (R Z7491 u34 34) u85 85) u98 98),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3198,(R Z7543 u104 104),(R u1 Z18 1)⟩,⟨Z908,Z4212,Z908,Z908⟩,⟨Z1620,Z5505,Z1620,Z1620⟩,⟨Z2571,(R Z6848 u104 104),Z2571,Z2571⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3299,(R (R (R Z7733 u34 34) u98 98) u104 104),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1096,Z4420,Z1096,Z1096⟩,⟨(R u101 Z1897 101),(R Z5907 u88 88),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2703 37),Z7003,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z560,Z3508,Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4658,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2217 u108 108),Z6378,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2853,Z7158,Z2853,Z2853⟩⟩,⟨⟨Z727,Z3783,Z727,Z727⟩,⟨Z1477,Z5314,Z1477,Z1477⟩,⟨Z2404,(R Z6614 u104 104),Z2404,Z2404⟩,⟨(R u121 Z2975 121),Z7394,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3233,(R (R (R Z7594 u34 34) u85 85) u98 98),(R u65 Z34 65)⟩,⟨Z931,Z4280,Z931,Z931⟩,⟨(R Z1653 u88 88),Z5587,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2623,Z6878,Z2623,Z2623⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3316,(R (R Z7757 u34 34) u98 98),(R (R u72 Z400 72) u88 88)⟩,⟨Z1112,Z4470,Z1112,Z1112⟩,⟨(R u37 Z1969 37),(R Z6050 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2766,(R (R Z7058 u34 34) u98 98),Z2766,Z2766⟩⟩,⟨⟨(R Z613 u108 108),Z3564,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1355,Z4688,Z1355,Z1355⟩,⟨(R u44 Z2235 44),(R Z6442 u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2871,Z7239,Z2871,Z2871⟩⟩,⟨⟨Z768,Z3829,Z768,Z768⟩,⟨Z1515,Z5352,Z1515,Z1515⟩,⟨Z2435,Z6698,Z2435,Z2435⟩,⟨Z3052,Z7439,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3264,(R Z7625 u85 85),(R u1 Z92 1)⟩,⟨Z989,Z4324,Z989,Z989⟩,⟨Z1791,Z5725,Z1791,Z1791⟩,⟨Z2652,Z6943,Z2652,Z2652⟩⟩,⟨⟨Z455,Z3376,Z7782,Z455⟩,⟨Z1152,Z4540,Z1152,Z1152⟩,⟨(R (R Z2035 u8 8) u38 38),Z6098,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2798,(R Z7098 u85 85),Z2798,Z2798⟩⟩,⟨⟨(R u78 Z654 78),Z3615,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u91 Z1388 91),Z4730,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R (R Z6533 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7297 u34 34) u98 98),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u78 (R u72 Z805 72) 78),Z3875,(R u78 (R u72 Z805 72) 78),(R u78 (R u72 Z805 72) 78)⟩,⟨Z1541,Z5405,Z1541,Z1541⟩,⟨Z2451,(R Z6771 u104 104),Z2451,Z2451⟩,⟨(R u57 Z3118 57),(R Z7462 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3280,(R Z7673 u88 88),(R u72 Z173 72)⟩,⟨Z1029,Z4372,Z1029,Z1029⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5820,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2675,(R Z6973 u88 88),Z2675,Z2675⟩⟩,⟨⟨Z501,Z3445,(R Z7808 u104 104),Z501⟩,⟨Z1208,Z4608,Z1208,Z1208⟩,⟨(R u44 Z2133 44),(R Z6262 u104 104),(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2827,(R (R Z7133 u34 34) u98 98),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z711 78),Z3727,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u91 Z1422 91),Z5021,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2352 u14 14),(R (R Z6556 u34 34) u98 98),(R Z2352 u14 14),(R Z2352 u14 14)⟩,⟨(R u121 Z2942 121),(R (R Z7358 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4068,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1580 91),Z5450,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),(R Z6815 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3172,(R (R (R Z7502 u34 34) u88 88) u98 98),Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3202,(R (R (R (R Z7568 u34 34) u85 85) u88 88) u98 98),(R u65 Z22 65)⟩,⟨Z914,Z4244,Z914,Z914⟩,⟨Z1627,Z5517,Z1627,Z1627⟩,⟨Z2582,Z6854,Z2582,Z2582⟩⟩,⟨⟨(R Z321 u8 8),Z3304,(R (R Z7738 u34 34) u98 98),(R Z321 u8 8)⟩,⟨Z1100,Z4436,Z1100,Z1100⟩,⟨(R u101 Z1902 101),(R Z5982 u88 88),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2719 37),Z7007,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z576,Z3517,Z576,Z576⟩,⟨Z1321,Z4664,Z1321,Z1321⟩,⟨Z2222,(R (R Z6402 u85 85) u88 88),Z2222,Z2222⟩,⟨Z2858,(R (R Z7192 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨Z737,Z3810,Z737,Z737⟩,⟨Z1496,Z5323,Z1496,Z1496⟩,⟨Z2414,(R Z6620 u104 104),Z2414,Z2414⟩,⟨(R u121 Z2979 121),Z7408,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3241,(R Z7599 u85 85),(R u1 Z38 1)⟩,⟨Z935,Z4290,Z935,Z935⟩,⟨(R Z1658 u88 88),Z5601,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2632,Z6892,Z2632,Z2632⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z3326,(R (R Z7762 u34 34) u98 98),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1138,Z4504,Z1138,Z1138⟩,⟨(R u37 Z1973 37),(R (R Z6061 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2777 u38 38),Z7071,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z618,Z3572,Z618,Z618⟩,⟨(R u27 Z1363 27),Z4700,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2239 44),(R Z6458 u88 88),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2875,(R (R Z7253 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨Z773,Z3837,Z773,Z773⟩,⟨Z1527,Z5371,Z1527,Z1527⟩,⟨Z2439,(R Z6723 u104 104),Z2439,Z2439⟩,⟨Z3091,(R (R Z7447 u34 34) u98 98),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3268,(R (R (R Z7643 u34 34) u88 88) u98 98),(R u65 Z115 65)⟩,⟨Z1001,Z4342,Z1001,Z1001⟩,⟨(R Z1814 u100 100),Z5737,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2657 36),Z6950,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z475,Z3384,Z7786,Z475⟩,⟨Z1174,Z4548,Z1174,Z1174⟩,⟨(R u121 Z2093 121),Z6134,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2802,(R (R (R Z7108 u34 34) u88 88) u98 98),Z2802,Z2802⟩⟩,⟨⟨(R u78 Z699 78),Z3642,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1393 91),Z4946,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2929 57),(R Z7312 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u72 Z811 72),Z3881,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u78 Z1545 78),Z5418,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2455,(R Z6793 u85 85),Z2455,Z2455⟩,⟨(R u121 Z3137 121),(R Z7466 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3284,(R (R (R Z7689 u34 34) u98 98) u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1036 u88 88),Z4380,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1882 37),Z5849,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2682,(R (R Z6982 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R u27 Z518 27),Z3463,(R Z7812 u104 104),(R u27 Z518 27)⟩,⟨Z1216,Z4624,Z1216,Z1216⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6310 u34 34) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2831,(R Z7137 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u78 Z715 78),Z3747,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u91 Z1426 91),Z5027,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u78 Z2362 78),(R (R Z6564 u34 34) u98 98),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨Z2946,Z7364,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z866 65),Z4092,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),Z5457,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,(R (R Z6829 u34 34) u98 98),Z2537,Z2537⟩,⟨Z3180,(R (R Z7512 u34 34) u98 98),Z3180,Z3180⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39456 ok39456)
