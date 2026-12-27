import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s24362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 15503532199) (lf 810731502253277208) (lf 15503532199) (lf 15503532199)) (node (lf 1646729) (lf 107761266884616) (lf 1646729) (lf 1646729)) (lf 2056437)) (node (node (lf 110511187435657) (lf 878300893987373086) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702671) (lf 8412670146501176623132) (lf 11879702671) (lf 11879702671)) (node (lf 14430134423) (lf 129752305074196) (lf 14430134423) (lf 14430134423)) (lf 17249050875)) (node (node (lf 83418980840616371656237060) (lf 1026927930309902400) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 9298275998224501112872) (lf 1515577) (lf 1515577)) (node (lf 1144036915530088654) (lf 140750776959046) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3162371)) (node (node (lf 121506572230797) (lf 954848892573876252) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341855) (lf 1080969471202164800) (lf 8523341855) (lf 8523341855)) (lf 1941613) (lf 3547567))) (node (node (node (lf 1597603) (lf 107212585435160) (lf 1597603) (lf 1597603)) (node (lf 97318121824393) (lf 9298239960631389061144) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989263) (lf 84671790792716) (lf 6375989263) (lf 6375989263)) (lf 7852564533)) (node (node (lf 9887652997285959254020) (lf 1080971124227833896) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416605737) (lf 9372080982320913285148) (lf 35737416605737) (lf 35737416605737)) (node (lf 117661972889752) (lf 129752305074196) (lf 117661972889752) (lf 117661972889752)) (lf 14093889002893577404478)) (node (node (lf 5838725143) (lf 116561319559252) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 1144008871808598060) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 8117360116132747804708) (lf 15504007331) (lf 15504007331)) (lf 3326221)) (node (node (lf 122606218043535) (lf 837764098355052588) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441222253865271344) (lf 9372026963314640552008) (lf 1441222253865271344) (lf 1441222253865271344)) (lf 139104396091565) (lf 3342667))) (node (node (node (lf 13221568645) (lf 139651064135806) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 8855193845887406506012) (lf 1417261) (lf 1417261)) (node (lf 131955221397648) (lf 108861046964236) (lf 131955221397648) (lf 131955221397648)) (lf 206716307144760)) (node (node (lf 113810124972175) (lf 878307492130979886) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030833297) (lf 9372062969021915398174) (lf 132503030833297) (lf 132503030833297)) (node (lf 16846151899) (lf 122056126218266) (lf 16846151899) (lf 16846151899)) (lf 70927023841377)) (node (node (lf 10330428896601853558792) (lf 131954482479200) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953542837) (lf 1135002771931267118) (lf 12953542837) (lf 12953542837)) (node (lf 1099008066820260036) (lf 122057602613296) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195173)) (node (node (lf 1351717) (lf 1135012668878323776) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 9372081028500401651824) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 132507192090855) (lf 3490145))) (node (node (node (lf 10134610055) (lf 878294296783290396) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 6862999529118679597084) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308438262509764628) (lf 120955809267726) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 17114816747)) (node (node (lf 5570207763) (lf 1135014320561684532) (lf 5570207763) (lf 5570207763)) (node (lf 16443154597) (lf 954855486422417448) (lf 16443154597) (lf 16443154597)) (node (lf 139103053766813) (lf 122057602613296) (lf 139103053766813) (lf 139103053766813)) (lf 70926620958785)) (node (node (lf 120407194837147) (lf 1135043458626453624) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148121757) (lf 9298239976024551850036) (lf 12148121757) (lf 12148121757)) (node (lf 1071983720075411622) (lf 122060555403356) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473717)) (node (node (lf 125905424130181) (lf 1117018061578109028) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768159698950) (lf 96766150443016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1657395039200722992) (lf 3285391)))) (node (node (node (node (lf 286727) (lf 3441021) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 8486340027006813945880) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 120955406614536) (lf 1695939) (lf 1695939)) (lf 2056403)) (node (node (lf 7379382255801213173892) (lf 107212987695134) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819226767) (lf 1080949679992864796) (lf 12819226767) (lf 12819226767)) (node (lf 999917328870719638) (lf 7231862348601457147924) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304224719069)) (node (node (lf 117108525703317) (lf 1135014321366990912) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 9298059827641410191404) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915261587614) (lf 130856648556636) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3514795)) (node (node (lf 14832345237) (lf 1134992877669023772) (lf 14832345237) (lf 14832345237)) (node (lf 17114341567) (lf 9150666030031676768320) (lf 17114341567) (lf 17114341567)) (lf 68727060930605) (lf 3260741))) (node (node (node (lf 1409359877) (lf 107213927612460) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222793) (lf 6198817663272125448220) (lf 101716705222793) (lf 101716705222793)) (node (lf 1958095) (lf 108861046964236) (lf 1958095) (lf 1958095)) (lf 16712114389)) (node (node (lf 85771571798148) (lf 878300894926897196) (lf 85771571798148) (lf 85771571798148)) (node (lf 11216124835161333678124) (lf 8412490003615593103390) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1794139) (lf 1261594) (lf 1794139) (lf 1794139)) (lf 141304358985951)) (node (node (lf 14429659287) (lf 1117009268907638868) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 9298239971626505338924) (lf 16711622809) (lf 16711622809)) (node (lf 59930162520101) (lf 107763145932836) (lf 59930162520101) (lf 59930162520101)) (lf 3293455)) (node (node (lf 999903581552459926) (lf 963864887921655852) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559289) (lf 1026937269984690260) (lf 17248559289) (lf 17248559289)) (lf 1135039063399415980) (lf 3359063))) (node (node (node (lf 11074183301) (lf 878304192119652376) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 7379472334386467536924) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 8781641047976964751372) (lf 14698586323) (lf 14698586323)) (lf 140754200461496)) (node (node (lf 927837191354318991) (lf 107214061436974) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 132504104607889) (lf 9371720700947792756776) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224371956933029675162) (lf 96768029491236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023808577)) (node (node (lf 10268893321) (lf 1035953271707844708) (lf 10268893321) (lf 10268893321)) (node (lf 12550840493) (lf 9372062977818008420398) (lf 12550840493) (lf 12550840493)) (node (lf 9003074083391570215076) (lf 8191345268403510935620) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408169)) (node (node (lf 55528357437477) (lf 1135017066924834888) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276696404162) (lf 7231754255613330292744) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 140203907735759) (lf 3457381))) (node (node (node (lf 13356032135) (lf 878304192388087836) (lf 13356032135) (lf 13356032135)) (node (lf 15906218149) (lf 837755299040804892) (lf 15906218149) (lf 15906218149)) (node (lf 14832804037) (lf 7231817312605183361044) (lf 14832804037) (lf 14832804037)) (lf 16846119099)) (node (node (lf 14161191059) (lf 954870335869190202) (lf 14161191059) (lf 14161191059)) (node (lf 516153) (lf 1035920280117837864) (lf 516153) (lf 516153)) (node (lf 138553297895580) (lf 108864805060676) (lf 138553297895580) (lf 138553297895580)) (lf 141304359002305)) (node (node (lf 981871590655615122) (lf 702645114417414168) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1135012671697354924) (lf 9371846811632964010042) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 8255283307) (lf 130856648556636) (lf 8255283307) (lf 8255283307)) (lf 3424567)) (node (node (lf 8412490009117514285188) (lf 1144050654458658936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1114120) (lf 1646665) (lf 1646665)) (lf 16175194289) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 9298023787849274884120) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (lf 8389599349)) (node (node (lf 7379454317793767399556) (lf 878296496611885096) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8781505959783715618958) (lf 8855464061865049227292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711868617) (lf 96766955749396) (lf 16711868617) (lf 16711868617)) (lf 17249050845)) (node (node (lf 6641530511650192507012) (lf 109964249792584) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825541145) (lf 9298113870836938735660) (lf 3825541145) (lf 3825541145)) (node (lf 193522637217886) (lf 130856782774366) (lf 193522637217886) (lf 193522637217886)) (lf 3211529)) (node (node (lf 17044242358287) (lf 1026907586123563038) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 9372062987713613070400) (lf 12819226783) (lf 12819226783)) (lf 13429788193594314407980) (lf 3211591))) (node (node (node (lf 2483134469) (lf 107215269789760) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802173576) (lf 6420223628153316507676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13893165199) (lf 8117306059743079727116) (lf 13893165199) (lf 13893165199)) (lf 16980549813)) (node (node (lf 1171471) (lf 963877534184423468) (lf 1171471) (lf 1171471)) (node (lf 97318524493969) (lf 8486340030305348829214) (lf 97318524493969) (lf 97318524493969)) (node (lf 8255168603) (lf 96767358402586) (lf 8255168603) (lf 8255168603)) (lf 1153061709118554334)) (node (node (lf 14429708439) (lf 1026938375871692886) (lf 14429708439) (lf 14429708439)) (node (lf 1414197357364863002) (lf 9372080991117006307372) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 13134604253569890156580) (lf 8707863092075386617892) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408153)) (node (node (lf 2617548835) (lf 1135001673762045996) (lf 2617548835) (lf 2617548835)) (node (lf 565315) (lf 1117024657037197408) (lf 565315) (lf 565315)) (lf 69826572574823) (lf 3195229))) (node (node (node (lf 1006706695) (lf 963877532842246168) (lf 1006706695) (lf 1006706695)) (node (lf 15906250925) (lf 8412490002516081475612) (lf 15906250925) (lf 15906250925)) (node (lf 14698569875) (lf 130851279847436) (lf 14698569875) (lf 14698569875)) (lf 8389615707)) (node (node (lf 97316511015049) (lf 878304193998700596) (lf 97316511015049) (lf 97316511015049)) (node (lf 1387139475112755220) (lf 864783493874843688) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 68725987057749) (lf 122056797306916) (lf 68725987057749) (lf 68725987057749)) (lf 70926889590897)) (node (node (lf 12416393353) (lf 1144039662764933220) (lf 12416393353) (lf 12416393353)) (node (lf 16980074669) (lf 8486340042399976734772) (lf 16980074669) (lf 16980074669)) (node (lf 1612345298024710182) (lf 8707863109667572662340) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3457327)) (node (node (lf 88255274414894044227608610) (lf 1135023663994601556) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026937276495052932) (lf 8190993954647226564616) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8855513644349823500462) (lf 3457383))) (node (node (node (lf 40134926082057) (lf 963877533110681628) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189316623) (lf 9297996768450533867548) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295802005) (lf 8707556838504631844884) (lf 14295802005) (lf 14295802005)) (lf 70926889492573)) (node (node (lf 1220629) (lf 1035935129162006586) (lf 1220629) (lf 1220629)) (node (lf 1396149973103722518) (lf 1144006672785342504) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 69825498701855) (lf 129755526299716) (lf 69825498701855) (lf 69825498701855)) (lf 141304224751857)) (node (node (lf 1286173) (lf 1134990678645768216) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 1080966172667281466) (lf 4362592303) (lf 4362592303)) (node (lf 15906726115) (lf 140752387571806) (lf 15906726115) (lf 15906726115)) (lf 3391803)) (node (node (lf 1368103) (lf 6862900447727854010392) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 8117306057544056471560) (lf 13490512069) (lf 13490512069)) (lf 17248952497) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 107213926793227) (lf 1335431) (lf 1335431)) (node (lf 10920724715757726105608) (lf 1116976278525444120) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6375989319) (lf 6493920523659648335884) (lf 6375989319) (lf 6375989319)) (lf 8389566565)) (node (node (lf 1155085) (lf 900827139132686376) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 9298239962830412316700) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295834777) (lf 120956211920916) (lf 14295834777) (lf 14295834777)) (lf 9445872513900345131228)) (node (node (lf 7822230220957683957892) (lf 1117002671837872200) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622761) (lf 1026915279752134700) (lf 12416622761) (lf 12416622761)) (node (lf 15504023779) (lf 2097280) (lf 15504023779) (lf 15504023779)) (lf 3195149)) (node (node (lf 87421577519247) (lf 1026913083681701928) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664705568816) (lf 1117002666804510792) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 139104127639781) (lf 3195211))) (node (node (node (lf 4630814725) (lf 125357412974692) (lf 4630814725) (lf 4630814725)) (node (lf 128654538801314) (lf 7822176177757792567324) (lf 128654538801314) (lf 128654538801314)) (node (lf 16174932113) (lf 8117450174931155845132) (lf 16174932113) (lf 16174932113)) (lf 9298276040562678857908)) (node (node (lf 9961593105864873598986) (lf 1080971124496269356) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318390276241) (lf 1116979577060327454) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832853203) (lf 8707745992987516633114) (lf 14832853203) (lf 14832853203)) (lf 1148555359906676926)) (node (node (lf 13745439023113) (lf 1135024766928781398) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056379) (lf 9150422825756193669166) (lf 2056379) (lf 2056379)) (node (lf 134706081079493) (lf 108863462883376) (lf 134706081079493) (lf 134706081079493)) (lf 3195163)) (node (node (lf 15235063971) (lf 1116994971833925690) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 1144050653250650208) (lf 1728707) (lf 1728707)) (lf 61029808201775) (lf 3162463))) (node (node (node (lf 9597689991) (lf 1080971123154092056) (lf 9597689991) (lf 9597689991)) (node (lf 1417357) (lf 9371720694350722990108) (lf 1417357) (lf 1417357)) (node (lf 64327672045637) (lf 107761669537806) (lf 64327672045637) (lf 64327672045637)) (lf 17114833147)) (node (node (lf 11879456909) (lf 107214464090164) (lf 11879456909) (lf 11879456909)) (node (lf 12416622757) (lf 9371810772940340330536) (lf 12416622757) (lf 12416622757)) (node (lf 12839492374438441861204) (lf 140748495257636) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889525313)) (node (node (lf 85232590831888008332066826) (lf 1144040762276560998) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16980123829) (lf 1080962874132398132) (lf 16980123829) (lf 16980123829)) (node (lf 130857387704518) (lf 120959567364166) (lf 130857387704518) (lf 130857387704518)) (lf 3309873)) (node (node (lf 125906229436579) (lf 136349106503776) (lf 125906229436579) (lf 125906229436579)) (node (lf 56629748359175) (lf 81372987424776) (lf 56629748359175) (lf 56629748359175)) (lf 70926084202605) (lf 3260781))) (node (node (node (lf 110511187370119) (lf 1080971123422527516) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 8855301932278463594524) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641470535) (lf 108861583835156) (lf 52232641470535) (lf 52232641470535)) (lf 14020102025499227553884)) (node (node (lf 46731190542357) (lf 900827140743299136) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564839) (lf 9298194933431208296488) (lf 1564839) (lf 1564839)) (node (lf 140202699612375) (lf 122059079008326) (lf 140202699612375) (lf 140202699612375)) (lf 1157564759124410608)) (node (node (lf 51129237020685) (lf 783712106733486108) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341791) (lf 9372062984415078187066) (lf 4228341791) (lf 4228341791)) (lf 16846282987) (lf 3408193)) (node (node (lf 6912598055) (lf 6862972505321892069400) (lf 6912598055) (lf 6912598055)) (node (lf 13490512009) (lf 8117360100739585015816) (lf 13490512009) (lf 13490512009)) (lf 1007715) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 9150395792063801491480) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 8707745983091911983112) (lf 876623) (lf 876623)) (lf 2007267)) (node (node (lf 110512261177481) (lf 900827138461597726) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040468655) (lf 8855392004271011168284) (lf 16040468655) (lf 16040468655)) (node (lf 14967038151) (lf 130851816718356) (lf 14967038151) (lf 14967038151)) (lf 139105067180253)) (node (node (lf 99516071190675) (lf 1035935129564659776) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 9372062974519473537064) (lf 4362543157) (lf 4362543157)) (node (lf 1004422578034032798) (lf 122060555403356) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227907)) (node (node (lf 14832345243) (lf 85771571429404) (lf 14832345243) (lf 14832345243)) (node (lf 12953575611) (lf 1116998268757999680) (lf 12953575611) (lf 12953575611)) (lf 68726792478821) (lf 3178821))) (node (node (node (lf 873787397950718084) (lf 107212853870620) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222821) (lf 9298275989428408090648) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449731087) (lf 84671790792716) (lf 7449731087) (lf 7449731087)) (lf 7852433461)) (node (node (lf 95117487743109) (lf 1116999921246863400) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695672361) (lf 6346436652957855711262) (lf 62125695672361) (lf 62125695672361)) (node (lf 136353804877976) (lf 90170288537626) (lf 136353804877976) (lf 136353804877976)) (lf 14093889002893577273406)) (node (node (lf 10268893331) (lf 1026937276360065108) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 8634112179769926238370) (lf 7305793448880598712356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162383)) (node (node (lf 122608365592719) (lf 864785696119324716) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575601) (lf 9298276015816687157320) (lf 12953575601) (lf 12953575601)) (lf 139104127590573) (lf 3375445))) (node (node (node (lf 10000375941) (lf 878287699444989976) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 9297915703657241051164) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107815056) (lf 8707754992490189996044) (lf 16107815056) (lf 16107815056)) (lf 206716776947768)) (node (node (lf 783713206245908614) (lf 900827139535339566) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751733905) (lf 8412490009113151242280) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967070875) (lf 8707863086577828479002) (lf 14967070875) (lf 14967070875)) (lf 70927023841345)) (node (node (lf 1261038683667218440) (lf 136352529055840) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953542829) (lf 1144009971320225838) (lf 12953542829) (lf 12953542829)) (node (lf 1099008066820260004) (lf 129754184122416) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227941)) (node (node (lf 29139809902627) (lf 1144019868133081152) (lf 29139809902627) (lf 29139809902627)) (node (lf 11953940559313576148996) (lf 9372081032898448162936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 140203907735787) (lf 3514795))) (node (node (node (lf 11208351879) (lf 878296495806578716) (lf 11208351879) (lf 11208351879)) (node (lf 11879686285) (lf 8855247889082935050268) (lf 11879686285) (lf 11879686285)) (node (lf 14832804051) (lf 122055320911886) (lf 14832804051) (lf 14832804051)) (lf 17114816731)) (node (node (lf 1812127763) (lf 1144021519816441908) (lf 1812127763) (lf 1812127763)) (node (lf 16443154581) (lf 9298113868637915480104) (lf 16443154581) (lf 16443154581)) (node (lf 138553297944788) (lf 1441840) (lf 138553297944788) (lf 138553297944788)) (lf 70926084087873)) (node (node (lf 120409073885339) (lf 1144050657881211000) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980025517) (lf 9298276004821570879540) (lf 16980025517) (lf 16980025517)) (node (lf 1925227) (lf 8707863122861712195676) (lf 1925227) (lf 1925227)) (lf 3506485)) (node (node (lf 125906229436549) (lf 1135032460087623780) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489772093634) (lf 107761266884616) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 141303419363565) (lf 3309935)))) (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 9150422813661565763608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794255) (lf 8707854069482969071624) (lf 1794255) (lf 1794255)) (lf 1859795)) (node (node (lf 7379454313395251101828) (lf 1026927928028200990) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040583343) (lf 1116978477548699676) (lf 16040583343) (lf 16040583343)) (node (lf 14430150857) (lf 8707601874500905631764) (lf 14430150857) (lf 14430150857)) (lf 17249050869)) (node (node (lf 99516071190661) (lf 1144021520621748288) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543145) (lf 9371846803936382615596) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329693) (lf 140752253354076) (lf 70925010329693) (lf 70925010329693)) (lf 3547567)) (node (node (lf 14832345229) (lf 1144000076923781148) (lf 14832345229) (lf 14832345229)) (node (lf 12819325103) (lf 9298239982621621616704) (lf 12819325103) (lf 12819325103)) (lf 68726792429613) (lf 3293509))) (node (node (node (lf 2483101701) (lf 107214061830190) (lf 2483101701) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 6862900449926877265948) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695887) (lf 120955675049996) (lf 1695887) (lf 1695887)) (lf 16712114357)) (node (node (lf 94567664820356) (lf 878307491996762156) (lf 94567664820356) (lf 94567664820356)) (node (lf 11216124835161333661736) (lf 9371720695450234617886) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6376104027) (lf 129752707727386) (lf 6376104027) (lf 6376104027)) (lf 141304358887647)) (node (node (lf 10671546515) (lf 1135023667417153620) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 9372026947921477763116) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 64328745918533) (lf 8707745998485074772004) (lf 64328745918533) (lf 64328745918533)) (lf 3326223)) (node (node (lf 999903581552459918) (lf 94567664451628) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17248559281) (lf 9298185950421209350228) (lf 17248559281) (lf 17248559281)) (lf 1135037413930598572) (lf 3408215))) (node (node (node (lf 13221666949) (lf 878307490654584856) (lf 13221666949) (lf 13221666949)) (node (lf 11879686309) (lf 7822194192156302082076) (lf 11879686309) (lf 11879686309)) (node (lf 14295916691) (lf 9445723834631716569100) (lf 14295916691) (lf 14295916691)) (lf 2056315)) (node (node (lf 927837191354310790) (lf 1026927929101942830) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7084346957107568115856) (lf 783718700582027304) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1810525) (lf 107763145932836) (lf 1810525) (lf 1810525)) (lf 70927023743073)) (node (node (lf 101715094446217) (lf 1080989267981631588) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550840477) (lf 7822257255745224917044) (lf 12550840477) (lf 12550840477)) (node (lf 1099008066820014244) (lf 120959433146436) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424553)) (node (node (lf 55528894308389) (lf 1144024266179592264) (lf 55528894308389) (lf 55528894308389)) (node (lf 954873085387358340) (lf 8117197971152999383048) (lf 954873085387358340) (lf 954873085387358340)) (lf 140203907735727) (lf 3359079))) (node (node (node (lf 7305658333200028598407) (lf 878307490923020316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 8486340029205837201436) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 7305604288900155785236) (lf 16443482325) (lf 16443482325)) (lf 9372081034554964132026)) (node (node (lf 14161207443) (lf 963877535123947578) (lf 14161207443) (lf 14161207443)) (node (lf 466983) (lf 1080956277062631464) (lf 466983) (lf 466983)) (node (lf 1826911) (lf 120959433146436) (lf 1826911) (lf 1826911)) (lf 141304358969585)) (node (node (lf 981886983952629915) (lf 756688309945958424) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1135012671697354908) (lf 8412670162993851039802) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7449960547) (lf 140752253354076) (lf 7449960547) (lf 7449960547)) (lf 3473719)) (node (node (lf 8412526037914533249156) (lf 1144052853481914492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 129751499767816) (lf 40136939708425) (lf 40136939708425)) (lf 17248952557) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 31339370061833) (lf 9371810764144247308312) (lf 31339370061833) (lf 31339370061833)) (node (lf 1925339) (lf 130851011411976) (lf 1925339) (lf 1925339)) (lf 8121131109)) (node (node (lf 106507) (lf 878300894658461736) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 9298185919634883772444) (lf 1450033) (lf 1450033)) (node (lf 14430052505) (lf 107762072190996) (lf 14430052505) (lf 14430052505)) (lf 16980549869)) (node (node (lf 7822122132367603810436) (lf 1026930679290298440) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639529) (lf 963864884700430380) (lf 8120639529) (lf 8120639529)) (node (lf 193522637217884) (lf 140752387571806) (lf 193522637217884) (lf 193522637217884)) (lf 3227913)) (node (node (lf 34636696870927) (lf 1116979578671136798) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 9372081002112122585152) (lf 17114325167) (lf 17114325167)) (lf 13429788193594314358828) (lf 3227975))) (node (node (node (lf 4630618117) (lf 116561319952468) (lf 4630618117) (lf 4630618117)) (node (lf 828759099802157192) (lf 6641584557038233780252) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16040845519) (lf 90169349013516) (lf 16040845519) (lf 16040845519)) (lf 16443547861)) (node (node (lf 25840603750407) (lf 107213927219244) (lf 25840603750407) (lf 25840603750407)) (node (lf 132503030849705) (lf 9150422816960100646942) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376087579) (lf 8117450182627737239578) (lf 6376087579) (lf 6376087579)) (lf 1153061709118554302)) (node (node (lf 14429642887) (lf 1035945575126450262) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 6862999539014284247086) (lf 1564859) (lf 1564859)) (node (lf 130307497681093) (lf 140748495257636) (lf 130307497681093) (lf 130307497681093)) (lf 3490073)) (node (node (lf 1306097770557636643) (lf 1144008873016803372) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 581699) (lf 1135039055815114848) (lf 581699) (lf 581699)) (lf 62129856897071) (lf 3244381))) (node (node (node (lf 4764803079) (lf 107212585041944) (lf 4764803079) (lf 4764803079)) (node (lf 1417381) (lf 8855211860285916020764) (lf 1417381) (lf 1417381)) (node (lf 8043744303020015894674) (lf 140746884644876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615675)) (node (node (lf 9731956873) (lf 878307492533633076) (lf 9731956873) (lf 9731956873)) (node (lf 1387172460663054372) (lf 8855301938875533361192) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 53332555767837) (lf 1343524) (lf 53332555767837) (lf 53332555767837)) (lf 70926889590881)) (node (node (lf 828746454143238280) (lf 1080990367493259366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980074653) (lf 9150422829054728552500) (lf 16980074653) (lf 16980074653)) (node (lf 131407143526599) (lf 129755526299716) (lf 131407143526599) (lf 131407143526599)) (lf 3178801)) (node (node (lf 88255274378863047984037892) (lf 117657408634966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 81372987424776) (lf 1630279) (lf 1630279)) (lf 9372026984762365821102) (lf 3178861))) (node (node (node (lf 9740061028098481635332) (lf 107212853477404) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 34637904994319) (lf 7379562406379015110684) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443416725) (lf 90169885884436) (lf 16443416725) (lf 16443416725)) (lf 68727329366109)) (node (node (lf 29138736029715) (lf 1080971125435793466) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564857) (lf 8855464068462118993960) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 130855037943876) (lf 69825364451359) (lf 69825364451359)) (lf 141304224751809)) (node (node (lf 15944730714125) (lf 1143997877900525592) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592287) (lf 1116994970223116346) (lf 4362592287) (lf 4362592287)) (node (lf 16846266603) (lf 130857722298476) (lf 16846266603) (lf 16846266603)) (lf 3522875)) (node (node (lf 3154452519) (lf 6862945483724127797272) (lf 3154452519) (lf 3154452519)) (node (lf 110514274869385) (lf 8191093033839028895752) (lf 110514274869385) (lf 110514274869385)) (lf 1153054011731837104) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 107214866432011) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145800) (lf 1134990677303361560) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7449731143) (lf 8117234002149041668108) (lf 7449731143) (lf 7449731143)) (lf 8389566549)) (node (node (lf 1206980094170578948) (lf 954870334661230632) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35737416622121) (lf 9372026939125384740892) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711852185) (lf 9445723839029763080212) (lf 16711852185) (lf 16711852185)) (lf 2089087)) (node (node (lf 7822230220957885309060) (lf 1135017070347386952) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 1080958476085887020) (lf 12416622745) (lf 12416622745)) (node (lf 15772459235) (lf 130857722298476) (lf 15772459235) (lf 15772459235)) (lf 3244301)) (node (node (lf 122606218076311) (lf 1116985076229275688) (lf 122606218076311) (lf 122606218076311)) (node (lf 1441222253865320504) (lf 1135017065582428232) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 139104127639725) (lf 3244363))) (node (node (node (lf 9463472261) (lf 126456924602470) (lf 9463472261) (lf 9463472261)) (node (lf 128655344124076) (lf 7895963154052764991516) (lf 128655344124076) (lf 128655344124076)) (node (lf 16174882961) (lf 107761535320076) (lf 16174882961) (lf 16174882961)) (lf 2039929)) (node (node (lf 81605370723245044522893318) (lf 1116999921515298860) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 132503030833321) (lf 1134993975838244894) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846135515) (lf 108861986488346) (lf 16846135515) (lf 16846135515)) (lf 2105473)) (node (node (lf 31337759285257) (lf 1144031966183538774) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856923) (lf 9371846805035894243374) (lf 16845856923) (lf 16845856923)) (node (lf 134706081079461) (lf 8191345257408394657840) (lf 134706081079461) (lf 134706081079461)) (lf 3277083)) (node (node (lf 1368227) (lf 1135009370343440442) (lf 1368227) (lf 1368227)) (node (lf 1859779) (lf 1144052852273938528) (lf 1859779) (lf 1859779)) (lf 110621361578709332567834702) (lf 3318163))) (node (node (node (lf 10134560903) (lf 1116999920173121560) (lf 10134560903) (lf 10134560903)) (node (lf 1941677) (lf 6862972507520915324956) (lf 1941677) (lf 1941677)) (node (lf 51132995510293) (lf 120955809267726) (lf 51132995510293) (lf 51132995510293)) (lf 16980599019)) (node (node (lf 11879456905) (lf 1026927929504596020) (lf 11879456905) (lf 11879456905)) (node (lf 12416622741) (lf 900812290893873192) (lf 12416622741) (lf 12416622741)) (node (lf 12839366271999406669852) (lf 107763951239216) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889394241)) (node (node (lf 85232590957988797898440714) (lf 1117024662070427760) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953428125) (lf 1116991671688233012) (lf 12953428125) (lf 12953428125)) (node (lf 130857387704486) (lf 122059079008326) (lf 130857387704486) (lf 130857387704486)) (lf 3375413)) (node (node (lf 99517413531813) (lf 138548129792096) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 84671522357256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856946225) (lf 3309933))) (node (node (node (lf 84122371432581) (lf 1116999920441557020) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328850567594819598) (lf 9150449837458353291292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1540282755446358038) (lf 120956211920916) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 14020088513050675347548)) (node (node (lf 46732801155093) (lf 954870336271843392) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564823) (lf 9150666016837537234984) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 1622086) (lf 122610245099679) (lf 122610245099679)) (lf 1157564759124410560)) (node (node (lf 10537361557) (lf 837755302262030364) (lf 10537361557) (lf 10537361557)) (node (lf 8523341883) (lf 900825485033406528) (lf 8523341883) (lf 8523341883)) (lf 1958123) (lf 3440961)) (node (node (lf 11342766243) (lf 783709904489005080) (lf 11342766243) (lf 11342766243)) (node (lf 1646789) (lf 96766150443016) (lf 1646789) (lf 1646789)) (lf 1007699) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 7822257240352062128152) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 108860778528776) (lf 876635) (lf 876635)) (lf 2007251)) (node (node (lf 110512261243017) (lf 954870333990141982) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419407) (lf 8855401011470265925660) (lf 11745419407) (lf 11745419407)) (node (lf 14967038103) (lf 140747421515796) (lf 14967038103) (lf 14967038103)) (lf 16980599021)) (node (node (lf 99516339626131) (lf 1080971125838446656) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639465) (lf 9372080988917983051816) (lf 3825639465) (lf 3825639465)) (node (lf 1144036915530088606) (lf 1802332) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3252619)) (node (node (lf 10537312397) (lf 1080949682140479516) (lf 10537312397) (lf 10537312397)) (node (lf 12953575599) (lf 1135012667535917120) (lf 12953575599) (lf 12953575599)) (lf 68727060930661) (lf 3195205))) (node (node (node (lf 1089541) (lf 107212988088350) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 9372062965723380514840) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695943) (lf 96766418878476) (lf 1695943) (lf 1695943)) (lf 16980582645)) (node (node (lf 95118293082253) (lf 1135014319756378152) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446953) (lf 7895981169550786134046) (lf 62126769446953) (lf 62126769446953)) (node (lf 136353804779672) (lf 108861986488346) (lf 136353804779672) (lf 136353804779672)) (lf 14093889002892771967038)) (node (node (lf 10671562903) (lf 1035944475614822484) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 9298185928430976794668) (lf 12416524441) (lf 12416524441)) (node (lf 1876069) (lf 8117450188125295378468) (lf 1876069) (lf 1876069)) (lf 3211535)) (node (node (lf 855771350710796430) (lf 900814493138354220) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17248559295) (lf 9372062992111659581512) (lf 17248559295) (lf 17248559295)) (lf 1135039063399416036) (lf 3391829))) (node (node (node (lf 11074117765) (lf 878296495538143256) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 9371702679952213475356) (lf 59926672416805) (lf 59926672416805)) (node (lf 16107765904) (lf 120955675049996) (lf 16107765904) (lf 16107765904)) (lf 17249018101)) (node (node (lf 927828394321764486) (lf 954870335063883822) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132504104607913) (lf 8855211866882985787432) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569883) (lf 129752707727386) (lf 14698569883) (lf 14698569883)) (lf 70927023808625)) (node (node (lf 84122774184073) (lf 138551552344160) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953542813) (lf 9298239972726016966702) (lf 12953542813) (lf 12953542813)) (node (lf 1062975421309026468) (lf 130853695766576) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309861)) (node (node (lf 55528894275619) (lf 109960827240520) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115941660810297348) (lf 5682227753418909384712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 140203907735783) (lf 3539297))) (node (node (node (lf 13355835527) (lf 878297595318222876) (lf 13355835527) (lf 13355835527)) (node (lf 15906250925) (lf 9371756723147742019612) (lf 15906250925) (lf 15906250925)) (node (lf 14295916741) (lf 84672327663636) (lf 14295916741) (lf 14295916741)) (lf 17114816699)) (node (node (lf 10134659219) (lf 878307492936286266) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 9371900844932887904296) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510666338460) (lf 129754184122416) (lf 121510666338460) (lf 121510666338460)) (lf 141304359002361)) (node (node (lf 120409073901723) (lf 1144052852273938499) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980025501) (lf 9372062981116543303732) (lf 16980025501) (lf 16980025501)) (node (lf 7449976939) (lf 9445732885811436437596) (lf 7449976939) (lf 7449976939)) (lf 3522869)) (node (node (lf 6641602578041397330052) (lf 1135039057157390448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 108860778528776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175194349) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 9297996766251510611992) (lf 1384489) (lf 1384489)) (node (lf 1925327) (lf 122054918258696) (lf 1925327) (lf 1925327)) (lf 137455329886418)) (node (node (lf 7379454317793297612932) (lf 1144001175226966046) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452239) (lf 1134992876326617116) (lf 16040452239) (lf 16040452239)) (node (lf 16711868629) (lf 7231916391796985692180) (lf 16711868629) (lf 16711868629)) (lf 141304224653533)) (node (node (lf 117110136316053) (lf 954873085252239432) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 954857685445673004) (lf 4362543129) (lf 4362543129)) (node (lf 1585337444088922204) (lf 1818718) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3383707)) (node (node (lf 990878240020267148) (lf 963857191340261406) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325087) (lf 9372026958916594040896) (lf 12819325087) (lf 12819325087)) (lf 13429788193594314408036) (lf 3342661))) (node (node (node (lf 4630585349) (lf 107214464483380) (lf 4630585349) (lf 4630585349)) (node (lf 828759099802173604) (lf 8412426952121298173980) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14966972615) (lf 1146892) (lf 14966972615) (lf 14966972615)) (lf 16980549861)) (node (node (lf 94568470151309) (lf 900827139401121836) (lf 94568470151309) (lf 94568470151309)) (node (lf 106114751783085) (lf 6862999530218191224862) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869907) (lf 7305649328194964455450) (lf 6241869907) (lf 6241869907)) (lf 140204578824415)) (node (node (lf 14429642899) (lf 1144030866671910996) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 9298276000423524368428) (lf 1531963) (lf 1531963)) (node (lf 59930162274341) (lf 8191345250811324891172) (lf 59930162274341) (lf 59930162274341)) (lf 3277077)) (node (node (lf 999903581552427150) (lf 1026915282704957484) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1153027620231119024) (lf 1080981565830070358) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1135039063399366828) (lf 3539287))) (node (node (node (lf 13221798021) (lf 900827138058944536) (lf 13221798021) (lf 13221798021)) (node (lf 1450157) (lf 7895981168451274506268) (lf 1450157) (lf 1450157)) (node (lf 14698602707) (lf 122055186694156) (lf 14698602707) (lf 14698602707)) (lf 8523849851)) (node (node (lf 97316511015053) (lf 1116999921649516590) (lf 97316511015053) (lf 97316511015053)) (node (lf 8855301943827363070096) (lf 9297942731852075089960) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 68725987057755) (lf 108862657576996) (lf 68725987057755) (lf 68725987057755)) (lf 70927023743041)) (node (node (lf 10268876937) (lf 1117018065000661092) (lf 10268876937) (lf 10268876937)) (node (lf 16980074677) (lf 7896044232040197341236) (lf 16980074677) (lf 16980074677)) (node (lf 1892455) (lf 8707854102468317904964) (lf 1892455) (lf 1892455)) (lf 3457321)) (node (node (lf 55528894341157) (lf 116557897007188) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 76974940848136) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 140203773452463) (lf 3408231))) (node (node (node (lf 1122313) (lf 900827138327379996) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 8855274910680699322396) (lf 15906218125) (lf 15906218125)) (node (lf 14832803989) (lf 8191048004439824875540) (lf 14832803989) (lf 14832803989)) (lf 2072701)) (node (node (lf 14161240211) (lf 107214866743354) (lf 14161240211) (lf 14161240211)) (node (lf 516135) (lf 1116985074618466344) (lf 516135) (lf 516135)) (node (lf 69825498701911) (lf 122058944790596) (lf 69825498701911) (lf 69825498701911)) (lf 141304358969537)) (node (node (lf 981886983818403986) (lf 810731505474502680) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1135012671294636188) (lf 8486457139288823463994) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 8255299691) (lf 129757271130206) (lf 8255299691) (lf 8255299691)) (lf 3522871)) (node (node (lf 8412526040113556504708) (lf 6198808653873847435288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 180324806475844) (lf 130851011411976) (lf 180324806475844) (lf 180324806475844)) (lf 141303419347121) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 9371846792941266337816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128657491869890) (lf 8117206980551277395980) (lf 128657491869890) (lf 128657491869890)) (lf 8121131093)) (node (node (lf 122891) (lf 878304193193394216) (lf 122891) (lf 122891)) (node (lf 26941189365801) (lf 9371972895929856196636) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711868569) (lf 8707745989688981749780) (lf 16711868569) (lf 16711868569)) (lf 16980549853)) (node (node (lf 7822230220957885309074) (lf 1035937878545055816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639513) (lf 8412679162496524402732) (lf 8120639513) (lf 8120639513)) (node (lf 1859683) (lf 1933420) (lf 1859683) (lf 1859683)) (lf 3326217)) (node (node (lf 52228882915343) (lf 1134993977180651550) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 9371900862525073948744) (lf 17114325151) (lf 17114325151)) (lf 132507057873125) (lf 3424585))) (node (node (node (lf 2483200005) (lf 117660831580246) (lf 2483200005) (lf 2483200005)) (node (lf 12550791341) (lf 6862945485923151052828) (lf 12550791341) (lf 12550791341)) (node (lf 14966972559) (lf 8117360102938608271372) (lf 14966972559) (lf 14966972559)) (lf 16443547829)) (node (node (lf 9961593097067773902854) (lf 1026927928967725100) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751783057) (lf 9297996769550045495326) (lf 106114751783057) (lf 106114751783057)) (node (lf 8255135771) (lf 8191237158922709663770) (lf 8255135771) (lf 8255135771)) (lf 1153061709118423230)) (node (node (lf 7895918115861830975622) (lf 1080981571400237142) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325083) (lf 7822257252446690033710) (lf 12819325083) (lf 12819325083)) (node (lf 130307497681061) (lf 8117450194722365145136) (lf 130307497681061) (lf 130307497681061)) (lf 3522841)) (node (node (lf 11208532131) (lf 102264245846074) (lf 11208532131) (lf 11208532131)) (node (lf 1614019) (lf 1144046255204073568) (lf 1614019) (lf 1614019)) (lf 61030076833839) (lf 3277149))) (node (node (node (lf 1543626759) (lf 1026927927625547800) (lf 1543626759) (lf 1543626759)) (node (lf 11611185293) (lf 9150359765465805717532) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 81373390077966) (lf 1744981) (lf 1744981)) (lf 8523833435)) (node (node (lf 11879456911) (lf 900827139937992756) (lf 11879456911) (lf 11879456911)) (node (lf 1387172460663054356) (lf 9150449844055423057960) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 68725987057693) (lf 129753378816036) (lf 68725987057693) (lf 68725987057693)) (lf 70926889590849)) (node (node (lf 1269787) (lf 1117019164512288870) (lf 1269787) (lf 1269787)) (node (lf 12953493677) (lf 9297996781644673400884) (lf 12953493677) (lf 12953493677)) (node (lf 131407143526567) (lf 130855037943876) (lf 131407143526567) (lf 131407143526567)) (lf 3211569)) (node (node (lf 88255274414894044227608580) (lf 1144031962760986710) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630151028807) (lf 7231790284410349322248) (lf 56630151028807) (lf 56630151028807)) (lf 9372022478413690945710) (lf 3195245))) (node (node (node (lf 9740205143286557491204) (lf 1026927927893983260) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61027123601455) (lf 864776896805077020) (lf 61027123601455) (lf 61027123601455)) (node (lf 9003002017000365523092) (lf 96766955749396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020102025499227619436)) (node (node (lf 46730922074131) (lf 1116999922454822970) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515687) (lf 9298185926231953539112) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 140750642741316) (lf 69825364418591) (lf 69825364418591)) (lf 141304224686273)) (node (node (lf 51129237069845) (lf 756690508969213980) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523358271) (lf 9150620990736868098106) (lf 8523358271) (lf 8523358271)) (lf 1941739) (lf 3350935)) (node (node (lf 6912548903) (lf 774702705234247704) (lf 6912548903) (lf 6912548903)) (node (lf 1646791) (lf 7231916385199915925512) (lf 1646791) (lf 1646791)) (lf 1007733) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 107215269134347) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 1143997876692320280) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302181903) (lf 81373255860236) (lf 5302181903) (lf 5302181903)) (lf 8389566517)) (node (node (lf 1206988890263601156) (lf 107213658783784) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62125695688745) (lf 9298275991627431346204) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711753881) (lf 122055723565076) (lf 16711753881) (lf 16711753881)) (lf 70927023726687)) (node (node (lf 2080579607) (lf 1144024269602144328) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 1116987273641721900) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 140753327095916) (lf 15369789603) (lf 15369789603)) (lf 3260685)) (node (node (lf 105014032031887) (lf 1134999474738790440) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441222253865320496) (lf 1144024264971386952) (lf 1441222253865320496) (lf 1441222253865320496)) (lf 139104396091621) (lf 3260747))) (node (node (node (lf 10000343173) (lf 136352529252472) (lf 10000343173) (lf 10000343173)) (node (lf 128655344107682) (lf 756690505747988508) (lf 128655344107682) (lf 128655344107682)) (node (lf 16107815112) (lf 8707745985290935238668) (lf 16107815112) (lf 16107815112)) (lf 206716776947828)) (node (node (lf 87420906365063) (lf 1135014320024813612) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766673) (lf 1144001175227203614) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853147) (lf 8191345245313766752282) (lf 14832853147) (lf 14832853147)) (lf 70927023841401)) (node (node (lf 10330428896601853558792) (lf 125357412614240) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819325083) (lf 1080959575597514798) (lf 12819325083) (lf 12819325083)) (node (lf 130307497435301) (lf 120958090969136) (lf 130307497435301) (lf 130307497435301)) (lf 3440927)) (node (node (lf 15235080355) (lf 105562780729408) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 9298276037806919712880) (lf 1613893) (lf 1613893)) (lf 110620845065368920025317422) (lf 3375457))) (node (node (node (lf 11208302727) (lf 1135014318682636312) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 7084333436405832597532) (lf 15906218125) (lf 15906218125)) (node (lf 12544308438262509879364) (lf 1163278) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980599003)) (node (node (lf 792713258540826760) (lf 1080971125033140276) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101716973625493) (lf 9298059825442386935848) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441861148) (lf 108863462883376) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926621089889)) (node (node (lf 85232590957989897410068490) (lf 1135039060579942512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16980123821) (lf 1135006070466150452) (lf 16980123821) (lf 16980123821)) (node (lf 127008761233574) (lf 129755660517446) (lf 127008761233574) (lf 127008761233574)) (lf 3391797)) (node (node (lf 125905692598437) (lf 139647641436256) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 6493947543058389352456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 70926084202545) (lf 3342701))) (node (node (node (lf 110511187370117) (lf 1135014318951071772) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702695) (lf 9371810766343270563868) (lf 11879702695) (lf 11879702695)) (node (lf 14967038163) (lf 122055723565076) (lf 14967038163) (lf 14967038163)) (lf 14020102025498824900700)) (node (node (lf 46732801187861) (lf 963877535526600768) (lf 46732801187861) (lf 46732801187861)) (node (lf 1368215) (lf 9298239969427482083368) (lf 1368215) (lf 1368215)) (node (lf 140202699612319) (lf 129755660517446) (lf 140202699612319) (lf 140202699612319)) (lf 1157564759124345024)) (node (node (lf 121506572230805) (lf 864776900026302492) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228243487) (lf 9298059838636526469184) (lf 4228243487) (lf 4228243487)) (lf 1925347) (lf 3473729)) (node (node (lf 11745435815) (lf 9150368770466037219352) (lf 11745435815) (lf 11745435815)) (node (lf 13490495625) (lf 8781442887394336833544) (lf 13490495625) (lf 13490495625)) (lf 811091) (lf 3539321))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 11745419399) (lf 837753100017549336) (lf 11745419399) (lf 11745419399)) (node (lf 12175328519692063621130) (lf 8191345235418162102280) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2056419)) (node (node (lf 6198790635083801870468) (lf 963877533244899358) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452263) (lf 1026906483659112476) (lf 16040452263) (lf 16040452263)) (node (lf 14430036119) (lf 6493992585651732906004) (lf 14430036119) (lf 14430036119)) (lf 16980599005)) (node (node (lf 99516339658901) (lf 1116999922857476160) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 8412553061706957799468) (lf 3825639449) (lf 3825639449)) (node (lf 1144036915530023070) (lf 129757136912476) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3326211)) (node (node (lf 121506572181645) (lf 1116978479159509020) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 1144019866924875840) (lf 12953575583) (lf 12953575583)) (lf 62129722662957) (lf 3227973))) (node (node (node (lf 872488965) (lf 107213659177000) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 9372080980121890029592) (lf 101716168319113) (lf 101716168319113)) (node (lf 1827023) (lf 107761535320076) (lf 1827023) (lf 1827023)) (lf 16712114405)) (node (node (lf 774704907479523460) (lf 1144021519011135528) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11216124826914795126824) (lf 774706003769131038) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136353670561944) (lf 120956614574106) (lf 136353670561944) (lf 136353670561944)) (lf 141304358985967)) (node (node (lf 10268893319) (lf 1080980471888609364) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 9150666019036560490540) (lf 16711622825) (lf 16711622825)) (node (lf 59930162520133) (lf 8191237164420267802660) (lf 59930162520133) (lf 59930162520133)) (lf 3244303)) (node (node (lf 999886538786652302) (lf 954857688666898476) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953526449) (lf 9372081006510169096264) (lf 12953526449) (lf 12953526449)) (lf 1080994218402152620) (lf 3490133))) (node (node (node (lf 13221601413) (lf 878300893584719896) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 6862963500321660567580) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 8707854071681992327180) (lf 5839167571) (lf 5839167571)) (lf 16712114361)) (node (node (lf 927837190414786694) (lf 963877534318641198) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030800529) (lf 9297933724652820332584) (lf 132503030800529) (lf 132503030800529)) (node (lf 16846119067) (lf 140747824168986) (lf 16846119067) (lf 16846119067)) (lf 70927023808609)) (node (node (lf 10268893333) (lf 139651063988320) (lf 10268893333) (lf 10268893333)) (node (lf 16980123835) (lf 9298276001523035996206) (lf 16980123835) (lf 16980123835)) (node (lf 1099004218327990436) (lf 140749300564016) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375401)) (node (node (lf 29140078370853) (lf 1117002668415320136) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565910645915652) (lf 76974940848136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132507192058031) (lf 3391845))) (node (node (node (lf 13355901063) (lf 878300893853155356) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577741) (lf 7822257242551085383708) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916693) (lf 6051225691885624573972) (lf 14295916693) (lf 14295916693)) (lf 16846250171)) (node (node (lf 10403094675) (lf 900827140340645946) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 1026913080728879144) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 138553297944732) (lf 130853695766576) (lf 138553297944732) (lf 138553297944732)) (lf 141304359002353)) (node (node (lf 837756402579759250) (lf 1144052856904466556) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16979959965) (lf 9372080995515052818484) (lf 16979959965) (lf 16979959965)) (node (lf 7315742819) (lf 129757136912476) (lf 7315742819) (lf 7315742819)) (lf 3359031)) (node (node (lf 8412526040113757855906) (lf 1135043455203901560) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 120955406614536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17248952559) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 864774697781821464) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794243) (lf 8781650052977196253192) (lf 1794243) (lf 1794243)) (lf 2007157)) (node (node (lf 7379454317793767399558) (lf 1144021518340046878) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458745999) (lf 1144000075715575836) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150809) (lf 7305703368091958116372) (lf 14430150809) (lf 14430150809)) (lf 17249050861)) (node (node (lf 117110136348821) (lf 963880284506996808) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705081) (lf 8412670155297269645356) (lf 8120705081) (lf 8120705081)) (node (lf 1585337444088922204) (lf 129757271130206) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3178761)) (node (node (lf 1302559) (lf 86871083057182) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 9298276011418640646208) (lf 17114325179) (lf 17114325179)) (lf 13429734148749317144620) (lf 3162439))) (node (node (node (lf 1409392645) (lf 107214867136570) (lf 1409392645) (lf 1409392645)) (node (lf 792726454291169416) (lf 6346436651858344083484) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040714439) (lf 129751768203276) (lf 16040714439) (lf 16040714439)) (lf 16980549845)) (node (node (lf 94568470126724) (lf 954870334929666092) (lf 94568470126724) (lf 94568470126724)) (node (lf 106114751783081) (lf 837756398552432670) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241869851) (lf 8191093043734633545754) (lf 6241869851) (lf 6241869851)) (lf 140203773386943)) (node (node (lf 10671546503) (lf 117660831187030) (lf 10671546503) (lf 10671546503)) (node (lf 172631513350203) (lf 9372062976718496792620) (lf 172631513350203) (lf 172631513350203)) (node (lf 13134604257418382426148) (lf 8707854084876131860516) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375385)) (node (node (lf 1335331) (lf 1116987275252531244) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1135032458745249888) (lf 1597507) (lf 1597507)) (lf 1957999) (lf 3178845))) (node (node (node (lf 1105927) (lf 954870333587488792) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 774704904257503260) (lf 11879686285) (lf 11879686285)) (node (lf 14430134419) (lf 129751768203276) (lf 14430134419) (lf 14430134419)) (lf 8389615723)) (node (node (lf 9731956877) (lf 1135014320159031342) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 6862999535715749363752) (lf 1482805) (lf 1482805)) (node (lf 51133398294557) (lf 120957285662756) (lf 51133398294557) (lf 51133398294557)) (lf 70927023611969)) (node (node (lf 12416393365) (lf 1135032463510175844) (lf 12416393365) (lf 12416393365)) (node (lf 12550774941) (lf 837768493180338228) (lf 12550774941) (lf 12550774941)) (node (lf 1612349146651181094) (lf 9445723865418042146884) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3440943)) (node (node (lf 88253503491431971867082756) (lf 1026937272937513044) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 8781280757807751200776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9372026984762366017742) (lf 3424615))) (node (node (node (lf 40133852209159) (lf 954870333855924252) (lf 40133852209159) (lf 40133852209159)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 84672327663636) (lf 16443416773) (lf 16443416773)) (lf 68727732019293)) (node (node (lf 945840594210685075) (lf 1026927929907249210) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 319511) (lf 1134999473396383784) (lf 319511) (lf 319511)) (node (lf 53332690001951) (lf 1605700) (lf 53332690001951) (lf 53332690001951)) (lf 141304358904001)) (node (node (lf 981886983952621714) (lf 1116976280136253464) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592315) (lf 9150548933142830039098) (lf 4362592315) (lf 4362592315)) (node (lf 16040960235) (lf 130856782774366) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 8412526040113757855876) (lf 6862891440528599253016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 140746616209416) (lf 13490512069) (lf 13490512069)) (lf 16175177905) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145828) (lf 1080947480969609240) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695823) (lf 81373255860236) (lf 1695823) (lf 1695823)) (lf 8121131061)) (node (node (lf 221195) (lf 878307491728326696) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 9150666010240467468316) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711852233) (lf 108861583835156) (lf 16711852233) (lf 16711852233)) (lf 16980484317)) (node (node (lf 7822230218758660702340) (lf 1080973874818842696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 9371909854331165917228) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 1949806) (lf 6913040483) (lf 6913040483)) (lf 3178765)) (node (node (lf 10551960982613777399830) (lf 1144001176435408926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 9371909869724328706120) (lf 1581121) (lf 1581121)) (lf 139104396091627) (lf 3162443))) (node (node (node (lf 4630683653) (lf 13087408224) (lf 4630683653) (lf 4630683653)) (node (lf 102266259734690) (lf 7084306414808068325404) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040714383) (lf 96766418878476) (lf 16040714383) (lf 16040714383)) (lf 16443416757)) (node (node (lf 9961593105863866925062) (lf 1035935128222482476) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132504104607919) (lf 9371846796239801221150) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967087323) (lf 107762474844186) (lf 14967087323) (lf 14967087323)) (lf 1153061708313116862)) (node (node (lf 1253401) (lf 1117010368419266646) (lf 1253401) (lf 1253401)) (node (lf 1532059) (lf 8412553062806469427246) (lf 1532059) (lf 1532059)) (node (lf 125909316706469) (lf 107763951239216) (lf 125909316706469) (lf 125909316706469)) (lf 3162395)) (node (node (lf 1351843) (lf 1026922979286351930) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1135043453861691488) (lf 1630403) (lf 1630403)) (lf 69826438291503) (lf 3293533))) (node (node (node (lf 4764852231) (lf 1035935126880305176) (lf 4764852231) (lf 4764852231)) (node (lf 15906218149) (lf 9297933718055750565916) (lf 15906218149) (lf 15906218149)) (node (lf 46734814781461) (lf 81373390077966) (lf 46734814781461) (lf 46734814781461)) (lf 8523833403)) (node (node (lf 9731940489) (lf 954870335466537012) (lf 9731940489) (lf 9731940489)) (node (lf 11363716797751741415444) (lf 9298023796645367906344) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 68725718556701) (lf 130852890460196) (lf 68725718556701) (lf 68725718556701)) (lf 70926889525345)) (node (node (lf 32437673631771) (lf 1135033563021803622) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953493661) (lf 9371846808334429126708) (lf 12953493661) (lf 12953493661)) (node (lf 131407143297191) (lf 140750642741316) (lf 131407143297191) (lf 131407143297191)) (lf 3244337)) (node (node (lf 125905424130211) (lf 125353990062176) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 8191020976244990836744) (lf 56630687899719) (lf 56630687899719)) (lf 1974385) (lf 3244397))) (node (node (node (lf 9740205152082650513412) (lf 1035935127148740636) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026184060943) (lf 8412580074508629049372) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 107762072190996) (lf 1761367) (lf 1761367)) (lf 14020102025499227619420)) (node (node (lf 29139004497941) (lf 1135014320964337722) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515671) (lf 9371972902526925963304) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664121374) (lf 120959567364166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141303956250817)) (node (node (lf 51129237069837) (lf 774704907478728732) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 9298276008120105762874) (lf 4228341807) (lf 4228341807)) (lf 16040943843) (lf 3375425)) (node (node (lf 6912532515) (lf 9150359763266782461976) (lf 6912532515) (lf 6912532515)) (node (lf 13490512009) (lf 7305703361494888349704) (lf 13490512009) (lf 13490512009)) (lf 958547) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 125357412614155) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 9150666008041444212760) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 9445399575458545303564) (lf 7449862223) (lf 7449862223)) (lf 7852564565)) (node (node (lf 1206988891270258698) (lf 1026927928699289640) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 62126769446959) (lf 9372062967922403770396) (lf 62126769446959) (lf 62126769446959)) (node (lf 136353804878024) (lf 8707863083279293595668) (lf 136353804878024) (lf 136353804878024)) (lf 14093889002893577404510)) (node (node (lf 5838675991) (lf 963886881576763476) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 1135001672419639340) (lf 12953526441) (lf 12953526441)) (node (lf 15772475619) (lf 140753461313646) (lf 15772475619) (lf 15772475619)) (lf 3293453)) (node (node (lf 122606218076303) (lf 1144006673993547816) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806492703664705568816) (lf 9371972920119112007752) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 132507057823917) (lf 3293515))) (node (node (node (lf 11074084997) (lf 138551552508028) (lf 11074084997) (lf 11074084997)) (node (lf 128655344124066) (lf 8412471988117571960860) (lf 128655344124066) (lf 128655344124066)) (node (lf 13826064528) (lf 8117459182130410602508) (lf 13826064528) (lf 13826064528)) (lf 1693423836756607032)) (node (node (lf 96217938927759) (lf 878300895061114926) (lf 96217938927759) (lf 96217938927759)) (node (lf 132504104607917) (lf 9298275992726942973982) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070931) (lf 120956614574106) (lf 14967070931) (lf 14967070931)) (lf 70927023841393)) (node (node (lf 1261038683667218452) (lf 126456924258400) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16845856923) (lf 1116988373153349678) (lf 16845856923) (lf 16845856923)) (node (lf 134705543946405) (lf 8707854091473201627184) (lf 134705543946405) (lf 134705543946405)) (lf 3457315)) (node (node (lf 1859747) (lf 1116998270368809024) (lf 1859747) (lf 1859747)) (node (lf 55531042054213) (lf 9372063014101892137072) (lf 55531042054213) (lf 55531042054213)) (lf 110621361578709332567638062) (lf 3440993))) (node (node (node (lf 13355786375) (lf 1144021517937393688) (lf 13355786375) (lf 13355786375)) (node (lf 11879686309) (lf 8855220867485170778140) (lf 11879686309) (lf 11879686309)) (node (lf 12544308438262509879316) (lf 96766553096206) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980598971)) (node (node (lf 1812111379) (lf 1116999922052169780) (lf 1812111379) (lf 1812111379)) (node (lf 12148056213) (lf 9371846801737359360040) (lf 12148056213) (lf 12148056213)) (node (lf 12839492372788973043740) (lf 120958090969136) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926621089857)) (node (node (lf 102815008792731) (lf 1144046259834699888) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980123805) (lf 1144013269855109172) (lf 16980123805) (lf 16980123805)) (node (lf 130857387475110) (lf 130855172161606) (lf 130857387475110) (lf 130857387475110)) (lf 3424565)) (node (node (lf 125906229469349) (lf 1080989264559079524) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 90169080578056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 70926084186161) (lf 3211631))) (node (node (node (lf 92919001391241) (lf 1144021518205829148) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819243183) (lf 9371846795140289593372) (lf 12819243183) (lf 12819243183)) (node (lf 14430134471) (lf 1212436) (lf 14430134471) (lf 14430134471)) (lf 141304224768221)) (node (node (lf 83418980840616371454885892) (lf 107215269396544) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 104465954029718) (lf 9372026945722454507560) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202699579551) (lf 130855172161606) (lf 140202699579551) (lf 140202699579551)) (lf 1157563659344281792)) (node (node (lf 10537361549) (lf 900805697045331996) (lf 10537361549) (lf 10537361549)) (node (lf 8523341871) (lf 9371846814931498893376) (lf 8523341871) (lf 8523341871)) (lf 2056427) (lf 3522881)) (node (node (lf 11342766215) (lf 6862999526919656341528) (lf 11342766215) (lf 11342766215)) (node (lf 13490495625) (lf 8191237149027105013768) (lf 13490495625) (lf 13490495625)) (lf 1666398940121808978) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p24362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc2383c76905e106ce39f81b2801b1c1c00647038e060032380c7010019366620e80951b313b9602083cc9cab0ed472a43e3876e0f8a229c3b908a535e63108d7887cb0edc1f245238776148a1e4c3b507910f461da83d0879f0ed41e743cd876a0f3274fc42b1d3d36763788d9c9bd7095c6f54dd5876a3752771c45509c93b8603284311b4938ee049817301be38ec0504edf849637a276ec24b03d13b6e21784149d8b12ec7624e6b807e39aa76cc51d00451f8e20584e48f771eec3f14ed78d3a16fa1e5c041076a11a41ff83ca9dab00cc124852d0e093b4602d8ed09da7093c0564ed180ba0bfa767c5650b7d1cf6734807506221cf26f8cdf1042d3b363eb858e8e2b00ec05440918eea1c52047c08f001e0242765c3b508d201341e54ec98af60a0c11c41ef80a639a20f3c1ef0026079a763c449099106660cc82fe9d8b12e4306476d85e21e043b6473990021ce2746c57d1d193b0e17f8063050a032a760c3b5079505a6261819f02d12046388871990021c62407c3b5009a0f323f0c8ff12161b1c48347b58f6a1f843c44511901e20443de851082d305a475fc01701893af633186b49d772c0457786c716093ae6650845b1aa53ade14482fe9d6b0a340f04eb3938626f436389be9d630a342bd82389d5f15fc3064ead836e08f23e7c7f70f9d3aae2bd823a8fd71fac2ff4ea9802e05ba753c01903d13a5e146857b1d2d3a96750860c9d47006c20a47958fee1e523dfc7f50f7d1cde39b87ff0f053a861dd857d08293a762bf8e9c9d3f016406980c49d3b15f43064e9b803208da73dc28d1cf51aae35585069d3315e42bb860c9d2f08fc00c80ca9d2b0cb411f4e93876a01041ff83cc9d23006411f4e8f898215e420a4e8d837e08fa73ec0451cf93a2e1dd860c9d1315ec743c2551bd13a160db82369d0706dc0f244dd8a16137216ec2dd022d3a06008816c9baf09546eb4e75808a06dc73a4e7f819e375a390c7750e4139f612a80ae8f6320043d84e7b8af6174a73cc46d09c939de2bd84149ceb09540f24e73851a15ec6f44de781ce379a738c57b047d39be013809c9cdb068c1c980ca9cd706dc0114e69804e01da733c33702d539960898357022d1cee3f0873a9cc706dc11f46818d021a2c3064e6184a606dc0f44e5f9cba02723dbc5090f6d39766c585909cb71bfc2e586fa9cb30a3406347598f761d6271bc0331c6d1f6e0fa8d748a131eec3ed45058a12102c2824e57881a104c28145c98b92170c20a4e09871e382272ac04107fe0f3a729c327046139462f384428e471c8c3ff870e9c9f30940bb8cde8f431e8420347138fde1c4a711ce23101d1f5640087d49c9b04240c64e4b87121bbc1d64e4982ae0cc2723c2f705e60692722c811101d390e19386489c8312cc0ca81589c7f0bec1d64e3d9c6a02723c2c8010f0938ee0ac8e399b1e1c5a71bc09b078238d639087750f1938ce3c987ef0e4d1dfe3bf8781101938c60a680888ebf1fdc3af4e2f81f60b523b7c8110edd2f6e0bb8bda9c5b08042ae4e2b83560b52714c4630c1938661c383ac9ba70c2470c4d9d864e37fa3b2c3930ba11cf610b82f11b3a1d1a0cbc19705e2374c39e470b8e161d92713c6590d611e9640387a49c4b01c47054e2390221fc23a6c7e70e9938863bd87f58fee1fd270fc7090ff538763a687e70ff1386e1898617038e386632082d303571d743f941a7834e0bec0d54c2182ea308270bc6070d313856385877e8fa31f9c3e84e138c4e383c17a86488fd318ac18e86488e1b1c343f485fe9c231d743984e0f8a321572706c5c50abd382e1eb8c048ebb201c3ae4e098cca1ad23b3c70d0ece0bc2703c77b0e971fdc3a547cb90221f2a702c13f1c070bc46ce872e9c0308242e3855e9bff18943244dfd8cb218326fdc63505cd1cce0bb8c7a8e131c243994df98cca18326f6c5171bd937de0a6808c9beb0ddc6f9c653065d37c63e588110e8d1ea640887a89bdf19643594ded87ae15426f5c5751bd306dc11c472d8fc21cb26f3c4bd02d1379630385428a970814290855a8a8b1514301854a9bc72e1c5da86df1771378607381689bbf18cc2a04ddd864a08c26edc48307c937661358dd7808a02aa3ebc7d70f0f1fbc3c34dd5808e0f326e9c7f70ed10f9e1db83e69ba3011c055426184c202aa3a8c7e70ea108ce100855e845f08bc17a82329b9f14642ad4dcd8062090c04e8dcb854e1c6440087549b930a0c2e84705813a1c6c38287870785371e38e8dc58fc21ed26e1c3b10a5a0f0a6e0c3b10a5a00e41e14dbf8aea10526dec1bf0c1936ee2f784429b731e2c3a2c7bb0e8936de25f860c9b6b17942b785a69b6709dc05b4db18a8617942ad4daf898610526c4c0311b120276049809c9b5b004c6d3c0d91b4d36ae01c821107d6014c03b40b7812a02da6d4c42b1b49369e12780aa9b4b0a040634da386420eb23c7c7ff0f1d36862ed858e9b3f0bc43ad8d9d90221d9a6cdc02100260f326ccc057016d365e2f28d95885211026c9c7171b231ffc3914d8f8ffe1cda6c6c73910021c926c5c7db0f761c7a6c4c1d30e361d0e3f787429b0f10ac0634d85881a10fa6c1c4d10c3619da3e0c7c30f813606223847a83c310dc06541d783ae07840114d7f841215826bec2010ab535ee2448129094d35e61818d77839a0b4a6bac5170a9d) (q (ReplayFast.packedGroup 6 0xcdc0b6501b87f2023424a83e4a0331fa40f250178c2618f280ac5c70e6308242ad45f783fa08b223dc11f060e04fc39787310f521d7423d85f705a9381e011820305fd1976703839e8cb7196c32e8414a02702fc0d6501186fe1a82807c00f003207b2806c57b1dbd402e30b8640a013193435050078c360c34717500599d619c467850039a2a3464800c6711a093ffe37383930b9637ba7fec6c306ea0e6a7fdc5c50d6d3fe61b9839a9fef17243594ff581f604fa7f9c3731fe31b54187863f1c420e6a7f7c56f0b513fb632c86b49f93036405644dd895613726e1c095032a12cc7e480b48ec31c6c38c87871b861d841e14feb896e10cc20a4fe98062092404e4fe788a616b27f2ceef0a9d3f8e2298f569fc3139427484a90cda1cfc3e9859084c301141304df1881a1e4672b8501072a1aca3b0c0530e221e4403a807707ba0c446f8474d8e9a1d827d6cfad1bc11d2610b87490a5d3f7e20985a69fbb12f427247498f361d227edc043030e02ba7eccf0f0e1d101e2038f559b8a13622d6c5ad0b4e196c7aa4fd78d1a138a7eac4350a053f4e6c5809c9fa300bc04e4fcf9eba18323a9cd910ea53f3626181ac9f97119c3064fc98e561e827a5c57b1e953f1e00480769f8b149433685aa8ed309142b287691f3d36e66dc81d29f87024403b4fc1834203127d1c4c11f453efe26084bf1f491da628487689f7b1db43fe4fbb807214b41e34fb980ae107405a4fb7890e0f927c8c70d1f213ed60c38e78817309dc05c4fb380be0edc1fc87809b67108c6d94fb1861218fa7d7c4e709ca18bc32d860c871f19941c786b29f5b0e340b64f27806e3c9a7d5c79d0ce93ea62bf8f169f4f131c2628fa58a6614e43064fa38afe10527d0c5bd0f761ca27cfc52d1b413e762b284a90e7d36862b28da081a301640684f9b82a2052417f4f2d8aea3cb27ccc4b71b7d3e5e20f873e9f2b0efc4804f41836e3d0275bc2851d6d36960d081a305fd03460688da49f271c4438c8ed49f23200c33a4f8f83b2008a16ec14f05b90676030806305fd06660ce81989be307d46f887da9f1b111c23d845f0f4a1eaa7c5c14b1da13e2600c81ea9b5f3a646d74f87829e051c17f4edb876e3b6a6fbc03d1bed3e1603482fe9f0700f4236814d02253e0623e84529eff02d46c9809a9dbb06dc76e4f7d8ade36ba7bdc05100e93de67ad809a9eef15ec6d74f75847208f47b9c1fd1ee30e2c1484f6f8a1613627b6c26b008a02ba7b5c25d01593da671a8ee89ecf1cb438e4f65848602727b1c1bf0a451fae0ca87ea9eb33d646cc4f6184fa08e27afc421032a02e27aec1110c6e044a72cc4371cb13d6e71a83c29eb31c9438c809c9eaf15cc7aac5710c193d4e06f81730f853d460df85469e9f0f74137854d0ba13d362b985711e2d3d2e146823e9e930ed420a4f4784a2169a798c4211e613d1607484529e8700740f44edb8ade3b6a719c53d101d046e1ee8e331b31045608d801102293d0612b81e89e7f14ec29a86829e7b166420a4f3b898a183279cc28d1bd53cde3e6879b0a5d1a0e76284e709ca1a0c7144f0d82e63c3279ac2431b5620447374f3382f2116c3f74f31832a02d2797c25d01553cb61da8f25879a3b0479284149e57364c6cc4f298d1a1692793c45b07813c9626085331e2d3c8e1338dd08bff14bc3dc85fe9e431f441784f1f84de0a9a78ec1bf04793bc62118ef09e371cec2034f198762014c1f5800d0f1a0f0278bc46508de183278ac78d0e42026a6dec3db07821e3c3c1416382c613142638dbd04793c4e06f817502b13c4617f812f825604bc0114f0f9b2202d2786c0df02b13c2e31984749e1319c42ef85929bb7149c6ed4f078c661522782c58309bd3c0e1278ec89e031e0c257873e835f06bc7384daf886636ba238c4711d813bfe7608efd8c66150a77dc6710bbe164277cc48307c53a560d78e949def0fac1e041438e12050a77aced1010d3bce1278dd09de301446d94eef8f3e1f32776c27f05fd0f862ea85050a9a11dc1f04eeb82f200bc050453f8a6e14fc3064ee988b60f1a40ac70710293b9e25780df02b516ee2a6869b0b753b56013809a9d2f12cc3f54e7b80a202d2735c2471cdd394602880b69c83103411c4e3b8efe19da71bc43100ca032a6edc1b305e1374e13b8d98800f06543e18007016936c62b282770b7d0886110822905fd201e02887171b2202da402c05f076e39aa400c32d0fff10dc74b47f7836617fa39ec0270e791fbe0498e368e0b00cc38247ed8a3236c23f5c02f1c751f9e30b8dd28f930ec476a47c7885239423e1c0971c811cce0b987328f0310b46ed43c187620f021e2c3b107890f1e1d883c687870ec41e143e187660f820aec09702b9056e04b815a87bf0ecc1ef43dd87660f720acc09702b102e604a80b88177025405d40b5812a02d21edc3b307b5026e049809a813f024c04f40a1812602823bac4371cf505a621a81688ee71e043b947358f021cd2383c7f70e0d00363ba800c8e571dd4395476b90021daa3a0c8010e811e9e3e187a683671f9c0d947b98fce1f223cfc8070fd51e7640388048f37201c3e34771900e1dc2381c7ef0e051e4e3f787928e7f1ffc39f47018ffe1c023ccc7ff0f7117fe3f685fe880f1e7420347978f36101a3b5c799080d1da63cf84068e7f1e5c20342f18ed6) (ReplayFast.packedGroup 6 0x10d47364f4f8aea3d3a8bac0471d813d8e2be8f62a0cb0c6c832415d9b1a05728b9c9e913861b544f55171824a06b28b7c4271b753e6621683b71f3145b61c28290a2d715d48b4c6970b55459e2ed85bca2cb1a5c8b1c5750b5145861db84251b7d457e261901ea0530cdc814816689ef142c27b502b829e40aa8aec6350a811e061db87808ecb1d942e7515b807a0edc07390e10045456628c8d7c9bef0fe46fb50c9809243227b4c0331ed2409a771d0b51dc640828abc3b10fdd379e02380ae82fb05f46f34f9f848a3e7a8aac4b709c5454e126833304fe08da8a8c575066608ea74fc0d31d3d453e213843ca29b3e6c046514b884a0f928a4c25d21a1451e21684148e2b035c38a51458f061e346c88091205d450e38688030ced3a2e1dc8e8a9df30fec6ea41d38012074a2ddc42d09063be42dd85049f530ed420a8ea11f5136562f48d94a2830ecc25584190e7d44fe29283c89e470364791447186521922025c04b07f611c289ec4ab09bd44ee2ba82389b7336e41e1424f849e3f2281ac3eb2069434e02384691d8140e621080b49f873f0c3c64f9789563e5a74fc0591d3e40e486947c381be1f0a0d5d11d03563ec289cc0e702cd44de2428502a01b0a0c806511f8c9a447c7fe51358ca619da899c6190ca6161433a51318c420b5282cc61920b1426e277909aa25f03f42699082a25b07e42d98d74a0b3162c82c512b88da138a894c11f027d449e3b78df2a24b07cc10b51238c3a0b4a890c61d05a9447e3bf8674a23b185c169511b8d863c3e32686a29dab3c3c76a511986ea1d743bc839aa22f18fc33b91158f3a1fca871c42321c53fc63088ff0a1870e4c7f64e39895e430c71c809ea22711541e351118d22139a887c6570d453e4e01380511f2601da18cc3190c6a077c173465d8616197410b4e41883a39023a3ce450e8d44363898072a2171a5c2d44837906e008a81cc3912071434606b90d0a21311b42504e31807a38c2883c2090521416e3138e428f8706543e18d8d20b50b6601f82d9044e0792882c2a706160aa239dc2590e75440e0c58e7c9ecb00c47b25101897a407287fc6950c1943f625b84270a0d399e25e81831ccd43ee17f8eb7066608da87cc21104860aaa87bc33702cd038e071811d02b1407e0bd901ea1eb3bc413b8752a0e7108483947538ea60a9a056c259015943ce02190f184b202ba877c0cf1bad43b617e822a8bab15ec2ea50eb885a3be2871d0e3016d43a602f808aa1cf104401140cd849e0332821c3b7208543960a6808e9fb33f6403a4ea7801e3a9a871c7290f7616fa870c0190a960f9a86fc41b2155437601f8edca1b710941fb90d980be0f9a86bc23721ab00740b650d380b2361a868c03b0155433e0b7801d046d43366e5809ea197060438a50c985be0792863c2531bd11aae21986aaa18b087c0da81e4a18705dc0ac50c184d215d485750bf8a7614d430650bd83ea154628b8550a17710dc032855307cd42e619b823aa16310748584f4f84ae3ab22b6c5650ada17fa720c0571b221e3c7a780b6819b033414080ab001e004c72080c684c3036413050a3884a428a85bc03b04b202aa85ac033078142ce1f783c89ddf145c2b48eef1ae942c63c78d9100ae40d405a8477208942be0db8337047942b621283f5087d42ae02983dca153091c04e4ee382e23b8a853c6611fed1ed618f823089b30f043da84d88f171e2c284858ca14b367c80350a387ee035c21f50a18bd610f226dc4db0141427e1db83f10f01427626d809e9feb0c1c7fa509b82423602230c4d10c36118284cc64d0d3d3e160338f849fbb06047ee509780fe0c9484ad09305fa08c2849c07f064a054a848c0070e2d423e2128427091142366bd849ea117014c1f58074a11300740098116a10f0fa47bc5085836e07b2841c44708bd42063a682d6a0ff019421883e49aa70efc6a9479b8f361fca7c4c00f1f1141f6213843ea0f706ac16b50798092045c00e81eaa0ef11dc83ac41d206941ce0ca8e7a938b27144e683bf13ad048e09180ee9f1b185431f473b831602ba1e8c53f009a0f420adc0df005e1cec0ad477d89de3e323a8c7510ef941960869064a0e3049c0918022a0df00cc04e506d850e0a2c17f506b8d2213a2003cd8f1b22108400350698bc63fba7bcc0331ef1419e09680228e771cec38e80a0a0cb18dc1735063892e1bfa619cc330a5a313a830c391071a39c2804c64d201219dc82fc79d102541762358ec48f7b39143de505b80ae107405d4fb18c2e3ec282cc6530ce9415e30e82d50cfa1c2c4065055806638f41e04bf780ae01445fb505380a201da828c413015e413e009823ca09b0124088470587621c127afcf5f209736343e15049876e3ecc3c0806501b9411e21485e708793c3e0288f0f0e2d164612385db0b2141160c78502a08701943c0504182f2409c26dcdc709b540fe24683e4a07b015c1ee503b8826059411f50398112022c0fe8f9aa06f10ac21f44f78d3a13da769c18b1da5397672e80a0a06b015c1ed4f13895e3c4a819c7b509bd40c63da84daa05f009c0288e51016a39a403a837d023a0a540f9873ca05b052c815c2db022140a600e823ca04f00bc0bc809aa04b014c1ed502382ee4086019809a9e0b0ec4019845b02f2026c38b871b0e3a1cfc3c38dc51e0a0f1a80fc0e7203b))) (q (ReplayFast.packedGroup 6 0x27438d878721a907de08e837d1c09052e0dd823e80f301d41de81f700f208a4112803d048234542f785751e8e16a48c0862d0a8e3d4474581bf06663b447e3822080f3036c01e8dc9048234542f782cd07460e9c7688079029507de0fb817117d231747c98f79041a14940e4827919a507de7f38c5d20d607dc1068f9317d107de1208be903ee3e4c7bc90e58392334a86ac3c30a4a3d1a835c5ef04820ef42ba8f47232e16a43168d051ea205dc19b8ca89fcf01d468a4cab9a0e05dc6554fcf837e04947e74fdf9fbe3f9a7c5c27f22a13bd62ba91969d932f6c5f34de18aea04541a6823d003a004c089414b807a022c7c5808e824705ec6f0407580ea036c091824d080226920a2c435033e0312043c5f1088901e601e82cb010e052c0a2807905fe06ec13e8ec90472082c2be8558859709fc1d182ca9dc310048724dc987ee43a2170c57b1b91048e12080750b020ef406d8ee1205e089401f90dd036e454c16c81e505c2150430583bb0a363bd47688023215e048a817c24919a53b8603a82491dc14036200907c9dc3334c11291ac9b53060c8804281884a0a0203ac07517d11d8612691ee899f0cdc85c823708264352125c3bb0a3e105203ac4cf01aa47c40198075013a1c6c38987050a4a092c06a804f1b51092e734820d0495133e0198075013a1f24149803318ba133c8ec84251a2e17a414044cf852600cc62e876119f50a061fa843c83ef00cc13c82df2192149400e83c3209a1e3409b80911ef501d612087c90b0247c403a80d5201a0a047708d1723463b7c67d8ca90afa07dc8358c7e80eb47c43e482930066024c1d88c5d201a345c2b2842300ea40bc0b887850ed60f042548455099e1394682506b836e0ef4024908505be46b42928ddf043a088c7bc90fb02e241aa8f8c7c919a547be80f8413217146ee72286a28497092c1408edf1d4e46ea3b0d1d90ec147b635e81aaa3d704940a949d98d363acc36486cf13b119761ba865ca3d3093411c519d8cda4672699c52d1a6538d67758e351dd13f4e7e9859293bf108439f4407883e101a15dc2bb13bd479e3c4872d020146de8db871ea3cb006400980889f2f371426f4f1b812612cc78d8f52880f19c42b280930762142c2558f97080e1f4c1df91dea3c7182434c51e1869a08f286ec22521b93c067808f2680eb01d404d51df8aca17642c64fd980a23f628eec01d00260462817c7110e4a40ba3b0c0330ec1476e25b90b08ec310743b051d980ea39ba13cc25f22f901d621180510e2e1c6c6c88713016a02dc13c80749fa700cc7e9473da31a05ba13cc11d06fa09e439e51d78812110a8eac14f08e6129a8e9c4e31c5311ac714519d8066138c273845502e246728d0c4bd0306139a86fc2df23413abe11f8e8d1d5d41ae07281189d5307f472947f789863aa23f7c18909d112d60c4906a83ef014c01980930762037c0b9809b1ef21fbc38b852b0a4e115c3c7841b0e02437c25a81f70fed47460bc86711cb9473e1f581ee81eb03d403a42dd80920b720ccc1991c6d12c6258873e8f7b1a8c3de850e9b97372c85451cd829a11b425351cb862e0bfa8c9c41f2325472623982e5022d1ede3db8592a38f19b422a84e88adb39b433186b28ad715ac2b651c58dd237ba8e1c36d046a0daa7e3c0e5004537062b28f968837159420d873e9b7300b46e0852d048a08443c68db901223f1a400c18f100147061c486b6a0f304dc1069078a37f138c24686f8839f3f1c0e741b98372148a344c68909c546f67938c0881eb03d43804f378a2e3cdc2a747d18fa21fe28ddc40d018d1f6e3cf87cd0fb5175614685d49d9b15942ed8ecca3730d840f551b78a12164a8dac52d19a546ce70e863e9d9b00e429682451d99089e113821f05fd46c60bd816ca35f049417f51ad836e094c86451ab83121392739c2531ce546a627f86faa34f00740f2508584a6421275fc435033e3afc0b751a5877e137a0d7c32d035d14363e0850c8ed30ec43b451a3836e0cdc12982369d03096419b817f20a23a0405751a181ce05ec8265193812e464a82ec52d048a163a653c5410c6a079234acc6509ca1a547624c6589ce417427447338e6631940bc8ca698cb1ccc6324f8f83c63e3a7a1c0111e853f060308fc09d53067c75481e0a33f104c2d4503188b640c4793519d814238d41e047379e4e1cdc7894f478aea3d1a8cdc06103421214072814702694666682817918fd465e132910aa32b106c812519389661cfa651cccf02ee328a8c8c5750b49463e25e901ea31b131c79d518b869a16aa814c5752051462600e8166a30f15d42d5508580920b7c842518588fe18328c1c015004207928c0c6010c0e151a8bfc13105fd3d462ba823d1e9e3d4276bc41f1dad034621580d0a2fb0b7c0f34db9807236e288fc6c3223d446636091189b8710846e14f19805a3c620b1c41302c544be311912e9c7305dc71c501b80be406a3f5c4b30fd5056e0b9815a9fe718447f94db18bb636c281ac41d206906ae18481aaa2f718646bb51798c261902816c03d205917de19385f6a0270e448094f3387623cca774c0371dd1454612d9150a23b0c2488e50c5807e431288dc375223540f620e903ca21f0dec8875177884e4282857c253215d42de06b90b6a0170c248054f81897e3e02773c1751dcd3b3676683c29cdb) (q (ReplayFast.packedGroup 6 0x186c54e52839c8a443a5d7ce230c792eae1898f8c97531b4c3608a9e93ab13441df8d4a93a7274c26984d51755274e5d484d7175d27360b889cd2505265e57084d715dd26364e989d5132e13b44c649d589de13c44ea529f870e06a294ec385040e472a90cd21923952a863638aa0951b2a2c54686bd151d486613e81bb21ce08fa6abcd572432314a94dc6d315314a563689294a53306d40f44c33986630ea94bd29714ae292c52985851aa54a5e0e48a411472161c6a949d393ba274c27a898ea52b2a7436e8a8ca33f0ed42a04fe38b52467c7f15293870e4a32948c3b5251f16742a051b38712472a10ac31323660852946cfcd03494a2e72a8152a5131af45784fcd9f9a059a943c4d709aa248270ec4d11ad1273626b84d51399085e10b86111c3a18f2942d283130613444c052839312274426989daa503293c52b84d1149549fe24983e7091107ee0ff81faa47707f405f923aa1db0c94849807f21d9137633884dca08b02546c8873f016a12a482242cd896e0b3293ec4bd24e53d6e0168f5b1cdd046e02b841d023536ee06a842b1b7507ee0fd8022a4f719843584fab8bd60a02792c42d213e0fc4792806923be43aa3abc45b20811d0628590408d1b07f414841d58d1a13a20e8c6171f623eac3f941cf80561d543ab87410e26073a002c1d5000a074293cccd31a7a08446044da78a5a352a021c0431b4d37963008de4a4ef182c30384c8a4eb46d468a5273876e109420a52718396334a937c2f905e608aa936c0d720193d262b784331e9149ae1fe8d96a2ff1fa4253432f8ede0cba6c6cf531b1a41ca782c09309561084782405d811e022c02e8f9a83c30a3c0f051338a061414260924a8fcb18cc23a860b1bbd1f3e3e787e48eff1b641cc877f226519e60e59214874307f48bf439d8cf217d433e42e987420ba41ce52698dd6492a58bc6cd17752c4e215843c95570cfc757440d881610343354aa78c2e38ac7d84aa5954a2c4c55384f516412a9658b8aa509da2aaa58bc4ef09e22c5a933c2f505fa012c0a943f380820fcc02f808ca4b3084466952398d9248e290fc429243d0b2e12682caa3ab191c8ea51c980924722814c25b205136c62118db0a42f10a492c50138646485a7d6c0e71f590cbe1bd832e844713141114eef824a404a1f0c43307c114ae2958eee9f5f104c7d752658cc21052765c3fb1d95498e38b9020a4c31c9438c8f649e6f116479b510d81be05d47af40098422009c7b28d890e360024886525f8cd21832355c4c3033e1aaa08dc5d30b9e09bc2a6811aa4bb159420f916688370ecc20d525b87ea410a92cc3b51ced01de015821100ed065e1be831103e604e40cb45438c16150a92bc5cf0eca3af212ac25521a1495620090a08b2315942c84f2b84ee3caa929c3eb1c8149462328ec0a40b09242ec8565240902e621180b8a1a70fec86950cb81ae432a927c4bd08d2138c1fd83c90c5a3b2c21e8f490b3a489a756c2531d5949361ad8345047946e68dc81e8a497172c924c3930d65491e3168e170a91491600880170115490e2b28dc2a4830064009808aa47f090c1238d2ea47b0e2c11e523b87220a428bfc39122fd48e635e86c717093c560198f15078d1d4e3a980b6a46f0fdc718523580ee07dc7bd523380d2477a6f3c2591bcd0cee263833a899f05c42674f1d8afa3c7207ac02901e948c60208ee51d8218cc9134f25876a003c792514789860edc8a3522f808609740c280aea45b00cc1d88093095e1cfc38b9200a457003c0348dcf079948a62ba92278afa150a056c18b015948960cf8506a4470fec83e52218bca10f290fc5e5088548764068674a4370fec21e452182fe39f2102c2050a42157290cc0d100f1485e37b8648a42b1b540d5521385a61d3410c47db8a2e1f6a908c43b0b51483e907921117061b345dc52118d961b8c5c8520f8dbe1b743628b86a41b012416f81ec824f049409380c4a4171af44e0520993b22772903c5710a4540fe24b903ea40b19c472f5203818e0e440625199a33230b2197c657065d48060bb809a825b113c09680eea3ff033c2158442a073014481c51fd80ca10c41f347398e720562751c4371d4607828fdc56f1fd547e63f9863ea3ef364c81051f582f6046275fc4c31d7d47ce30e9134a3e30ba419751b182aa063219dc0e7067646c28efc51f0ab5476e31a860c9a530934694422388fe088a874c1bf21d1088e07682228f23103423e87909fab130c0cf8fd49f0303b47c04e9b9d36032a7efc4771fbd476607391b0a29719c48ef4dc9849a42e2131c26302fe3f2210bc313042d34a625e81831b912a4661d82491a51298e5488a410396298a880c8a9039622d27e0c4351f813e0e0c48f82a1ff37ec1b450d7a1ae16aa874c5470c6a18cc84450d7869a0d4c08850d58d2e4682835c69123411a1e34390fe994b32940b98c789bef017c6fb4fcd9f9a05b27a8c361022d3b8e13f821c859b0b3438b87831dc5088e2318452843b088c10e82fe896b11b425a40799ea201e47e3cc7f1e6634127a8cfe71deb17bc77a4f4780be0fdc8a54e0581b610042224dc9866e435a39ac78501f20f02240c48108a50e9e0bb80068667017c1fc808d1c86129a166c42723b507de18880511ca202d40f981f680f33f9c2f7807884f317bc7a342218e6a04fa03cc03300f2) (ReplayFast.packedGroup 6 0x54c03d9093020214c44c683a31cc2334c12287a3186d263618d815300f64a2c84981011ad626ec1aa83570f46311460e8c3b2332472c22d929918662a023d1c35506ae02ba298c31b02a601ec94581011ad60d541ab80af188a307461d919908b6292a0ded1152269055e1bd8c1e820301f46b5835506ae0c6c0808157251602648cc81bc88c333ac0bc8c76837b29245288a4b077e33ba0abc10102ae01f46b589bb06aa0d5c1a0810b02060b7c19781bd079e11842988caa88c329245288d5314950cbe03f81cf858608ba0dec07d02160f3c16f810102ae02646b589bb06aa0d5c1ac81bd05920ad466991ef136a292494b8a50837b01f408583cf05be04040e78d6b13760d541ab834106b20c6c197846105c60b7c081810b01320d5c1a0831b026e334c69e89b51b4e002489c8f3b18120e1c0de446199de00cc04e871b0f0e334c93a8fbb09ae2c92197ca5514a2295c5238a2f0c2616141898a530c82392c3f8832f14b104064dd81010216040c16f902f13a6350c11bc24319a5040611b815713760c6c09b82cf25161184650802f1d720402230c31b02a601ec84984608bfb00bc080423782ae35ac4dd831b046e424c0a9807b1ace11861248e6119a508de04c8d6b13760d04085810305be48fc2308d2f1a7e08dc1d180192431118604c8355068209240ff84608a6344e48ec9293082602fc11d40c3870e0e140614157839e0d541ab834106b2055c51c89af135a26c44d586d30a6249ba0abc35706b226540ab4531a22a405a13ecead1d0a14c4730423786aa0d0412182491a7e08dc1d1827d239514c62bd838503fa3adc1484461a47e34820abc07d1ad626ec23085fd0492055c1e787a31a4a43744c74157868226ec6b584610a62073c1ab835906360044085816725161e8c65983ab1326055c6a745fd87923532298c461039e01f46b589bb06820d6418d83870a6235341e7810b251514c6124898d0b16161c4f389d113ca184c298863d22f21aec18983ad058a2672298c7f90fe61ee43d285310bfa11724c6c9d713c2273c4db898d13c511860e7807d06820d644e28f6708c2162c4f089cf136e263636986110ca644d440488030fea1dbc8f88f8c88c335ac4dd8d06839f0c6c0e7846102a51e8e6a682471a6911861ac835700fa27344ca84951ad626ec1aa834101e2042c16f83cf131a26944d489ad136226844d389ab088e186432983bf08c234946a687a30a521c324c6c2df0206042c04c8d6b13760d541a0923f161a46cc8e58387074614144c68d3a939b073c1aa83410636054c085810303fe073c03e809906aa0d0406e842b139a0e1c1c28e9a939b0c6c1d686f71625073e315807d06360534173803f039e01fc73041cf863618ac0a682e706aa27343f483a5044d01f624e81cf00fa10044c749d386aa0d040ffc3a303fd263e1d183550636054c081834103ff2c348e541cf86aa0d5c1a08359063607fc4c7808100fa054c16f81cf1472274c1158997052a0a8c55283ad070a10ec59e8a5f09aa2d12552d1b306b22a924e9c1031619073e4c7831b0102054c16f80f100fa07fc24983e91ad626ec1aa835706820d640e782f9075a2c1c37780af247e274c1179279158a2b1c2c28d66960f0c6c17c83ad154b10ec37c41cf86aa0d5c1cb82cf2366472c1c383a5039e02bc91f41cf8a0a2a946b18d65180e34b42ef8211039e0aaa4c7c35906820d542498357132a2c1c8d98b1503fe35ac4dd831b00fa029c91f82df02a602147a191cb070e0e94282898d02ce263c65e4b15935226c44d089ab255649bc4d9880309da4a0a583c35906ae26540ff8d6b13760d541a0831b05f201f41d680a70d762c1c91f89ad136226bc937861910121fd431e4b0780fa0d5418d82df253202140a949d3964a2c3c5838b2316322c54329861521061b4c33b87a7101507fe03e83591ad626ec1aa835706820c6c8738cd31caa01b40a981031a7a28e44e981c903fe265a873c07d06360b7c0a980851cc139568738e5480fb0c6c085807d02a5395672a8bf51a6a02044ca4e559caa2fea873c3e921ce274c69f87c9015e30d2873c52d1a852c7e1ab8a8786b226524e9c9d3150d2c3687381bb040e08da0ffc22b03fe439a51cd28114724a1458f4a3989ae13545864997a55a265c26a84d114714ab65718aef09a6290a955c6d30d822cba91fd23f188e09146184f3ba3b20cec79d50e78376439c11e4997932e28f2942c4d3162149be4d889a1135e184489a505f881e008a7b3c9d113c60efc4e440ef897a12e407741bd8776472c76881bd00453c6e93783ac9ad70d5c1ac84e920ca0d5c1ac834109ce104c7564c9b843e4a62625c03b015d307e82f86a2936b26d46544a2988423c6a4dac9b51a09112e09680ef0896127a4e6c03f1d4e022a4ddc35906aa461a4dcca29147926d60bb8c2c932b2734942498f9326055c4c78981130626242688d6a931f263c0bb8175183d263e62581731935055e4c7899502ae260c3698988932b26ec36989b4931f263c36989949327261c4dc8157132539263698986820305e48138f6702012a1e5498a8109a22a1a3dec64d09e20e043de437986f23922954c4f107023c3a3dfc7bf0a1d4a9e43a802290db21b401152a5930218544c340c380b2030a514ca4509e228a2951c98913161af44c352a18c2a)))) (q (q (ReplayFast.packedGroup 6 0x87c8628451248a0d3420a84390b5127961fd8e328f6b090c3da8cd293c70cdc11e81bf1e751ed6120916b0aea02641498de9036e42147a790c10e6606344f181e703da00fc3da868f068e27947ff8d9d1a32291e51c8a7b14fa1b1c53a4a3994722a7c3678a8a94731b243708a8e93cb09042d347b583fa1ed41b649e384823d3c2ba918a8407080c14849e19e9e0ce40db8deb210a432416f8525217e07f47bc80e91bba05c482649dfa40606a22abc2f305210f9e034855707cd275e2f285d293a7097489d49d180a2414c3918db28fb312ac78486710a163d543ec49cf8bb643d24e6c2491cdd27166d68f02937702544ef47bd89a21b043de49b781ee04fc70f8fb0935313544d3c0fd100d269618a89a18c22445a4cbc3230c9126561c48ebc931f135471d8ffc931b0e447884981872246ba175c2eb05da1b6c1cd45fb86ea1b3c09f86a31c8a1cba2fac5f50bf6117a09ec0710279057e0af80bf034d25ee315831d05cd04ce099906692f304747fa49778c42072c8408218900f186c16a87630e161e9c406845f0bf619da31ac18b1ed516ee1f580788a630fac855444181b2110228dc3f507cd112e2b284230f41103606d8d94874b063c2dd43a3900e39ba0ffc4cd0835078e1fa91fc8217009c085809c83b339bc6c58da0837b09dc211875282d71af43608b3e821720448e7410389aa19da068c4ff072a04c435a8609091101ee1be811d0ecd00ee03d831b02a6042c16f8103007618d41aa8341161a472c1c28996814f1b4c3214081881610fa03dc0a700760d5c1a0835900f603444c781ff0102077c16f86bb0c6a007c2079111130a05b4080897910de21ec43e886910c24a845d584d1037902061ab8359131e0b7c01d81d903c607fc011816b00f60d0405380d103be126427480810d7626548cc898112ea2624952898712f644d488a8baa82d701ec1ac834106ae0d5401d80a7131e0b7c0ff81e303b2077c31a816b0a3608f20b5c44b01da022c1d2860d098e05ac29883a3035a10348bb85010a82123c76045318c1a131c0b580bf1d090e8e076860d098e1aa40d6816a83ff0c6c03d83a51da103461aa8357189501ee4bb807a818700cc71e83c680f7263c1aa8341131a0c6c061835706aa263c03d80d105be00ec0f181ff06820d641d18fcd248a126429843a3820213a424c805c81a30c6c4c7803b03c607fc1aa834101a212644bb89a1074601724d0c3ad131b0e147424977863625dc4c7498587720ed4273847492f321cc7c7497786820d544c64215842a2a2c94a8a88842b085454e86d7152d03464c7803b03c60d541ab80af0636263c1aa8341131a034210ac6dd2535034618d898f0076078c0ff80a706ae03441c282b7075a01741f483ff1aae261c4c186dd130903464c781c103fe01b4053835506ae0d6410a40c381a2030c1d6421592f225d44c492a5130e260c4bb829503e61b4c10a499f8b2a489a4cbd2290475264e3358e8a931f0c6c01d814d1bf526361978e848f471af44cf4461876a16a42a4432f870a0ad41d642b7870a0adc1d641ff8076053418c40a783fe00ec053810d02060b7c24a810b093a0d6431a901306aa0d047f18ec11d1a152213ec3890d6907fe1ac8355007618d480980a7021a040c16f849503fe042c18d8385253a381a0ffc3b507763f8c2a44157815e0372053c03b06aa0d5c18d8dfb03c602bc18d803b1bf60c6424e849b092a0cbc1e7863520260d5c1ac84e906aa0d0405387e90d7607fc3d1815704fa11820abca8315122a6c54c8a6d02ae2a123d1ca4b149e295c5268a4714b2055e3268d8309da055a230c461147a291451a8a4314760dec3298589073a13b460f4461854634f213ec3190c6a404c51c899708c21e8a0ffc1ff04f911860f182a31d8234da1e7c3890dda0eb2053c03b06320c6c6fd81e302a6118424e849b014e034c197863520260d541ab8359026e0b3c1e784d7885210f2230c42520350f3e2748525079e14c44c6898f186a118426b498f806e3ba422d91e6931b13a460c8c1b1472265c15187a395062a242688a988a6313a48cc44d7987e30546e98c4888c3149439287851dd231121e7c5252332408438b871b1b221e1c1e78ee918ea315463c8dd319050f3e62d8cdf1a12374c67b432f87561fa213ec461184d07fe0f18ec082031ccc2988c2a814f078c18c83550682022c94e8e8480fb198c6db403b807604348328355063601f41d18153239600fc64d407d86aa00ec8328341063609f401d9065021a0c6c01f815280f70114053403b8f4607fc03d807d0076042c1e782df020235ac4dd835506ae0d6419784d7189e263415a91ef18a626d43388a92931b314c61b8cd30ce2091459244d7875630dc6278cd3187609144c78b0f09ae2942197c03b02160b7c03e83cf020226ec61941ff86ae2a1c03dc03b021604046b5835506ae01ec0538c2a80f700ec0a6807b00760b7c0808d6b13760d540ff80cf065e30c45e580d5186a48fc1088ac283ff00ec081810b06aa0d043d181ff01b91e8e01d810b0f4501ee03e803b02160f3c16f81011ad626ec1aa8357015e311c61c852d186100ee0808d6b06aa0d5c18d807b02a600ec4c68c44931f2c2458883bf1649263603d8b1e8a63308460b403b8076029a03dc5310636054c03d810113761e8c61745318636) (q (ReplayFast.packedGroup 6 0x20243af9121151203dc4d247738c3a16244f78a7f068a2da46fa86530ee648724f7c4d520ae03dc07e89a5942a126c5ca47cf86e20e622f0c5b3225a1f3c2f0421b83ea086a43bcadf0586272a430c29522491fde08f87668fa318a44cb46ada4ca3fda2e1c31522f106760ce80ca88f701c41be427d860e44820a1c0fd01f2211a03dc25900f504fe4308867039621d203dc38905921bbc1d6831f00f6368c21d813f132a09f48e086610b961724751801b002a023406e413f85920e24377835506b60d746d1807b075a0c7c191843b027e13e4252413f827e1044853413f88761ce400d8015027e023430080dd24963a8c359413f88761ce400f8015094e04444c2407b86b60d0c377838905920eb417b813f0b8601ec9468a49003e13f439c407b827e172c1c482c90dde0eb418f830105ee01ec6d1835d06b60d0c1aa81430d6a13f427f87f70d5a11ea3dfcc7702e6309a356c5cb0b8a1724273801f002a04442a7887710e2210c4328bab10ce047c1bb8a4c8a9f033c080447b87121bbc164835506860d6c6d183ad05ee04fc0a186b509fe13f427583230b92237c42d887b126e03dc23d437d8c42072c90941438b96198c35687be827f0e2416486ef075a0c8c6d1835d06b60d548e086b3028613f427f8601003e00540888985094501ee3778389059201ec1d682f5027e172c05f8290827f0df403d838905921bbc1d6830105ee368c1ae835b06860d5409f86630a9e47043dfc1a902da0074738454f85920e2437783ad06fa0c046d1835b06860d543568143109223445928868827f1ad435984fd09fe04fc42485c8827f13ac2a78a61169a047c09f454f8c2e2c8c2e188690e710df61c482c90dde01ec1d683231b460d6c1a1835516a6282c53780f706fa1ad427584ff08f62dba1bec38905921bbc1d68323068623d433185c90287198433186ef0fa101ee1ae835b06860e24377835500f6050c1be8b5311ea2acc5378b77060e03dc890875b0f7e198c33089a51672153c5ba87391ff5269637785cb0fa31ce48e047bfa4961acc59c85c50a9e2dd21bec14305920e243778da306ba0d6c1a1835506fa1efc30786010c52189c92586b309d204542d787d1134a29845aa8b4f1696135407c8c98934b0d6c1a189a513de1d6c3b187cb0e1235d40fc8979166927be18382d51c5e03dc53349a5860e2dac59b8e2f03f226923e8c62909d22ab45578a2b156a135407b8c988f7f1bbc4cb437d8dde0e244cb860f0c0218a435985c516a22ac45b683071c5e38444bc414386860b241c486ef1b460d5403d8a0b06b60d740a18a0d13de281c4ff84e9022a281407e84d51931050e3149012827f0c545dd8b55169e184436984d50f7e18fa03dc3890dde0b246d181430d661714925835d06b60d0c1aa83ad06020c7c09f807b159e2ab45aa8b33169e047430881f306fa1b4c7de863e80f72c945388a6b145629a452d8bab0da601ec3f88fb08a9f07e403d413f8b8a16bc4ff89ef141a27e450489f303e6281c09f86d30bf23ec43e8854e82870d0c1aa814306120c544ff414385920e2437783ad063e050a09fc13f180e27c24d2c07b0eb504fe4d28ab5027e2d520a1c64b0c760d741ad834305921bbc1aa8b451796301c5308a7113de28d430b86d3023a351c31f81ab0ff608440a14c07980e27fc50686170da6135488b4c07823a2eec5aa89a58da613544d24bcb86b60d0c1aa8b4f14d2281c09fc0f7023a04fa5ddc0f7027d2eae0fa81f9146104fe8058e1f027d2d165568ab3145627c4592c617164703dc715900a963f173c10485d296333e8c7524b15840a15741dd802296230fec81b4b0f9de209dc2118fa08e471c8c8294b0d80823b02584c489211e141a4c0c1fd13012c1e12d85a8958f00cc8544ac597622ecc36a8b8095870fe42a990d8954f096c89d400b9b22159439f800b1b6505ce0b98ca88d2b319434a84630d0d2a962ba825b22152a7e750868695371a5c34885f2952f42a46c98db2952705e40b98cbe8013090c0044a8f97722eec36a8b86951303f416a4a878da613448f941139ea2044a542c68f04b641a2541cfbf1e912a060c28e7c94fb03a43824a7b94b216a253ac269241929b61848aa694b31a143498e8a94af12ac3388f6e94ab06ec142913a94a7084401589d094a30be41798230949f07e42db8d74949b1db43fe900a949704a493f4a49870e06b24f0c3711fe1273e1a79186849f12ac4dd41818302093a3dbc6710f6e13724c6c455227d1f761238da10fa61f746c887211b66000485447b5848a08444e74739884e10520aec19520e612cc0ae4733a09641ca341d073032a12cc06f87390e490b6611c823b037e0ce478b40e9848e03a468a421f8afe0ce475640e98f6a090c0748cd30a7a33ba09ac427097e1052074c2410aea1ed41218293043e08dc85785251ef23d3c2ba8de9071614d429d81b706721a0c02491ad03fa278485f8e8b044e0b64074898d20e204cc02d81348d0705c43418732843f334c1f48575013237a47a7853514961cc410f8a4d149233ea526c3eb17d1087e04c83e9043e292e2ba8de91e9e0e2c29d81b71e7217946cb8fef01ba1a1416c803f217e3a2c768906d01d6008a524c339084a49cc1f1844d217d087e2ba8de91e9e0e2c29d81b7007e0ce416c8e9f217e3a2c76882910046) (ReplayFast.packedGroup 6 0x213a524ca6114912d4e502890b0d96241259dcb3b12ba1b8c4a24b519cfa25ea5a5cd190fc32d2c3f04b4f881e007c80e4b4d86c608f25a2c3bb076a4572177c3bb076a0bba502cb450dc61b344a349798042005450281ec92b7256c4bc894092b71b8c370895a96972d2c4a386c912852d2e37086cf12c52d164af86cf12812cee36d86d912812ce649e86e112992cde1c985cb0d192cd665381e88a930eec1da86270a912cce1b3823c96570eec8cf4b278c4a196434c4b2387760ee43434b0b8d8e256a56fc40f0c522612567c6d710e52ade208802114d502be2c288b48153005405482bd015d2ad643e887b0da621ca50ac3bb076e2852559c8a5129e49c44704ab19296162c4ae4aaf87760ed40108015194e1512556cd190822008411c823d065e172c1a3832314fd2a4e1a3823c95071044010924c94ff29fc54189470d7a2512541c6c70da6259a53fc96112c61b044a14a7b868208f2538c62f08e9171e1dd83b70b8e35fa0e3d101038e072446d49819302246a530ca7112ce1b3c4a24a4d949a29822a3c41107760ed42d485a504d2151a538c6db0d86251a537c36323c129ae1a38a6986ba08f2503d05b140d299e52d890694c32584370894494b71b4c47f4a4d8daa1b6c4a14a499216242436088fe946b0ed46774a2b922a38b444c4a158b8a1562506c6591d15282e1819122941313444394a0787760ed401080152032151e3138546940b416c0f249ff93f2250c4a286d1128127e64fc895d0dba25824fcc6d70da6256a4f9c91112361b5c48b49d791b21b3c471498180e221724bcc6df12850abe18f82ae92ef103c204850690ef20c421d88f890c30c7c78d480b9f2a23ea055c01501560d6c0544807802a43c23e7c41104ca29ea3d5c2410a4a36d23becdc709bd1dce31685408e9b10d474746f385ee38fa2ccc56f0852275a26cc2690b51105e347841707d21a5c0248045004a14f43368599188a307461d8c5308b613643a68c4c8b33105c29e85250b32421c67745998d2e01242cc86f3193242bc54946f382f21bca26cc4ab0a1613623a6c0150b321d323b8cb1f1c1e173a3a6c135084e196c85f46f382ee42bc63744178d2e012401f8045004a14f40e0859d0cda14948a78771082e311460e8c3b189a116c25591990e99105e589843d082e10943798d4b18c235641f587728de733bc7b486f318ae1dce1e191451eb51dc66048bcd18023da45ec474da0663ba233ec4c1217d19ee33d867d16421b1458e46f397b20fac64b467d8d961b74597467b964e2cac3638b1a8bef2a0c1e645f587763b6222fc437051a06720dec5db048e06f413b80011b950e16192898082071844326810284fb03ec13e42c5863e0b1472542ef8c4e150216bc4c3086a489209ec3070c42072c16b89770ec60bbc384813c86fb0e1c1c280c8855b0ab41be8996855f0e14157445d8c3a071c169874d10c10df65ce86f717421bcc5d386bb06fa2d5c1ab835514fe2c2c26a8589073a202c3e0851286fb0df450a83070bed0df65ce837d16ae0d5c01d8a7f024a04a455b8505172e13bc24d8b9506b2134c2748d0286fb0df456f830508ba2e7424d8495172a2e5c31182d50ec61e9c897908314fe13441af8ba686fb0df4156899686fb11743798ba70c3a1aec15685f517422e7424a849b172e2e5422384d108be1e9c405867d23e616241be8b6888bb126c156845d0c371bcc4cb445d81e20c8c5d3845d060a2b7c4e5807f058642522fac6f71c8511765ca80fd14fe03c42fa89cb0382186c8768adf038e117230dc2c3057a2b7c0e38b0a8beb0ab48098ba1173a1b5c5ca84d10c460b4c385880d23e60d145b4437d86862c2a156c629172a189432282ad06fa17d45bf437d8c562d5c1568a15060e18a45ca80fb0c4a2e9c5ce84d10db6201a156c6450c562d5c3148b95092a2e745cb837d156e426c3d68e15055a2dfc181837313e60e6a156c629172a18ac5ab837d156e18945d38645173a134424a8b970c1e27e43be80fd14fe426c3d58771055a186c59d445d86b62c2a1bec6450c8e189c5cf862b16ae18a45ca8625174e183c1be845d16fe0e1c1d6867b060a21da33dd17b15122c2c1ad8a7e88bb18a45ca837d024a18945d3862b16ae189c5cf8303224644c40e580f115be424c4e5437d824a12545cb84470c4a2e9c3228b9d09a2191c3138b9f0c562d5c307875b0ec61d74385876f0f4e1de4406912f2106117453f80f102a601b43b98f9b03e219ec59d82ad13022dfc56f830306f919ee3b9862b16ae18945d3861b0cf60c0c5bf47738c8a18ac5ab8625174e0e1c1c68b7f16d227cc8f9467b824a19143138b9f0c4a2e9c30d8b7f13e61f3c1ce8d330536089c56f461b868a1dca2fac62b16ae189c5cf8ba70c360c8c50a80fb060e0b543b1870b0e121e9c4068979156e0e1c5ce84d10bea201c33d86d70b162e8458582bf075925e6315897916ad27e608e8121142a12545cb42ad8fd20e1419189970c4e0ab456f82af855e0eb2156cb9f070a2d5c10681cb19a6079c15683ac93e70ca46ff8b9d0db62e9a4f8d1270fe127be1b78df2934b18dc25347739bea2da22fbc3ab0d761bdc3798b9d17422e9c30e89a5161616243b989ef167629fc1a28b690ca619d4404875f05a607040e385f715bd269630e835b068629fc5b484d5226a))) (q (ReplayFast.packedGroup 6 0x151441c483589d613b45678834955f24ac2c28926955b1ea443e4a518b02074230bc617161929261a788ee92cf0464080487986b610442d48aae9043104400a801b0812007c1db8b1f162a173a3dec8a9035622ea3d4c021002a006c00f92a70b0a21e23d2c3bb0772476a2c4c0a90d76259c4184085a3ae20fc204843f0802162404280a90bd6296c05486bb07760edc716883b1062208418f86f70dde08c455a883d108207f418a863f0c9a2b0c4154589881210fc0548a5b081e008400a801b003e10045288589092e1bac2488e530a020bf40fe80c7035a210441b88330f7a20922c4c0a9072e17ac55a83bb076e38b452d822f03821e9441681df03b616223d2c0a90d760c0c505875d0fe62ab2042c409087e02a42f58a5b064a12740428ab5045e37740e082fd02a603c459b849901521aec01080150036007c41b88330f4a20f41878f8c8f4b1fc43f987a90f4a292259bc0a90d7620f4586882d007620c2586c30920f63ec2567c3b9076e04c42444ac39c4629fa55ac3bb076a183c30886190a822532559c3150c7d2ac618a830d120d2ab631f883c9513187430888de87170e2c7a74a7f8b6e40424f8c90713de23d24b3c83d105e0c3c31f836f13e10e7e187839f0ef61fd431f86110c26253a45cc0d107720edc09891a909111e6e4a78901129a485446d458981a21aec41f883b107a20e441888290c220c3c2c585170c7e1e6c29740d181a202a4484411d815204744b340af8b0e22f405788b88b0f2ac42c48587129d299e30086b28eff0dbc3bf4a5b907e02a42f891d6949312642498833106a134484d9083104a03c48f549f989de24ea1ccc36f0731152625c854893e7104c6f847ad87121eb24bcc02d2115188e3118a88826b0ee409a494b860e38ba496c3152251238e25b91aa91bb00cc1e148938d824aa2448c42f1585146e212851a879f0c8c1e74877885248823e7c2b12475186e312861a8f4f0ff458643e7885e0f9a3c8c389238902a633680a885670acc59b452b8aca14aa2a4c6090f2111ee01791d088bb02a4068890908ba0ad441f445d9a3202a44a280d1121217a44fc84110042005420483b70ba2384c4a782bf114a02ac15e88bd03d2439215fc3bb076e38b2055c83f015302ac68c80a913fe29fc23d841100420afc556838f04790afe68c80a90042005400d801f107a1b4c41b40ab88f634640548a7f13fe103c00a801f057e0d6c03d83551c962ad427380ab06420d0c088827d82da040212fc41100420af411c41c7838e227c44981cd112102a623d87d11a32117413e89f308f60c8c08e8a49079e1f3c207802109c61e9c2a4825f20b643244bc8627081e0eec1dc801f1bf20d5c0b680a902022b3c43c47a7946a34644a586d70ec72d5c490427d893a125c68c845d04fa1fa446c86d711b909f6167847b0646346408e845d14920f3c3e7840f002a007c271811704fa248442980fb19324a1c338887306b62acc4bc85491916073449e427d8c3a1b5c493885909a209f407d87630f4e1244841893488bb11ec08e840f002a007c52d845d059e21dc4a382ad093a125c42f84e3125a045c07d84d118f521de1918e4b0712265c300887688bb11ec191845d023a1fa4471445d88f60adc208802123d2392a182c30508b9296e23d811d132e0fa45038323146a18043148b6d0712392c43bc5e90d6511ee08e80d1146a34644858a5b11a6299c47f86d7120a281c50a8b691202240c425830710ee0efc47d86291c86225c0fa847a90ef034468c88ff0dae21dc4824a679a3203445334b6f832a32a252dc0d10fd2241c52d8d1896d70edc67b4b69940e240451a849b11f60efc24e88f8827b01c409e4b3b876a0ee43148474956722cc36b88b89493257c36b894683bb167c0ee8544823b346434d811d14fd1eb6208840f0706264a08ecd19023a1eb435f86c112811eb64ae86cb12890476524811d093a125c42e8491128a1fa4495893911c213b408f80fb060e08866c082210f5904765038a49023a246a524ca071a321b0449e8d190d82281c5248411081e0ed400a801f1566127424b88530fd2248427188d9022e03ec64c92870ce23ae4439835b0b552ace68c86c114922acc3e88920956734643608a35077e24421a0ce8b068219aa524c69b14923462068cd19072e034434d8a4894c324ac1df894e81a32da468c80d1140e2cea068cd19167603444b38a1512ae1fa44708303023a246c24b892b14c2390c248849d0c0224e442e9269023e233c7fa837103f2380a530c8e1129e008400a88a503d649c208ec7e9129e28d40108015077e24ac3148e4303d62aca068cd190db62da40688a611676492c3008e4316d503465b480d102392db648e8951077e24b2068cd190db628d41dd83b714c223240688371125e2db482d87e91c8638b449e88d90c5224fc181892103f20efc488849d10a6047c8524b6d9a322dac59d411d96d2346436d8b3b1192222408e8b6b96da24f4503cb6b140d2db6292889d004200543f481eb24e2236208ec3711a321b6c51a83bb076e416c3f48e431c5a24f446c8629127e0c0c49081f9077e244424e8853200e04746cf4b6b8b3e0bba445c8cb077e2312442c88b077e2212515c3bb076e28aa5b4ca4d1a312d5e1df893c9297252c1df892696ab0ed41dc863708e9050e0a188d701ee) (q (ReplayFast.packedGroup 6 0x7e63e58901077e23ec3698611103a175c1dd83af07720edc6fc863711a60c248bd88ab046a230488e81cb0a5a225c1558675073a38b43aa864f120620ec0fc85b91ae90c2e47f86d30c2219b41dd83b90c7a1fcc3ae879d06e619946fc87a50c66234c47d830909a226a4435911d073a09141a788aa82070eec1da83b9020623fc483830b0436034448486bb0c2218f43f9875d0f3a0dcc3328df90f4a18cc46988fb09a244741ce81c10b0215121b9c9090c22034435d88e506e60e663298d83226a23ec26584d516aa043c435437391ca194c4698a5111a623941dd83b5150e447447d81c11e0d0c2e08180a7120e24041df88fb1042034435d90170fe61e741b983bf11f6208406886bb202e1fcc3ce875d06150dce41080d10d762424483861311fe0eec1dc86371bf2239482c88ab226a13541b0886a8617208406886bb121223fc46982e9061245ec455911d0a5a0d3c1ce84d510d50ba646988e50ca6447429681d0856b049425241e98a1e22120efca4d141a20843168b39077e248437089288207029c0818943061e077c0f489210c2a19043fe8e1505d2293410dc62d141907a64a1830f07760ee44108633149a25146fc861111da18fc710839883bf250c187893d077e184c4908821149a0e7c31f82ed06e60dc43f8888911921f2c45c85c7125e37b449f4103820629343708a0d0c5e18b441841039a321b9c081830b061e2ac418188a312c2216c46f815f11ea194c17487790f3a360c494906503b6077c45d90591299057e1dd83b90cca37e43d286371061040e17480a70ef61fd4321874b010a0edc50a89550206086c45182c719c5040e1f58cfa814f244408188f902ae07a40af89190dc20c3c68c82b50dce246c174877b0fea029a0afc8f90742057c48e41e982ae040c15a81e907431bac41180d083d3040c0ab82b511f2244448c86e1061e3464373891b014e1ff470a81e91ff2220a0f4c911020623e40ab82b512321b8468c86e7123607a41d0830f014e1fc43b787fb0f82008400a801b003e162443685b189aa144a2c4c125010a0424849889905420a6c45688c3046a27bc47343a19232246c47c830f12221b8448684d11f1a1fec3e083a08a1f22e424f43a192220ee41db850f062713ac84641e9894e244448c88f90dc23464373891b0c22213455987fd1c2a0c3c04283bb07723fcc4f0839b1106230c1b78e5b11ce1f3c6fc82350c6607a215ac8f9122224743678d1902be1bec488891d0d9e097e4138d1882bf1b3c68c86f11236057c40b8e1510261e743268d83121a3ff4186849b1099057e88d889309d613b44418acf121d040e081815f04be0e243748da3141a18bc31284a684bf040c488891d02ae1bd468c86c70c3624620afc085056a097c0424103923602a408186ef02af102421e4103923602a435d8911010a103c00a801b0812247432683a11132040c280890f09da0c4c48a858912321be430882c90c7a1fc47228a7f1066443c461888311ce3bbc0af80bf011a0d0c0ab4589922a247448884ed0822102437b89170b9e16c46b743138206246c0548589123a244448784ed1236193405486bb12321be418985c7014e230c3f8837f2375040e48d891d0c9a02a435d8911020624542c489190df20c4c2e380a711861fc41bf8e450d46224c2758acf1105162637b85888207247448d80a91222104420784090a9a040c37b848d122e46fc2e7890d0b623872081c91b123a02a435d89110042005400d801f1232184431e87f10fe639143ce889311062b3c275910f0206239c1a2886c8743246c48e864d01521aec488820d063e20dc48b86f7145624643088839107a1fc47228a7f1126230c1d08882907b3ec455988d5109a04a401d48399232184405486bb121e13b45d7864d01521aec0428a7f1066426446188830b5e1f3a41bc409106b175c21e4833870213d478741e99132244c010801503d243944564831925220be48c83bf129920b642683bf10a920ae1dd92909053256c47f89070dba2412345cb53140a23fa10bc35316650216010801f002a006c41b868b042e3464042882787760ee43404217842e20c404286cf141a2102345c2171062021434586251a321b8441e482591fa13b448546c5904a1b2c3628942904b2c2c4a048238c4a2832410c62f1419197636286dd128d16261dd83b710421562177c62d251d085e55b808481570e1c092928c810b02ac32e91d7010a008400a801b003e1aec413883f042e1bac37b82ef106e210441888390616186441288130f3a1d74326898f0b12208a412c89314b6446a2c4c6771b06132c4198b3b01e2043c890882c842f0214413821723ae20fc55a882b104a20c41508829046a20f43088588904b1aec41e883f0c22021441383130c7e1fc472291d70042005400d801f0dde210441b8893104a20d4887882f046a20a430883130c7e1fcc3ce8e1b020620b41ab8822956b1aec01080150036007c14d88310dde1bdc4208837107a0dfc18986110c7e1fc472288931e1e296e41a8824907713343b5465da3ae17ac0554217a3ae021452d83bb076e209c41f80a90bd6179c2ac883b03ea2ad456181c1106202a435d8217107a1bac32e884095870ed42a288391a8646d469b4ab5810a209c41d81f5107e02a435d91d714b60ed437b883d042e350c69b81c10a5a) (ReplayFast.packedGroup 6 0x185401c811d0d762ebc01c811d014e2db4530864d0d7607142d780850d42404434f8381119613ac4428eef094d07162d7815700722db441880a7077e071408e8a610d76193480b87f10f963914350901105da23146ba85c712490716053803916da20c42088021038a29ac40541c58c2616bc1dc83b7061e1b2409fc3750c7e1fc472283130d49043e416884e820f0d6c11e40f3881e073201cc157010a00e437782c9015203cc10d89610206238418b8e4a8207086c042807b0dde02a445e82c51c362292079c0390dde02a404282c90712368c03d80f3117a21744b0894f062a170c30987f30eba040c6bb88e08207021403d8411004229ea079c085007201ec20880211ffe08e201cc2e9014e07e40ef8d190dce040c2eb8107151200e4087830f027e21cc46c80f3250e07148fc840f0eba1e7450582d50cea14b4078893d039b18cc4c241c5a50e0c3c1dd83b90c96194c30688ed0c6624f431f9215039a1ff44598e15073608d41b888c881e70c3c7d889a70fe61d743ce80f2827f07e4053810305d2041c01c810f061e077c32187fb0f8204fc2d88866827f029c0fc81df02060ba40838039021e0c3c32187fd1c2a1fcc3ae840f1a321b9c5448293010a282c16a81c101e2071426a84d110de26143198875027e35e4296886303a2194c434823510ca0dc418490ed108507160e086430fe61e745448d190dce175c1dd83b5077219dc1ce864b0c9e1604306815f08aa151431c410f83be34643738a890bae250c43d88df09aa0c0c087839b06e2470c466410f86061dec3bc875f0f3a188c079ca0b0cee0e74327815e80730ba40838a89014e07e40ef810305260eec1dc810f0072237c18180f311ea37e4319894d038a0e6c3bd875f1af20d3c45d41c5929a029c0fc81df1a321b9c010801506e2233411a89cf03da49d2079c08506de194c079894d038a07a433a913520b214b426588bb141602943ad876f23620cc20f4c085101220343af8e1514160c240e081cb10b643b445141c5860603c4084913110b61d743bc830881e70dbc1dd83b5077218cc30691810382282c3ae870b0ef22034184913510b6132c084847480730ba40838a89014e07e40ef830f0c7e043c17481071512029c0fc81df07760ed41dc87f30ffa1d743ce8e15007218cc6fc860d0c96460433b81c10996282c23a88d102120dbc184884680731ff470a87f30f3a1fe43dc81f9061e043c22a82e9020e2a2405381df1a321b9c081808503d20c2c01c88db01e619d42fc86530a5e23441a781c711520a5c45f8e5b0f9e3fe444040f389961ff470a87f10ede0214337852d0b161ef4052834f11a20dbc198830902aa39344234039899a1fcc3ce875d0fe21dbc1878a0b05aa00e47b48ee90f0603cc12288b513de2922079c81f1a321b9c042841107760ebc1db86750c9e194c39f88ef069e16ac45a81c7052e38b4465894905660f540678c4280731fcc3ae830f05aa282c01c879d1a321b9c1dd83af076e19e46bc852d038a19d4327865306320d3c40d88951c5a23c417583d707aa0f6447587a1091e0034079884885d71ff470a87f10f960bac2a84319838a14b401c841107760edc2d581c71c5a22dc6ae8819075e0f5c1ea83d911621e5c381848f01e62112185c79d0eba24f446c8d79141622cc29686750ca60d3c47641e98f3a1d7454481df1a321b9c2eb8677073a44d4327815f0f36282c2c588d1069e1ef20afcfbb0fae4172087c0a703f2077c17481070206043c0af8d190dce103c2718d0482bf134422d894314da2362087ca89014e077c68c86e705260ed449488d7061e18fc3f9875d0f3a282c16a81c101e2043c2a28929010a167c4578e1b094e43b444d410f95120eec1dc863912461834296864b0ce9041e17480a703f2077c083815f021e0c2c494830f0c2207a2185c0a7105e185418781e98c7e1fc43b789ef069623a41df88ee821f0eec1dc8637021e37e43068b550c96132c0f4830f134107a60878b550996253430c86770616200a0afc10705d2029c0fc81df1a321b9c20784e703d2250c43d815f11ea20bc4a684d506de24a430c913506c2203442d8e1506132ac41cd41e9814e07e40ef8d190dce041c174830f0c2218fc3fe8e1503d226941dd83b91bf21834325831883d30c3c20784e7014e0d847fc81e8820f0ba405381f903be3464373840f142a1e9432586a90cca041c273831906110d860868b5486330d8418c88ec86c3184418786430fe61e7433b84d510d20c661b78ff08613250c43d88f509aa0dbc1b989550772006c2048a4b126e0f5c5b54107814e07e40ef87a50cca0ba408183090732041c18c836111460a8445d439991ea0dbc1b9c85b15620e6c3bb830b8ede27c2184c7a50c96029c0ef830f0c2218fc3f9879d0cea16045a242e9814e07e40ef8d190dce040c4b0830f0c861fcc3fe875d1c2a0ba41848d190dce0a4c04283bb077219946fc87a50c1e18cc470892b14da252c078885d212e2294150829b117a08d446742e9814e077c68c86e712c20c3c32187fd1c2a1fcc3ae83bb0772253c1df892b05d2238431b8df9061323dc1b7839a85d30c3c68c86e71af222f41cd837106de233c11a88f683f3029c0fc89091042086c40541f991fe029c48381030c221b4c1858901202e1fc43f9875d0f3a07e4472839905d1))))) (q (q (q (ReplayFast.packedGroup 6 0x34c7b9410f80fe02a406880390742021420783bb08120edc21d85e7014e1564087849b10a6217c42b848d0a0206ac428410f87760edc03f80a901a2179c2ac80850876029c01c83a101e6103c2048b6d021e1d8c24a8501039a0efc48f81ab124907361db8931129206ae1eb84ed1ab5047649382a511f500e601c80fd88760212079c08501e610ec07e807f01521bfc06840fd81e601fc05480d10c8a2cac042843b0a8d03ce03f80a901a20eec1da8409007219148508540815302140d580a901e61bdc21d803881e701fc208815701e60d5c07e85a506b6005401081ed010a047404181ce81fb03f4079807f06b610441dd83b50b52377a079c0fd02ae126403f8015003e073431980f3022210441dd835505be11820e6c07f0822169468a807f015e06ac3d480fd02ae126420784e7002a007c1aa8111038f09648cc41ab81fa01fc0d58961038e125c0ab41c780fe03f431487ad0646021416486f7075906ae042863b007210ec31d803901fa01fc20789ff0932217418a86430356139c1ab81c711c106ae03f80fd0c7600e424c885d091624e43fd8709035623845aa80f1125906ae03f863b007203f424589390932217408f89ff059e06ac43e81c7838e0d6c03f84110b5204720e3c0850c7600e404182c30fce070411741ab862a26da09fcaaf124504f642c858510a904761da91830a8a074207ec4110042005400f80fd027a051c01d924d023103f6541807f01fa040e0e3892b10fa134c4a240fd823a040c09f86ed0d7601fc20784e3076a06ac495887d12c207345a2854511c2070407e8616839b01fc43e894f2332359c73e91b483570474081813f0dda1bbc35d807f081e138c0e6887b03561ea46b341ab876a2d142a28867038206aa0e6c07f081e138c4039198838f4a1c504886e82bf34f42ed8d68828334f46b485db1acd04fe1c4807f1a3204fc4ff83cf132e1174533413f810a0b2421d83cf0071040e03f8103010a104416482bd0b51040e08e807f08220f3c01c8141027e09742d485ab0dde392c054831712c2040c4704141810a1044041822f04d2484209fc11d079e00e4042843b023a0f3c01c83e900fe10442078015003e16942d4835509c604fc43c8118827f14948cc8f791859047603f811d081204fc01c86f7087904fe03f840f023a0214208843b0df21004322854716560d0403f811d075610442078021002a0504117813f03d9050603f8411081e008400a81eb19a6071c09fc343132504f600a801f1cc901fe413807e820f0a7c2f0407f80fe021401c843b1a3220a41a3808500fe00e421d8d19105210440108a6880ff186c41188271a321a2c4138d19020e021420883bb004200541dc801b087636745038687014e01fc24d848d16760234078813f1216254442f88a7027a2d344eb413f881e1024280813f11da23fc4978853113a0dec038830d023e0504397876703e607d446485c7127d04fe3678897109620940388c0c80ff01fc053412981060b0c11841078cbe189474540ab860e2c9203fc76310161b3c5b6403987760ed4083813f02be01fc177803880ff02141da82c1058e17b42a28b45230500e609f81070072021420783bb076a008400a83b90036102400f83b700fe411c85086fb0a8a377c2ac8b452306129c24f832102522c241c3835b05fe04641a1820b017e0ee400f83b7015603cc4bb908c80ff057c09f85eb076a041c0af81dd0776021420880211bbe129c03f8ddd03fa08e20afc13f00721be409f810707760ed4316868f0a8104fe01c8d19039a041c01c811d0c5a20aa083c039010a103c1da83b9003e0edc09f815f01b6034c0ef81071a3204743178475029a1f8425286f3068e0d7c9498b08820f102421e81df010a057c06b80d301b604fc01c83b70bce17ac0fc825f03b610441dd802107721a0437d8b4f066e041a0edc0150772006c1db89b5034e07142478489011a0bdc17e822d03821aec1dd83b90d0207a437d81db06b6219c0d5887a83f3179c04280d30822103c0108015003610242808507091e04c404687cf03f206941c6823e83f310440108337047d077e09f803903be07e212fcd5b1ade35b46a08c63189a091c11ac277043700cc7ac41f980722c8c08e415f807207e408e8b2302bd07e60af813f0072077e208840f077638a433f86fb18ca0d14335415f814e04fc01c81f907d6055c0ef85f117f617ac60885d708aa179c0af8c1283bf021468c87e10592077a0fcc13f0072102421e808503f20b242f88b4a83f307e42f58a59023907e61db8d390bae11546ae81df0bce357c0afc56502be334c12981e9804200549068b5503d9077e1da80210772346408e87e10c5e0d7423a8359241a21840e8c1c719a5073636289630cba257a0e2c1c5128e27e444741c5838a22242768886838b13c427a892e827f029c01c883116da04fc0e281cd077e047453086110c9a1aec04283bb002a0edc3b18559202e24943f887f30f9639143ce8a4f1126222c44287cf1cc246d433a41cd9062029c0e28a610c2200e408e86bb07720edc491876309a2127c31e8d7b0ff613ac28641c584be00e45b68831014e1b1c3b1413f80722db44188411004207140e6813f0d9229ac480413f839a20c405381c5124618542d7815700722db41dc83b71a321bd4405830f027d073641881c51246) (q (ReplayFast.packedGroup 6 0x96c16343ab83f608b21d0c4af02ee136a1cfc4550a4a0f121cec25d22c903e607c90b4873348046544373a03e278c19d84c308e60dca1bdc3630b490dce30282e30992039c8fa436fa4ee07721b0c0e700450d2606b926a868b3e9c0ee4341805a3f0c1e1433185f2383c3b24319a17e09a48b442ed8bc60bb20dcc57103710c562ba825b217107861ca81e0862712cc0ad88011d2d0c461958a6f0df5029e19b80a6858b015c6c8878f016e0b147dc430f8d5e174a185c70f12f10c262bb8e28839b015c0e643078f063c9a181c26922f90bde2ba825b22d10bbe25e829685db15bc79442eb896e0a5a174c57b04050b3e25b843503b90b2e1268337219d0b2621981fe858f0ce411e405d85960172162c18f04de0f82161c20b0991005600a874c8583005479e42bf802a2c6215ec0150d590ae600a8738825f00540974133802a04ca0fdc01503f50ace00a8f7c852f005473b425f802a3dda105c0150cb5080e00a8fea83ff00547d141f9802a36ba0f4c0151b7d077e00a85c883af00540eb41dd802a1052011c0150045076e72f81ff0e2d07460bb8ca8839f00548fd41cda0963cc20e4d1410fa5071622d83b10f621e143b584df1dd2158c7e241ab847a0e44101415f8aea08fa0abceff1dc9050e0ca842102ee3dfa09fc0e920dd04f67a390db1d261e9c8ac848f07e5047612c8dd082271b0c36489e6821f15942ed8b0e820f005475e92650d69040e0d4819c81fb0fec82340f3802a109c20a8ea11f5d03467278ca8815f017c21783f907c902a61268ce2814f462411f408589fa3af2041c24d04a601fe92c8ce280eb10941f783e524560f8a01cc3f520fd008611f83490471007e08c84990221006e2db8d54802b28d4042801b002a007c0418156803f006c0ab8015003601fc05480d1010a104420482bf0dfe125c248803900ea008405385d109a2007a053c01b01e601fc05480d10d7624244ae894f12ae041c4674021803603cc03f80a901a21aec491892711f6249408388c4803f007c03f80a901a2006c37f8497081e138c6b4401f810a005400d807f0152034437f8075057e125c24880390c8a127420784e301e61aec053810309a203f4057813d00420ae41868e5302be144c0f88935003e1f1408f876c8207249c49285b31189029e00d807f014e257207ec07f0152034400d86ff092e103c271841101e616946b340a792ae16cc467407585623aa201cc3bb015201fc00d80d10dfa0ee437f86451bf203cc35d893d1282251449f8921125e23b430c85850a2e111c3298f908043006c07980a9120a1614480401f87760ee41ba836f12be37e4479401580fe02a4068801b0dfe191437e801f002a1a9c745401f80fe02a4068840f003600e4053906309c6104407985a51142229444e889f113616142688d66802b0eec1db8559015201fc00d80d10dfa0ee437f86451bf200e4053849d01e600544a988571206255c4a488f1054a0c443bf4015803e00e4053801b00fe02a406886ff093a103c83184e3082203cc2d2808503ea005401080751ace02bc05280fd16a2050a07ec01b01e601fc556407583ea006c07980a900fe0214081845b014a213c491892b115e047405783110a2e18640e4874880431044079807f003616940428ca1193202bc0528102802b007c054807f0036034437f86450072029c207906309c6104407985a500420054745864b233201d46508c99183a1f2408191b919a501d620880f300fe006c2d280fd1e6601d42c38d6681fb1044079807f003616946278c4508b604fa03ac037082203cc03f801b0b4a02a406886bb1ef2455c799861f0a2e115c6b3852b00ea057c8a18e5c803f0eec054807f0036034437e83b90dfe19146fc8039014e1274831801f002a10440108113047900e600d83e902ad006e03f80a901a20eec00a801b076e00e4087813701fa06ac24b848d014e411c0468559039a0714497889d1c4a24fa0e6c015003602341db88a5130224e47058956838b07140e7807f0822103c0548039074206ac3148e8b0cd603f4087813701a20eec00a801b076e125c24680a7208e02342ac81d1069607320e8c3b7114e24ec7128958839b008407e801501e607ac1dd83b700fe02a406880390356125c8238559081e0e84204848d0a02029c0e681d1112e49c446941d1804203f400a80f303d646d430c810f061a447a0e7c039035618a4745864b021e01fc05483a115be21ac43f848d01e20c34438811f09da17ea0e2c07f081e05c426a84e71a0906ae03f80a901a2103c27180fd021e04dc07980850042005400d843b0bd6029c0468a610ec6341408184d11246226c0388c11237246d207ec3b719f606ac079807f01fa029c53080a901a200e43b183b7081e138c1dd8e2d038a3414268892307422db42f59047010a0b1c10685d707b20f541f58be91a2a345c67180d30b1631742db8752838b03cc49283bf129106ae05480390742123424b80a707760edc71681ab12b224ec1eb8cfa835701fc01c86291d16192c24683bb076e38b405480d10d7606ac481893f12660dd427685110d4506ae03f80a901a200e420783a10812123428084110c523a2c3358497208e029c04282c7076e06ac0e287cf039e357c2db88c709da23220e7c3d7118e16dc68b41ab810a0edc6b78d5b0b6e0fac1eb8c0d118e) (ReplayFast.packedGroup 6 0x19f63d588dc8cf317a406e467799ba33e463c80e90fd519d625e81dc887310e40ee44c588520a5a052c56f085207742f284e1243e02947f7426784ce3f22161c2c303b90ede2f780dc875715bc21483451d250e46073817b205a0cdc2629139037e3a341c883b6830b0614879408d9da20eac04642e18a8a2642141c429050615ec8f4820505c10bbe21482ee80bf10941fb805f22b5152e12d857521b6152c89d8615a47a441a0d5c57504b60cdc18a81ab20510ede76883b6898b0cdc79d433b884e1852095c26f031e0b2a079c24d066e407c209823d00260cea076c1831b5204ac07680f2825704ac694433b849a039c80f8761067605ec19b8413098a09fc7e691391f9e08f229fc53f101d07a621381e883ff109c0ff465b8cb600bc5ea40358aca459a006c035001905668608158806300c490240b5884202d22acc4130ab118f60dd8f60805300b40144373a31e0dca279c3b309e612a431e466b84161a62334ce270d62198c27142cb9b92104c16545d19a0e174466f466797d617445f046178422014421182770486294c3a983e91069050693c85af0282185c01886671a7a090c87a466797f2174460546179a5e348430b8bf087df10941f7843e8ccb498477842518aea094489d8f611dd919762c68cf88cb72fd42e88c028c8b34542e88ce282fb33c42e88cda8187063c0be8b6e801742a438f87170f7636442118db1001602e434d86450185195664385d11915193e92c89d08c97036476941e9898607a2322c18f21f9190e0db8b348c8317c421e463f97c633c43da8cca8c7b176c2b2827700ae374c87187270d361e4c83b85008c77440c5ef442d885a12dc0ee458d896e109c0f445878b0e46b22c2c61f0a2d07967a78deb036e0d2c2c281e485770aec4d6447b8a5a11ea1e3c58d238e0f1a235c46b0d110da6163833905b206ec8b6836881872f440618bd6801736440054623950231fa30cc07112d1185e02a8e6a8c2b130c0ee45ff9d1246d22dfc7810547097415145bd84b60bdc52a8dce8ad715d412d90c106e60562151c575003201a411e8f7122750a6614c82a30e46394228bc56b0ed616fc2de86550a2e17fa2f6c781090617b2309c7831dd10dce1b98337209d18468da859286c301241b04029805600a4644460f9dba3b8c76f45fb9b523634654412b9cce36a413f812b035917e65b790388bef180c70b45ed809e41120e1c6670385178629c85e08bc743ac68645e19eae0d122e9d0af067b104c80f41c38cd207720acc25b0aea0c5419b823d003a06ec0df829122da0bcc1c8873d0d2643fc2d540ffa36a151407f8a2d014a264207fc545236a2aa2061c0550a1d02ce402833d0259025e12380c2801b037c04b80ff02b2070c059800c8ba3091c04e80558e3e015438b42c1897e0b022e7c57504b63dd223dc78b1dd110160bc86711dd611ec38e84051f2d172619d86988b8f0e2c8834411876613ca162c41d05890b8e17184108b87161c7a040558eb21eec6c880548a1f091c7e84227844e143a2d9c4b3032a16ca05acb6f016916e62928f628b630ec42d88ef08b07443465444f38b62374a005c4f30015150e38b871d137637142c1913c89e736c427980b887e749645e643818c0a150a099c01d0265075e02f848f025a075c1f94055848e176c2b2827708461f740de8db31b62374c05c91050b7a07d485e805507023c822d9c0b90b631cac22545a98066091c8db90a88b171b1c569861b15f501060208fa51d2511d623a8b171709162693d86b10cc607722a8c73d003a1542132c26522c50fc690783f10b121b843678bbe8b130fc49078b8d0d8e2e2226cc57509b1161e6f5858587161a322bbc6b70d620bcc3008648861f10dc147830e8ab3102c92b40f3896e03ca068c09901a115463048aaa8a83025c2a04133802204ca24cc6d7093111d636c847482530c7c09442c78afe0b1a0dcc5350371151e23687ee8017025400543c5878a3c922a0c3b11e01112e04a844a8a5f49d4677446788ce3d12228c6030c91113e33484510c1904ce2278132882b10544e44489973a2e6c35e8b98826704cc244451399da2dbc62c4511957a2aec35e8ab88a1f017c1fc83e72299134e5d884d317650a865c08b1b05422baa25fc4bf0cf90a7e36b829e8a1b0d1c7a745079d761b043698b0289eb3acc4ec92090dc227a2278c7e920b63a0a276c98913061b6c4be44e78fd2390c0f344df9c92262226dcbb517661b0c5c044d59f0a3edc17f4105820a113600891a687cb11341f244d38d7a2ed2268c97d130e1b244c542a584ae079a14fc6dd0dc62e3a14dc29f14f2290414d8a5e853f0a9414f829d146d0a9651882a514b9133656284cd176e1b7c5c244cd8db21b5c3688b8289331b8c3658b9288eb1afc36b8b86822745cc089920b137d11ce4ce87a3133505ae5a0816b1685118675d928915d911761ca810688af2a3421acba915422a7220ac9c70d7a272a208c4730229103e5479239176e1b0c5c143b59a7a30dc69b83b518bd10261ca83910ba50ffe3178dfc87e3483c6f18bb10d922e021f1c2f30c910f661ec8ad087c30e547f643d995de1b0c57843d79ec646321eac0131d810f1684f83f1001e17da1ddc9df01890ee602f9236876f00f41b043b5996235040bb909120450ebe3ac8f1e808301041ff9250858f))) (q (ReplayFast.packedGroup 6 0x34053808d01f234141cc8717015e11fc7d98117195632a40038d0e822f17942b7842f05863b6c7f785a5099209a48c040a7816600340468fb3014e3452046c0b3001a029408b80f90246023456387171f66341465483a71a1902361fc83e7085e43644488df7029a02342e0812e8247003405280b3022e03e40588099085e0fe486c8df707ce22440a68fb3024617041da812f81ce07748c691d5239208b2091c117001a029405980f9016202647d983b5011b02c47d9808c81f302bc23f889101f1045e059800d01b60ee2059c0b319dd000e0bb80570286000c0e640b399f6048c08b80a50bd202c404c80dd085217942eb843f07d234542d780b319c5045e09180a5001a045c09785e51a2904be00680a50bae17942f485e701de338c2d780b31a0a00cc854871d1b8a1c7c28482470852026468c900304be0a5c78489b50952469208dd15f1961045e2f380b70bae17942f485e7029a00cc68a8ce3048e42a438f87170a1236447dc8d0d20062dbc86f8610816f10040a6803d08da473488487e90266045a059c41d00660ec404a824721524154382821b0e2e187c29382710f1e41d481e84471aea14ac3e68e5f0e7e19443cf408d880210a40a6803d01ce02dc0bd80b3205a046c04641238506029404c80b1085200da090c1d119d5046e19a840902cd03e6343854681eb0fcc61b40ef88da238a05bc0e7009205ec16f801f087902d6830812f034902ce0bd841302463eb40d6917102620b8c2338e98814f053401e842924aa15bc2f280e702f607747ae81110ab2463428c837b1b69029661681850019028e0a6817b05c60e4201bc0a301ba110a006ccef001a00dc05280b3085217942b7914f05020fa405380b524a6325a05ac7170f0619f473740a78bca0a0464b85e5005a453c1f480a70f0630741e1852504da36d2059c00d014a00dc2f28281085215bc10181dd095233ec2f2842902ba3412052cc7f006e029400685e5016621dc14083e91e66356421485e50ade390405b87170f0603e481040b3885217942b78675050202cc6ad8d8d1975029605280b5006e003465480ef10ee0fa41fa8cf9024233da052ce81001a00dc05a80ef18520fd405240ef8ade10a42f283eb1c821e0c7938d04816f10a42f2856f01e902d601b800d0ade17942148443073a01b4058919701b900de01b800d085217945e980a3880210f201bc00d0bca00dc8a7828108022f942f2914f08020fa405387831e4e073c5f34037801a028c01b800d016621dc1f484011e662f9a059c4290bca15bc21e867507d205cc7209262806f003401b80a3814621da052c8770019028e20083f517c900de006856f0bca10a401b887707d210047208783237900de1e98037085217942b780b1087a487c1f484011c82046c3c18bc7014a028c0ea839f05d9028e2b7842903ba12ec2f286b50662156417d82f91b6a0814077806b0146417a053c433016a453c20980b2801b33bc68a8c7f016e029c03680b102ea00340c8c3f50f02019c875855309060a0416485c50b8214148a381351c8e18340a984a10c521292006c433001a33ea0bac43305d63412048c19b226d00361f58f270f061e3c81a8477083a1e3404887890e5a00b402880950762363c6c8845b09d642c47dc8d9912f2414c0cb90450952064c0c881f30276037c0ba8567001a0bc40d98f18832f3ee46cc8f7b032e414a05bc0b718fd089e1238226816f02dc68640f5a4a60c2a05bc0f5016e3c1468240b781ea029c6168d0508b6108402882730bce346452b87af0f6636443c380b71dd209bc2ff4273895610a40ae828119f505761f5868d060d04860ca873681eb029c016815d01ea048485487171b220bbc34041218162048463a40f5814e057413980f50526026403680b101ba0c248568d5a861300b42fc90a884e70574058827302423502139c0a702ba3634243412188520fda07ac02d21521c6c38987170f1e36441238051012a086c7dc903504e609c409083b1048e0fac79a810b1eb6415407a82131bb5057663f80a7080a10342a18d0d076210a4028830919f632a406f8dc30e6605742b18171065a1a3c9394543852601b40588c4109af0374856440d814e343424383eb083a00b406f9073032a073439287351fb1101667189c518590c2633a8fdd0af20c221fbc5e900f20fa421e428b8bd2135a053c0a717d102d621490b107d2453a059c3e91c81029e6778c7f051602cc67d8d1507ee029c20082e919c6091c8a790470bae3464682845b0809029e1fb80b50132150c563824704361c5c1378d911f72063c2068171020215ec053440d8a862b1c1d88d051a1a116c2068f688a870ec466f8ce102f2116c7b49027081b12ac2a140b580ae338c56387171b22343417780b487ef02c403c83e908190a2e85b8c2c816702cc14590ad0162026421783f50cf210f2059ccef1a2a02cc1458c7f236a0fdc66982491c6a34121fbcfb321b60fdc217843d0b8249f40b990210e2e363c6548f531a19121e1778ca885172fa48518c2c844f177c20240b397d23d1c243803f044e15ec14580b31cc51a6e7b1807c86570cac17f43318ee20cc4083468f84b24142346c41d0766025439f85631c811a2e30291e28d13273466941af805e037c0ad81af0e011a0664e907318dd19fe77d8d188bf31c5c6c882ef0bf1) (q (ReplayFast.packedGroup 6 0x4fc63a417d800e32420bbc4ab09ed05460b881aa8293441c28d40f381e632a209ec00717b104be003804b17a504b634b854681db000c68b40df804e480438d87130e2e3644003841d12f207dc8e7407587d23e4a027d07d076e453a003c003000d0136058854a805f42b41db8280800f013400383f5084a00bc68b8d150c8a108c2b2807519de0ec406f8d0d090643ac3c0804f00d241148ef8717085a409c68240df876215940588a2919523c140768d0480eb01340178d170c8a3454003842501e2026403a84831a1a04f45f48d8d1952493c6829199204e1c746e284dd1a3217c4140404d800e10941fa80f101620134677807513ca0f1409e847f1a1a2fa46c68ca90bc242cc13c812e809b345c003857501be34141408f9924fa17bc686804d04ee338a06fd16109523eac68c83f5084a02643ab8f690a16149421f8d0d04f2412202bc3f5022d013665480df0349001e0018d17000e02c467d804d19de16ec02b404d809a341400383fb08d2050c7608d0d002217ea026c007204e1c5c6c88ef119c6001c813871708463644728826f005e01440bc8f7f031e02540588cfb0b7633bc0268d15083612bc1658ca8809b0fec096404187f60132003cbe9000e0104749805d801a345a020c0071d26010402bcce319f6025c6774041839e036c7498041044a33bc68c8cd304f2345493a85d904920aea020c40101b6023c0a881492482361412691530c7a0bfa003c0070006010468b85250006015c0bb805d02fa025c671417d805e03c404c8ceb19b6374c07487250e32028486a87be82ef3da48138cf31e56336a02ec05700061494017805d1ed205f4679405d805e149402b864500b9025e074823480bb000c6738cf31a12346c09f80970e2e06b46c88d111f722dbc0c78e6680af1004001802f0f4e0f2c319805d00ae1744684405780ae10740178179204e3dfc38b871b031e36446c78d9904de1e9c2328057076600bc04a8e9d02ee32a40c981cc80bb341481387171b223664137812c8083100429280db008201742f7844480bb036c91183cb039e000c6828179204e1c746e2805d1a3e344426e8d1a80bb409c38f85091a2a452c68c4041808217bc702404181b6100402e40078a4a10040038ce90082036c70285ef00bb151401f822500b901067b48cf7000633fc66e87dd027e33f438b865d1b1e3d4c86a8ca8800f000c67f800719f206cc66e87dd19fa07fc0204007879633dc813871702f21e9c22a800319fe03c405884ab000e4104654850b1a02073c66e87dd02b233f20e7c401039d074e1fd914e839f036c043414387f6050a0e6cf17066e3a320d9c0db201900de2f58fd7081600da0d7c5670ad23f920d6c45522aa0b3433683e9077e453c2eb85a8834b05cc7af8ca8833743ac3c092330859065e21290e1154d064e3008607067e15420c8c3eb1e4d05ee1d8844a82ef037c7738e950e05013602692510a7d05d60018d5482bb108c2b283a51da9055e23182be8287453c25b84691d960f248aa862d133e0ae2098c3eb059904be12d857508ca04b40978f171f4a3d8c0df8614825f096c2ba846f0d0a0b1c1b481bb0aae0b9a096c25b0aea44ec16c83d48247000c6094117901e013410f85371e2e3b0207cd1f71ba502d675086948167176c154911b1d9d02be1a78ebf031901de108802b0e261d0c0e9807680d7485c03580af1b3606fc77e40af9ce20ce419b8ec6811b15ec92f8e6280d7485c76083c9002637941c08e71066e1322001c00d0162000c219808d00d6026491183fb009603f4053904901ba453c77288770f4e149422a846508de07e408b8e99015e337467e8c791a02089c67b40af9a2a015c1d98ca9012a02bc25780b301d2027c38f87170a120b1478485cb035e3212059cc751a8e409c338877c815f015c1d9800d012a31ec66f850f242e03a438b84a9058a172c0d7406b811a000c00680b124460fec02580fd229e02bc06e8191008e45d46ea82c908ca11bc0fc806a815f000c9368c2c814b3c5c7c083d080d710cc78b8e990a3a096405a823922660a1c242812d00d617d2001c0b3013200340258003016210a404680a72331000e0598099001a03f402583fb085202c404680a7000631f46708d131a0600bc074809b0e3e14240528e930a4a3c2443b8d0e814b026421480b10149000e059800d0096048c09780f9025e003402580b3011a32a409180af000619da097c0b3016200342148099011a0fec05281230162003421480b30132023405380fd00963a4c3d383ab0a4a1154255812f1a3a1d04640412f825e321463a80e90fb104be813871d1b8a400c89e4123811a02cc058800d085202640538d04815f1e9c2378e9300960fec21480af21b20f9c0eb87ed0501029e1fd80a681f332a42108b6f000e3b5438b902717a502ce00680b302e2379c61640b3985a343400683fb0096434c74080b3195203f407c8bef0d06321207cc00d00963a0465483fb21a602cc0918b6f025e1ebc8ba846508aa10a452b813101f21a0c640413181f22faa097cd911b1e3c4c8398bd28247340c63d868317cd045e02583fb014e040207cc56f0bca09b41618fee8167011c214834901ae375c918836f02ad029e1e580a581ba10fa046c00d07f60a2a006c00d0166029404c80b109ae02cc2f48280801b33bc05280330166) (ReplayFast.packedGroup 6 0x30245ed80f88047012c0068c0080170004006858d005d0006000802300020034017800b01da16bc0038143006200d46468131191e0fd40cd4035801a00bc000814301da16bc00380b1192601e42dd83e90336325a018c00d0279002e00080ed0846003401780b1052609dc0188247074600d40a1800b0066196a01ac03101da00340178001096e091c73c912b02e219b404f8d8b0b2100c60038ca10002008e00680ef005d000607680010046009c0288a971a29008e0188023009634dc0768023006200d46a18565001a0504211802f245a046a01ac1b7006200340178001004603b42d780990162457c8d68253041a3dd406e80d100ea3612018c023000e3244000802701da01440038a9719410006006800717b203b4006802f09d6012c0188037000200cc6d98c030e4a1ca402a87d50eb21eec01a4037804603b40068666806300345fd80238046359c01180070062352c0068023181202c403c83e90762003401180ed005e159421385af0b7635643c090eb006e003c03480671b9e477c38b860f0d1100c60258c98804700c4011403781da108c00685ed005d008e07680370aca008c0268423001a32a49168be2809b00340974023801a001c0118bd8806f003460840319a2a00dc013802307321c5c006802f084e03b42b28051084602c401883b1245a16ec8228483197500c607681d1004e0e6438b871f0f761424025800d005e0174026914b00621764292908500b6348a02ec0ed012a106c2578cb680b70fd40ae404d801a00bc2138ce919ea0fd43204037801a00bc2138027000e093401b84c301220cdc02687250e32026c4e68171099e31cc0b6827f043e08747508011014a190a026c0ed084604aa01bc02707321c7c3dd87190e2e0744006802f01da15942118007012a32a4257922d01be106c63b83e918f2074c2eb815c804700348af802e801b003400380db004603cc63f402381da34140a8800d0366343400681cf01b6100400380b11a3233bc63f8079029a38c4770840723ca016c11482511a29003605983bd001a001c011803702fa025c64140378046001c64b80b300ba0ef4006804c8047017405983bd001a02640588023029a00f4236803701460ccc6fb90db0c0635f2011c05d01660ef4006805f004633ea02fcfb31bee436c8b0805f24ee35f2051c46d0b1a00dc05b402380ba15d40a6803d004602cc1de825b025a028c0aa80d120421c5c6c88d9904de44ec11d801d21d2435a0aac3bd001a025c68b402380ba02cc1de800d0162100401f8575004606dc2e18f4f04ae173c29d8535248a3a0c53784d9089e10e202ec05d016600cc322405d81660ef402e40b382a233ba01ac277084606f412385db1fd2164401a81f5220a08643a380b281e73b84200846d239a11140408d9d09c5029e63a804b19b500be053802f19c5029e08b80a7016203ca095ce51025639ea0a8c04b022f001c63f40df804e014400387110e4a48d2017c0a717d2009c07685af01620a4c77887250e3200bc06f811702a2026a08bc007022e31a44f2866518cd045e0258cb681bf01440138a97000e037c65c804b18e1037e77887250e32037c0ac8e6e81bf3bc4392871900a2009c54b8293000e32541fd8f65022e1952017c0df17d203b477887250e32029c7378155005e0566120833d06e5008e6f581b70716008c1038290805f03b45f480a700a2009c54b8cc501da2fa405380df02aa3bc439287191eca0a4c2d780b102b202642c3802f1959056677887250e323d9473783b10e4e1e4c39487bb0f0a01440138a9704ee108c04a815882ab3bc439287191eca39bc1d887270f261ca43dd878500a2009c54b82770526108c2d78007012a02c40aa8c6718e237ac2e3838b0522081c28d8c6b02b30fac81a847911ba42d414c858482ab3bc43928719204205c40288027152e16bc00380b119420a4c0d540df97d203b477887250e3201440138a970526029c2d780070162037c0aa8f65052605646618587195d056681081711eca0a4c2e981ab1a61037e5f480a701da01440138a97052616bc05881590096037c6a88cb5099615aa0acc00717d2029c0768051004e2a5c14985af016205566368159193d037e0258cb5231e3522053cbe9000e029c38b8d9120e631f40c9818917d203b421180a70e2e3644728826f20e61c840aa804b19da340c1d8922d01be0934257844b0ac633e411c8d0f07ea10948b080190bde09941f282c283272fa407680a70e2e36448398ef119c106265f480a70e2e3644839800718fa012c2a38ced0d2e064a053c1a50312029c5f480ed000e31f483984b30e5606b46398ecb18ee0ec4810844b02e2320479f8278835b001c4e68ef5190106960c480ed0b5e012c23684b50a8e19a434b80b102aa069c5f4805101da064c6768cf50a2633c434e8565111a370a0c9cbe900a203b41d88d15248634320c4c0a717d2009c90080ed0312064c73790210482340c0b883b102aa009c02890731b861c942b185650f0a32ac7c582790c7a17bc13285251f0e444c6f041938312012c5f480272402352a0c4cbe9004e48040c440a7814e2fa401392010312012c675813f19bd06260038c7a814f03b42d78099016203740c4819307f6029c2348ec1010236143f18013042e138a0c4c46d0312151c3f18a9b0885064e0038c93000e)))) (q (q (ReplayFast.packedGroup 6 0x15942ed90d30316440c38a8bf317fe09140344031800e000c68891030316003400380230aca176c778810f0f6a1c942a687d50f0a434c6938695005a16e41e3400d80b600c43258ce2800f00340c28006801b003402080230086001c0018001009a463c628804f1845010e02880068083001c020804300a300040258c3a80870104001800118a2008c1d8800d00a215946e18041005200046228041000e00048c78c228083001c02580431a6e001c02080c3001a40e43958fb50952010c00180791a890106003804300bd0036020800d000e10840118003012a012c0218067030e463c7ed846d0e2a09045fe8bdd17ea15941d88dc31fc22fdc2eb828080cf01040038043001a017e0148d3c808300a40008c45001a00045e38007000203cc06d8c24801b001c02580070046000c0008041009a463c0068bc9179e2f141d885b2801b0004006804d000e05342009109018613ac011827701721ca43dd925d0a9a436c0998f82808300a40208d4b000e061c38a8c008083000c01480411ad201040038003030e1c54609404180460ec40038421012a15942ed805b030e3f6c23682411fc1001e02d804120d6001a020c05b006213ac01185810162434c03390d10e2a069c5b7824102e2010401880670e2a05c463f805f00b6434c8518d3702ea09dc03a40679952017c0438be10062016c25990d300461604048910300cd0246091808789660654018805b21a6017c011858120721cac076807919b6440c31f407982f6008a02fc05b0c9600c2003c05b006213ac0118581016201e41de800704c203640c081a716de46d4170400799c6008c043856500f20ec402d8031084202542ed827700be1a7476b80070fbe1f543b58f9f096632a4865863a80bf021c02d80310046440c0c5871500bd021e043805b006213ac01180030162339c66b824503161cec34a90b71d020964009857d17da069c5b78f7504222a8a043c05b220600c203cc03100b6434c677407599521f0c6744069804614b41d880951fc211542c787d71f75017636d8b9c809f12cc2d8402b882615c42b9859723a5008e018805b21a633bc01880b101da16bc68a8023005633ea011c05d004603b40278dd30e4e1c4c6d58be880bb00c402e80d919c5017602d80310c6a345202dc0291a09015e0c58714809b00a40008c448047334c0188023009901560758480809b00c401491031acd010612a80fe806b130433081dc805301340768029006a010402a8be919c61ed402b8cd280ab010402d8035005203b40268be919c633bc08785b10a9a12ac2f14041809a01540208be919f60fac6774041809a00d4014804101d9015601a802901da013402a804197d2338c67d87b50822334c255804103fe343202dc035005203b402683e907f60156677803100aa2fa467185b1095e1484654405599c63b34669403581da00a42b284230062010c01a83e907f631fc677854104c632a201ac03104c2010c06c80290b0203b4026808720fa016c01a805507de33ba02ac03104c2010c2b2858107620ef493a8054806b00c406c82610b02010c02d8565006a0ec402e824f0c2631fa01ac03101b209842c0804300b6159404a8cfb19de34648a08034805334540018031016200a4015c42507ea438421283f5005609742ba89d3054648f40a4402b8bde1102014ccfb00d200ac67180ed0062036402182611e46099c8b7802918fe05c46778051084602541f5845b1a1a3c9c6de84ab0f0640c46c8878f228213bc29885b5017500ae0268be9005603b40188ef10e4a1c9c3c287130f2634541358dd91eda2794677802d00f2343403a83e907ea10ec4e883c31e4e0f047bd8cfb041a149463f8455026e40d408291c91fbd01e60188f6d02e209ac2118095095607143114075805634544f28cef005a0ec40768ef10e4e1e4c39487bb0e4a1e140e082770846000c01880950162453c2eb807519f600bc1f590350782111c22c851680eb0a4c2df402b99a600ac07682771a2a00c49178e810b0631fa034c04d17d100ae0268be91a1a03b477887270e2600ac32783e90526000c01880b1084e34540348cef1b5616fc67d4069808e3cb2033c423012a18fc3b485b117bd017e6a38cd90f6a2fba02ac24f0fa61e0c8a5805480bb0ec42b2852d049e2f7c6668c730f06064202dccd11a1e344c63e85650ce2176423d8ef319d9015667a8ee919090136026804f9a2a4524018404d8062013420085251baa160406b8dd70a5d0136018840124da428c06b8003088a175c68b803121a2090404a85650b1e33ec0e48d0c808b121415a9136806f087c02040358f5e1f4c8a5898d14ad00c60008c2c805f0fac1e14023800602c41358dd91eda01142ba8e871e9e07941a582b11ce900360018c5080170004620400780a209dc87140018002003401780990162008c006802f000215d419d858d0016045c0258007004e03b42118d4b196e00d4900400b800e03b421180b1006201e40059021006b1c6406f4031801a00bc00080990162008e1f4804e8017003401780010aea0cec2c680d101da002c0008293022e02c42d785868017001c006802f084e03b430b8cd2800f00340038bd90002003401780990162002c1fa804e8017002c01180b1013200340178001009e0fa42ba833b1d923de42928279001a301400680ed17f6) (q (ReplayFast.packedGroup 6 0xaac1cb811b0db61b541ec8aed020e189c1f1411b800603f4025842b1ae2342c642924f062632a208bcc8301fa3212071c06d0132279403f80eb01d2044404b8003002a14e429980e3009610ac2cf859501360d14762818d020228ba088c0030856486a07accd519b231cc6678cd102f21eda077c6711b821a744b240ed8baa000a075c09719c5038603f89b902e631fa058c0eb0162289c36d8a1281631b043678a10815328740588a1880d33adc0014057960a2be42db8acc809b000c03181fd1b0d009604b82f505f20eb2010c00308ba015c06440158006025c7498be908560fec0258ef9101e0f341e48d9b001e11bc2328469004a16bc07e804d0cd601a484f81d303f20054117818d02023a6478b85150a4638042e28555019636940c78301011a090411f802101520d0c5218a3d146629145188a3f146e1b04310864d06fe404488c900910260b543cf80e118a638e4663408d9d62000a034c00307f60f242348025011a013601283fb10ed009600183fb079a003c1e4842b004a42847a6809b009a15b42c4404d804a096c01283fb07923d340268d9b152616aa026c00307f60f24012804b009a3d3404d842b214211a423783cd001e366c77c8069031a05848c680cb240e380481f8d19031a04742d0816280d3000c1fd83c9004a012c087842b214211a423783cd001e00446cd880f1df201a407780ed147225ec81f864905ea157c9038f170386082c1b540ef8202044418a4069804a000c21583fb21423462026c09707f6203c749822f000610ac1fd80252142453c03483c908d21194237880f1df2012c68c919919a6464402685ad06ce0d8c53180ed0d9a03ba026c35d0b59009600183fb085610f404b800307f60f24234804b1df203d40c68e9308563ea408b846508de0f34007880f17d208bc2f980250dee123424d897b207e1bac37880ed009a070c1b5404d8c1a13247b184eb0abe0db40f880a9009a2912054d259015101361ba8a3b13da290c08f830d102a446a012c00307f6203c74983c908d2012c77c80f5021e10ac7d4811708ca11bc22a83cd004a003c6cd804d213e07fc3068f631c02157c065926709f61292026c003012e063474e8be9099249dc0e186631d5e08f405f8731048247f468a811b198235046ad8c4d1ac235bc02683a08237025c1178be900fe26e207ac003012e0fec1e48e9308563ea423784651d3a0f340078d9b101e03d419d84c70236082414481230d72123c246822f0be6157c26a83a90621048e00183fb20fe380208ec40f023a1b4c36386e11725047608e86cf0db62f0a08ecb8f0d822e4208dc0032076032a03fc09700fd045e00183fb079211a40258ef9020205c4087846508de0f3400780111b3610ac07a80030222032c75781c302ca092c3064111800602fc87b410f9622000a07ac46f07ae3ea2076c3fb14e629dc1e4846908aa203c77c804b1d26025c5f48cd3045e28dc92c807124f2072c07a85fd1921037e00180d3206d03565978b310da62c8204bc00301aa2c4400180d5012e03b481b83e901bd025e04b8c2c8207040c00140b58006130c0cf838f016a37ba082c4cd053e041436d86d31711041614f8b8b0dc22ef207fc47509b503e64bf861912e903ce1928327094503be5228a9503962992076cdbb0005038e29e822e819b000c06680e3216e2fa403f800301c6011c067811d0a8a42dc117852f133103ae50e8a1b0d86283a071d0ef0005037e7f38cee81bb13ac26580dd000612dc167857f0afa474c34386910a91037668282e91a19036e085907912f1036612381d881af016c21f40d18e0e1d3c00040878aca021a039ce6b0e3e1d642ed90f904221c6c389802700e60c347348247054e09d42b285090b1e14a47cf8e5f0ce219bc339871701260e6c068877b095a1e5420d83ec81a3009c87c82110e1a01cc1538777061a09d41cd40c38a5a3f4a05dcf87022902e675883511e9502de1c681650351023614683fb08ca11bc90b80b7101e14dc04640b7851a01aa05ac16f002e39b2059c43b217647f483f90150b8238dc27d82b881631af450d40a588762e72011c0231761028e20f8176813f0cc42ac8553230a00e204dc42b03b9025e0668002812b17943ba828d150a096c8a880851d62006475a40918426038c1104087848e467472f4079805a0fac8ca83df03de0f041e181f51e6d01d631286988087010c36d86cf1609014635981a300a101a6215858880cf2a645c5835b1651017e408813e809b091c2ed85650126009c026405b8856000a026c1db1cd5011e001804d008e033c79740578726041a026c003009a033c31a405187260322027caff15f61af457e404d8006033c215922f1ed63cbc0bf800f018a000c067903707d2063c6548d0519de1cdc63f404187d60102021cad90d822b5a020c053068100c6317866a80533c2c53885a4804710ec5cc4001800209ea006c2db1d6e0082005c017001e0442003c0191e95000e62e80018052341400180010062002c0038c5080170104018800d052602c426b40078062002c0188041001a008c0038427052602c427983e901ba41f2020c007096e008c001800d052616042008427087a17cc2358a9b02ae4552003c00700023134018c031096e109c0c580b48063001c00180310082015c60740418062003400380230846) (ReplayFast.packedGroup 6 0x39c20585eb01ae1624020817109c2037c07580e920421c7c3ac802b014201fc155839700863462015caa501ce12e425d802b0631010602080df800233ba020c047185a035c55280e7097a01040b985e50b1a17ac07590210e2e363c078840b0b1212a40748ca91a1a056c786832d031e3d3c05080e08083010409680de8083035c0238c2d154a039c25e84b9097600ac2f286970a8e0c6417b817d09d24964292818108aa3c540208ca481cf2a94015809a81b7496402140878132343401680d6806704fc019871680a7029c04c80db027e1c6c38987170f1e03a482a87050c3e024c1d88d051a1a34640198d17208e0fd467d8053239e10641ed83dd041e111c07384b10fb500ce01980930762021c20f8f9c80f3052406740598292064a017c5e501f900b6616802d01ba3412016c059027600b42658ca9095e00bc7e3807901d604fc38b8093037900b606d921f0059036e61680db00b300bc09e847701d604fc38b878f0e3e1424074813b03d2345467d9195204a345c20182ef027219fc682402f87d604ec67d402d81d6037409f871b0f0e00b409d8cfb1a2a0fac01791b500b23f1a06dc0eb01d20374654813f0e361e1c3898717012600b40da843b1a0a12bc097813b19f634540de83eb005e25e477b91b50bce3f1c292813708aa45fc06d41bd99f6345c20d8d14825f04bc67d83eb00f23f1a0dac14107d203ac07480dd07ea02467e3805924b2042c67d405981d603a47ad852520aa115409f871b0e26016467d407981e203ac0749055195204fc38d87870e261c5c3c78d8f09d616044da8d0519f612bc029897903de024403c407380c6034c039408b809a02fa02cc2df01b500fe02d8059014e031c0d4803f011601da06bc0a70352035a0d9c32505ba47247e541b1985a29f467741af81d230b20d6c201064e02fa0d5c43b07e1054e1b090df036a3e1a063c05b00b2029c063408b81160e14044406d80da054a05fc06d017d02f603680bc814301b4050408981122fa2045c08b17d1023e0478be8835310045f4414d829a2fa201ec03d17d1029e0538be8807f00fc5f4405980b22fa203ccf3500f1027e071809e810f176c04340e78aca06ba022c4270089039607380e4830f061c2c44003884e000a0d3c6e5164d02d605a8e26834b038c58f41a380b6428200ac01521c106862138500833f016c221408980b20222045c05901150676213850281db038c0764035884e00d20a5c0d30295066e0688eaa833303148a84195804a055c087417b811a0d0c0bd4193863e033a0c8c013205506267c3832a81cb005c072816c830f00d400141858aea2c1a064c0010191051e2ba809a812b053c0a380688087010c1ec4051812a1312001c051000502ce05980028303078c001409b8136000a003c0070005027e04f800282ff0b3c0014095812a000a05cc0b9000500360068002815f02bc0014097812e38620bec5bd000505ee7a5800282f306640014177861e000a0bac1e1000505b61dd800282d339fc00141659ce6000a01cc0390005058e16b800282c33b0c001415d88be000a0acceb50005055e04b86f282ab153c0014151833a000a0a4c37d0005051604b8da28287025c1e741419626000a09ecfd5000504ee92d800282731aac0014127824e000a099d1fd000504c68ff8002825f410c001412b9f82000a091c1450005047e6d28002823739640014117a336000a088ce6d0005043e87d800281fb1dd400140fb82d2000a07ac7ff0005031e06380028197032c001406380c6000a030c0610005038e21b800281bf025c63a40d9851e000a069c285000503461468002819f025c1d640c9812e34da062c2890005030604b822c817f025c11840bd812e08aa053c0d30005016602c80028143025c117409d8192000a03bc0c5000501ce6c3800280df068c001406b8342000a032c0bd0005012e05f8002806f03040014027819e000a00ac431000500260328002800b025c2f94001800600145f48001021e033c616400587fa037a000c0150a4a012c0718005028603ac0748e6f0e3e1c6c2848027001201dc000806f190231ec0398f0901e9009e00180eb01d20014737871f0a120fec0e985d7002a1494013858f0ac6026c09a84c10a7e334a013c0e31a2900060718d1501d60844074800503a6175c0a180150a4a39ac06c8dcd0e3e14243ac859321f2400400040058006025c07183fb004e005429283bd085604442eb8037000a029c6648ce519c2092404e871f0a12163c2b28ce706260a34035924f1951001601b81110bae038c02580150a4a03a40508e6f0e3e14243ac800501b23c2406880f50422373400090f881eb012c08b40d1802a149402580e30222175c01b80a1000a036426580e901ea03f466b400186e200246c4813b03620e6c3a88000800b03a4737871f0e8a1d646408d0f19aa05e42558211001236246e690f9000a04ec09c81b106e203ec383909d0ef6142c1cd40a1800603a401b81110bae038c02583fb004e10ac0688c811a0e343c66a924f08d2084465481731d823a5c050800f031e1c7c1d780ca81a303a401b81110bae012c00a85251cd6036438f87590236335c64182110012362487c8dcd027604e40d8837101a1046e04b8003002a149407481110bae39ac38f85090b2619b43ac806d006e08bc21580fd00fe))) (q (q (ReplayFast.packedGroup 6 0xbfc4f981bb010608e202cc05b0d76008401e4041807203ac2bd8003014e0ae40b2925909fa010a01cc05b0d76010401c80e101a215ec35d8003001a029c07e8043087600cc262807101620ca40ae8069024a02dc0a540398d76000c020800d014e1adc02180eb24b21aec0018041001a1adc01e80a7008610ec019807101620ca401c80590c560a9400240598006029c35d8041001a00f421d8043006601c423880b08083016c35d82f905e6031402c805d00d2010202bc1b704a6043a020c003014e10ec35d8041026603ac062800500ae37ac06d40698056016c02e80ed098a192430286010c0613240bc855c80bb03842c440598d7601a407e805d07ea0162034ce09072a03d42bb405d85e61aec324860305f203f42ad813300b3015c01ec03d01e5015e06282f305f2016c35d80970036032a02ac175010a032a00dc003014e03ac00086bb132e1fa42af87d10c4e3e2492c805300aa10ec00d805915c62bd402b8add077e355200dcae915e22b845738adb15960efc00d405980561aec4cb86270fa21b041568ae513aa2bda02acaff15fa1b0457540538006029c0758027000217746698d5518a23cd46af404185e60be4228855a807f01c424a80b0807b175c24c80fe8073189c324403380662df40738b7e806700cc5cd86cf174d00ce361805c8043041c01a86b2801b0c8c06740038042000c120800d02d230b2010c00301d203aa006c0cd01d630b411b8002800f141c2304003804200cc01e80eb00a6016c35d800306b60524012805906860d7404582591f0e002c003812302a6476492c899508e5001e35d8039005626d495140038042003401980530d76001c001836709ea125c24e8114800f1aec003803980b60152010c0530d761fa41aa836300b61aec02a8112801b003412c8052801b00ac019805300b61aec006808b004200e4072803f024e126c00384450c4a0d9c1b185a10b920464007816c807f1114019805b007a003435d808b004200e40728053000200fc61680070056175c336862506ce0d8c2d085c901f2413465581210186328a01cc03300a6001c040836706c6068424684950229008635d800d006600f40298003004200e4040803f008201a424a806f033901a60398f86808300ac000802d200a27244b880711339008602d8020801b016c35d804100420104019805300b61aec006835b029200941aa8f870016129427f8076801b00cc02080eb088a175c6c2812b00b601cc03c84a509fe01dc04e8017001e0064137839300d200340c4902b041a05c48668c2c80f3053c04a811f0139000e02d8003010d0106029804106ba13d2020c033007a014c02d86bb082a044c0a4802500b23e1c0208472807b06a401e40338066016c35d8021015e0224029805b0d76044c03c80590642023c12980c0811f06a404740c1811202bc02d86bb0226016403f8472808301c40208972815f1aec02d808b0112001c35d805b00660082045c32300f100ce015808900a6096402d86bb006603ec08084ed130601e419184de811300ac02982590d760d741b3808901f604044be89830d9e1b844c589870072069a044c02b00b6082c35d805306ba021c0cf85a100ea0d9c268802b038d000e1a886590005021e86183e10139001e00389c313821b044de4007800e27ac36d89dc800f1b0c36789da8007001c001404d805605c413e403d829a00f4044403f809a0c9c045803f0181014e029805b0d760156010805b030e1abc0cf82bd0b9613f404e403980b6487c0c34007800e046a019c0af0057037404380330d7600ac02d85888057021c01986bb0056001402a803901a60d741a38f1d0d29034e02a8141007204dc0cf80330d7600940948157026203ac08180dd01ae4684027929f0106034a09bc0330d76186c3e884e8807305041f4813100aa00e40758103000200cc1f880f3092e18942728ec51ec614940d8405581ba021c01986bb0056062c0c1805502ae0d6c94f800501a703ac02d8033033e034c097c1af0cf5034e01986bb0646065419780190195015602a80eb020600cc09c80d301e704dc07f86db0d9e2f02069c05b09c22a7a02ac05b01ba021c01986bb0056182430584b908c601548e9835f03060d941b380d3025e114c00e810f01e6113400280eb020600cc06b82a124b22bfc3678ad2825f00cc09c83f10922050201cc0dd010e04bc30584b908c613940c1805b01a6158423f8038827b2bfc57586cf0b1504e604380330d7600ac002412f81ba021c01986bb005604bc02d867501a6001404382810abd04de07f8b8d0d822e2a097c4130a3e15fc34391d2825b1f9c5af4103810e00cc01580ac81cf1b045bd40ad8bbe17746b9408781ae038c01986bb0af605fc07080ad05de021c076811d035a010c0b2807e815b131425c80b9037e1a1a029c9ab13661b1c36786c1135e268c30d89b08067000467780ad1a3200ac0758c2d099600cc3e3904707d2014c68a40338056345406b80eb185a04fc38b8093005a0ec46868d170aca00cc20f873f23260fac2548ca919f6026c23582231d3903260648a91187a090c69540ad804e02b2069c2fd05ea0be4069810281c3117470480f4810f055c0bd929f00320562019c033010d0106075805900f20c8c1aa835d12d625bc4b68971042247b2015c58d008e30b455285e50bae) (ReplayFast.packedGroup 6 0xacc03e810123ba481a011c02b02e2009c00b800f00ca059c4b3401380560034003800906a20d8c0b88003004e001407186bb0d1600cc05c80d101fa007400c801307fe015408c804c801b00ac003800906c61aec0018171004e001407185e5006202e48ee9198801300ac0018027000a038c00386bb0012179401180310c6200340cd40098056000c0138005000e1aec012868b0066066c19b80fd069a0ffc004402580a20012011c02b01c6001c35d85e50cd5003619b8009805605c408091dd0171001600180a701d601fc0128007000a00340118035006e00ec01e80090d3a345a01ecaff0b422b22004c003004e30b40008cd119da00246e68cf904de065a01dc003004e06ba01bc0250bae0502012c00d0046000c21d80eb24b200941fa8052804b04f400340058056000c013800100b6008c00386bb000a00941f4866b0c4a06ac1ae867b0192334c0758db90486313a012c6bb000a00cc0068023007600dc099855b004a0fc201bc02b0d7600140008007248e00da01dc02b0d76016c00386250cd500e60158003004e06340808a46806f03ac02992590a5e2bca01ac003004e00b406f40338056001c35d85f68047001c35d8659071e49247468022803f00ac1b183670b420a6c0a0801f0201008e0158003000e1aec7138def05f60bcc088802701d6003c00b865924921e4405a800d00460d8c1b380330d16069c1ff811900da040414d843b094d00ce349859b026a1832011c6bb000e37bc17c8e2702220bec1798019021d0036050801a8013017c8e740078d7600240128007063e055c00d8057017900260008cef0046000c0538027185a002407580e91cde1c5c3cc871f0eb2024c02d8007041a00b40858cf9001a047419381ad01da33fc2ee80ef01460a9c67e818f04de06640a8400d8006029c0138007005a016c35d800c804700ac00180a7001203ac0138001000e083461680e919ee042c67540098006029c02d80070d760024011811d004205d408380b3020900862c481110041008e0d68180801b041c005c2f905e602fa003c003014e001c005800d004600cc58086e115dd00ce36a86db15d9008e0058ad515ae1b4c568400d800e002c082811d00061aec02d843b001a00d40758023013600e40ef804513e60bcc088847d006600dc253806d00761654002403b8c720b9492c40378c6618dc7c4925880673d5c00240238016001c08e81050d76000c0068035249610ec02d84fd09f2032c252849f001e0064030806300460084179806d021a04241c7836a804700ac07580010d5e179417f8f8724b20c6c3f281ea801b1aec02d805c800f00ac0058003001a006c013802301d600dc01981630a0a001c2459259136a115c1ad8357031a43242499088806700cc8a78022806f1aec1c4805b001a00da019c0eb0006003400d843b001600cc02d86bb071200de01b80208047000c006801b00161aec01d91c101d6008c21d80338066001a011c185004500ee006803680470034011803782b200640bd402381d602b435d8005004500ce019803d00e200dc01d8a270da6289201dc6c10d8e288a01bc01b0422084c35d8157064200ec0a282b700da0e0c078803f0d821b1c55f8b4716c62ddc14a82d10cae00dc596403f8036084401f8b670fce2f0a01fc01b0422084c3698b4916ca2de456082950c3a0b4c32980d5006f1d6c1ad876f06f210d2019c01b0422084c001843b0d76055c288848900e202a4190803b028a0adc1c1816b052a00dc019812d177100de5db87e716b900ce35e864d16b62c745b9861d05a60d6c3ad8a8b0ede0de2011c01b00161aec8e0804f0006009c92c8253025d006e0538002801b000c02580c70d76025c19083170016006c01980710046010435d8387000600dc01f86d70d821b4c5df8085001900fe35d8097062e000c0258043168e00fc5de4043872e1b745b080ab1c36019a020c387000600dc35d843b007a021401c403d807a1b043698ba4807b2e8c3638ba680471aec04b8317064200cc03880030096008c5cd8b41087600fc5d940238d76025c18b8321006601c4001804b007a2cfc011803f853a03aa01ec6bb012e0c5c190803300e2000c35e86d1007a0294269403d8da21aec04b8317064200cc1808387000600dc025808500722d6459e830503e62c6c1ad8343042a2dc407b810706ee448427f875b0fee2eb201cc6bb057900ce001804b0066286c4fd8a0114320c1435e86d113ea287403d8a1680670e1c001803700961aec0198a230dba1b1c5108a27010a0af2019c0030dae1b043698a1f13fa2894501807b060a27da00dc6bb070e002c0038085000600dc006c09b0af60082005c00300b61aec01c813b001600941918143001a025c1978383019603d400d400b807204ec000805b0006010401e857b01a205640308063001610ec2f282b90066383435790c702c21514323869a801700ac01e804102b20064046806101ea03442bd8003007203ac02d817702c20ca418e8337069e0a6c0058154807b010401c805b0d7600fc01e838f008612440ff80211cae492474881108087050401fc0410072000c02d86bb087607fc019802124920e3c088801902be0012019c003014e010c019803f0a09010601c8003014e016c35d804b00de01ac0208059087607fc0108043006601c40588329092a)) (q (ReplayFast.packedGroup 4 0x1aec006841709e2001c2ce800b07e10036015800504d2002400580070d26011c35d84e7001a079c18183652332291a006c00504d2002400580070d261aec2738003028e029c342800d046606e40078a75003a01240fd81b3017d003e8c68038801b000c0a38413000a09a42d3843b000e1a4c35d84e70012002c00a8a75218200e2005c003014e016c00386bb1c4e37bc010800b05823a9a004c00504d2001c34986850d761794262856f1b6a12fc04f4005801a0014017802b0d7600040039247001203ac00d80a124b2003c1b3852f147d003e0038005002600ac0068009000a001c35d819b0cbe0d4c03a8a46801b001407580d10012001400d80070142003c006801386ba0d1c0cd400f800a1aec00380e303be015400c80b8801b0a6c1b38353033500260158003004e0004002801b01c6001c35d817100120d741a8800d002613142b78023089200a4012803100aa03ac00b800f00ca02840b3801e806300ac002800700120d4400680130002131401184490ade00a434986850c1a00942d181710d76430c2e68117240e41b400e8190804b00ac0b88003004e166402591391369008e015800d000a004c00480070b461a4c2b7835106c6000c0138023004a16640d280d9233205c405d4025805613140b880e3000e1aec02a90c30b9a) (ReplayFast.packedGroup 3 0x1019a30b2000c00119de035c00183e907ea00ac07580e90121000e015800301ae03ac074906f0e2e026401683b1012600146828d0d1a3237040d18d14800b000c68c90471a2d000e00282530056002400280070d76000c318800c800700ac007800b0012001400380030d76403c842821f036e059403a81ed0022004c01c90af23460cdc209804b02dd004e00386bb1c4e04446f7400f8056002400280070d7618b4006c21f0d31002e00480330d76001c002835906ba016c000800b0ee6403c0f382af0195002e0018007068e0d74002804b1d09002600280070a1a00240028269000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24362 : (runProg 6 (evenMask 217) (s24362,get4 s24362 0) p24362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h80 h85 h94 h102 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6333 u16 16) u52 52) u80 80) u116 116)
  have u89 := (R (R (R (R Z6334 u16 16) u52 52) u80 80) u116 116)
  have u59 := (R (R (R (R Z6335 u16 16) u52 52) u80 80) u116 116)
  have u123 := (R (R (R (R Z6336 u16 16) u52 52) u80 80) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z971 91),(R Z4984 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z6844 u52 52) u116 116),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u121 Z2931 121)⟩,⟨⟨Z185,Z4204,Z185,Z185⟩,⟨(R u85 Z1177 85),Z5159,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2200 108),(R (R Z7199 u16 16) u80 80),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u94 Z3188 94)⟩,⟨⟨Z485,Z4532,Z485,Z485⟩,⟨Z1394,Z5415,Z1394,Z1394⟩,⟨(R Z2429 u112 112),(R (R Z7460 u16 16) u80 80),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3317⟩,⟨⟨Z706,(R Z4759 u8 8),Z706,Z706⟩,⟨(R u27 Z1572 27),(R Z5734 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2753,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3976 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1021,Z5052,Z1021,Z1021⟩,⟨(R u37 Z1973 37),(R (R Z6917 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z272 u38 38),Z4300,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1212,Z5192,Z1212,Z1212⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z7287 u52 52) u116 116),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R Z3233 u59 59)⟩,⟨⟨(R u27 Z531 27),(R Z4596 u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),(R Z5493 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2529 121),Z7506,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3380⟩,⟨⟨Z768,(R Z4801 u8 8),Z768,Z768⟩,⟨(R (R Z1632 u16 16) u30 30),Z5785,(R (R Z1632 u16 16) u30 30),(R (R Z1632 u16 16) u30 30)⟩,Z2794,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4048 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5084,Z1095,Z1095⟩,⟨(R u104 (R Z2060 u102 102) 104),(R (R Z7005 u52 52) u116 116),(R u104 (R Z2060 u102 102) 104),(R u104 (R Z2060 u102 102) 104)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z335,Z4380,Z335,Z335⟩,⟨Z1243,Z5311,Z1243,Z1243⟩,⟨(R u101 Z2316 101),(R (R Z7388 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3267⟩,⟨⟨(R Z589 u44 44),(R Z4660 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1527 94),(R Z5570 u112 112),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2588 u116 116),(R (R Z7678 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3489⟩,⟨⟨Z883,(R Z4857 u8 8),Z883,Z883⟩,⟨(R Z1734 u38 38),Z5871,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2833,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4128,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,Z5115,Z1133,Z1133⟩,⟨(R Z2143 u44 44),(R (R Z7159 u52 52) u116 116),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z415 1),Z4464,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1351 94),(R Z5383 u112 112),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2365,(R (R Z7429 u16 16) u80 80),Z2365,Z2365⟩,Z3283⟩,⟨⟨Z648,Z4724,Z648,Z648⟩,⟨(R u94 Z1543 94),Z5648,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R Z2646 u123 123),(R (R Z7833 u52 52) u116 116),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3568⟩,⟨⟨Z925,(R Z4891 u8 8),Z925,Z925⟩,⟨Z1791,(R (R Z6781 u16 16) u80 80),Z1791,Z1791⟩,(R (R Z2884 u40 40) u52 52),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3876,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z4997,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),(R (R Z6870 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z189,(R Z4228 u112 112),Z189,Z189⟩,⟨(R u85 Z1188 85),(R Z5174 u112 112),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2222 u123 123),Z7205,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3196⟩,⟨⟨Z498,Z4548,Z498,Z498⟩,⟨(R u27 Z1398 27),Z5471,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2433 u112 112),(R (R Z7477 u16 16) u80 80),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3337⟩,⟨⟨(R u94 Z716 94),(R Z4766 u8 8),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1586 91),Z5747,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2768,Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3992 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,Z5057,Z1032,Z1032⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6937 u16 16) u80 80),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z4320,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R Z1225 u8 8),Z5216,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2276,(R (R (R (R Z7303 u16 16) u52 52) u80 80) u116 116),Z2276,Z2276⟩,Z3240⟩,⟨⟨(R u91 Z548 91),Z4612,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),Z5504,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2548,(R (R Z7527 u52 52) u116 116),Z2548,Z2548⟩,Z3388⟩,⟨⟨(R Z773 u80 80),(R Z4805 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u94 Z1645 94),(R Z5796 u112 112),(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R Z2803 u102 102),Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4076,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5092,Z1114,Z1114⟩,⟨(R u121 Z2096 121),Z7025,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R Z350 u69 69),(R Z4396 u112 112),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1247,Z5326,Z1247,Z1247⟩,⟨Z2325,(R (R Z7399 u16 16) u80 80),Z2325,Z2325⟩,Z3271⟩,⟨⟨(R u108 Z600 108),Z4676,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1531 94),Z5585,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2592,Z7754,Z2592,Z2592⟩,Z3509⟩,⟨⟨Z896,(R Z4866 u8 8),Z896,Z896⟩,⟨(R Z1759 u102 102),Z6721,(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2840,Z3780⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1139 94),(R Z5131 u112 112),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u108 Z2154 108),Z7178,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z441 65),Z4480,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1363 27),(R Z5398 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z7444 u16 16) u80 80),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3294⟩,⟨⟨(R Z666 u69 69),(R Z4733 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1548 94),Z5671,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u37 Z2708 37),(R (R Z7838 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3575⟩,⟨⟨Z932,(R Z4902 u8 8),Z932,Z932⟩,⟨Z1818,(R (R (R (R Z6789 u16 16) u52 52) u80 80) u116 116),Z1818,Z1818⟩,(R u104 Z2895 104),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z5010,Z1001,Z1001⟩,⟨(R u101 Z1899 101),(R (R Z6878 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z193,Z4256,Z193,Z193⟩,⟨Z1199,Z5179,Z1199,Z1199⟩,⟨(R u108 Z2257 108),(R (R Z7234 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u94 Z3200 94)⟩,⟨⟨Z506,(R Z4564 u112 112),Z506,Z506⟩,⟨(R u27 Z1402 27),Z5479,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R Z7481 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3352⟩,⟨⟨Z735,(R Z4778 u8 8),Z735,Z735⟩,⟨(R u91 Z1596 91),Z5751,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2777 u38 38),Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4008 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1040 u116 116),Z5074,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1997 101),Z6953,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z300,Z4340,Z300,Z300⟩,⟨Z1233,Z5253,Z1233,Z1233⟩,⟨(R u37 Z2290 37),(R (R Z7339 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u91 Z557 91),Z4628,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1470 u25 25) u30 30),Z5508,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R Z2565 u52 52),Z7558,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3433⟩,⟨⟨(R u1 Z833 1),(R Z4811 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5847 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2811,Z3743⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4092,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1125 85),Z5096,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2109 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3111 57)⟩,⟨⟨Z385,Z4424,Z385,Z385⟩,⟨(R (R Z1328 u25 25) u30 30),(R Z5366 u112 112),(R (R Z1328 u25 25) u30 30),(R (R Z1328 u25 25) u30 30)⟩,⟨Z2341,(R (R Z7406 u16 16) u80 80),Z2341,Z2341⟩,Z3275⟩,⟨⟨(R u108 Z611 108),Z4692,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1535 94),Z5593,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R (R Z2618 u52 52) u59 59),Z7760,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3540⟩,⟨⟨Z905,(R Z4874 u8 8),Z905,Z905⟩,⟨(R Z1763 u102 102),Z6743,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2855,Z3789⟩⟩,⟨⟨⟨Z161,Z4160,Z161,Z161⟩,⟨Z1154,Z5136,Z1154,Z1154⟩,⟨(R u108 Z2158 108),Z7185,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3172⟩,⟨⟨Z459,Z4496,Z459,Z459⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5402 u112 112),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2392,(R (R Z7450 u16 16) u80 80),Z2392,Z2392⟩,Z3301⟩,⟨⟨Z671,(R Z4749 u8 8),Z671,Z671⟩,⟨(R u27 Z1558 27),(R Z5689 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2732 101),(R (R Z7845 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3591⟩,⟨⟨Z936,Z4925,Z936,Z936⟩,⟨(R u108 Z1846 108),Z6800,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u104 Z2905 104),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1013 u52 52),(R Z5039 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1969 37),Z6905,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z247,Z4276,Z247,Z247⟩,⟨Z1205,Z5188,Z1205,Z1205⟩,⟨(R u108 Z2264 108),(R (R Z7279 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3205⟩,⟨⟨Z510,Z4580,Z510,Z510⟩,⟨(R u91 Z1422 91),(R Z5488 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2516 121),(R (R (R (R Z7485 u16 16) u52 52) u80 80) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3373⟩,⟨⟨Z761,(R Z4793 u8 8),Z761,Z761⟩,⟨(R Z1628 u30 30),(R Z5771 u112 112),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2784,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5079,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 Z2047 104),Z6995,(R u104 Z2047 104),(R u104 Z2047 104)⟩,Z2998⟩,⟨⟨(R Z324 u8 8),Z4356,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1239,(R Z5295 u112 112),Z1239,Z1239⟩,⟨(R u101 Z2307 101),Z7359,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3263 u123 123)⟩,⟨⟨Z567,Z4644,Z567,Z567⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5529,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2584,(R (R Z7656 u52 52) u116 116),Z2584,Z2584⟩,Z3443⟩,⟨⟨(R u65 Z866 65),(R Z4846 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5851 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2825,Z3750⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4108,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5101,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨Z2134,(R (R Z7072 u16 16) u80 80),Z2134,Z2134⟩,(R u121 Z3132 121)⟩,⟨⟨(R u104 Z395 104),(R Z4444 u112 112),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u94 Z1344 94),Z5372,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2350 u38 38),(R (R Z7410 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3279⟩,⟨⟨Z640,Z4708,Z640,Z640⟩,⟨(R u94 Z1539 94),(R Z5634 u112 112),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7783 u52 52) u116 116),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3550⟩,⟨⟨Z918,(R (R Z4886 u8 8) u112 112),Z918,Z918⟩,⟨Z1775,(R (R Z6760 u52 52) u116 116),Z1775,Z1775⟩,Z2861,Z3814⟩⟩,⟨⟨⟨Z176,Z4176,Z176,Z176⟩,⟨Z1167,Z5144,Z1167,Z1167⟩,⟨Z2181,(R (R Z7193 u16 16) u80 80),Z2181,Z2181⟩,(R Z3182 u30 30)⟩,⟨⟨Z472,Z4516,Z472,Z472⟩,⟨(R u91 Z1387 91),Z5410,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,(R (R Z7456 u16 16) u80 80),Z2420,Z2420⟩,(R Z3311 u112 112)⟩,⟨⟨Z689,(R Z4754 u8 8),Z689,Z689⟩,⟨(R u27 Z1565 27),Z5706,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2740 101),Z3615⟩,⟨⟨(R u27 Z954 27),Z4967,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1853 108),Z6823,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2923 57),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z973 91),Z4988,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),Z6845,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z186,Z4216,Z186,Z186⟩,⟨(R u85 Z1178 85),Z5161,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2201 108),(R (R Z7200 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3192⟩,⟨⟨Z488,Z4536,Z488,Z488⟩,⟨(R u27 Z1395 27),Z5416,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2430 u112 112),(R (R Z7474 u16 16) u80 80),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3321⟩,⟨⟨(R u94 Z707 94),(R (R Z4761 u8 8) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1580 91),(R Z5735 u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2758,Z3632⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3980 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1026,Z5054,Z1026,Z1026⟩,⟨(R u37 Z1974 37),(R (R Z6928 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2956 57)⟩,⟨⟨Z285,Z4304,Z285,Z285⟩,⟨Z1214,Z5193,Z1214,Z1214⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z7293 u16 16) u80 80),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R Z3234 u59 59)⟩,⟨⟨(R u91 Z541 91),Z4600,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),Z5496,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2537,Z7522,Z2537,Z2537⟩,Z3382⟩,⟨⟨Z770,(R Z4802 u8 8),Z770,Z770⟩,⟨(R u94 Z1634 94),Z5786,(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2797,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4052,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,Z5086,Z1107,Z1107⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u112 112),Z7006,(R (R u104 (R Z2061 u102 102) 104) u112 112),(R (R u104 (R Z2061 u102 102) 104) u112 112)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R Z347 u69 69),Z4384,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1244,Z5321,Z1244,Z1244⟩,⟨(R u101 Z2317 101),Z7389,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3268⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4664 u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u94 Z1528 94),(R Z5571 u112 112),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2589 u116 116),(R (R Z7682 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3491⟩,⟨⟨Z885,(R Z4858 u8 8),Z885,Z885⟩,⟨(R Z1735 u38 38),Z5872,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2834,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1135 94),Z5123,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u108 Z2144 108),(R (R Z7163 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z417 1),Z4468,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u94 Z1352 94),Z5388,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R (R Z2376 u102 102) u112 112),(R (R (R (R Z7430 u16 16) u52 52) u80 80) u116 116),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,Z3284⟩,⟨⟨Z654,Z4728,Z654,Z654⟩,⟨(R u94 Z1544 94),Z5650,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2700,Z7834,Z2700,Z2700⟩,Z3569⟩,⟨⟨Z929,(R Z4892 u8 8),Z929,Z929⟩,⟨Z1812,(R (R Z6783 u16 16) u80 80),Z1812,Z1812⟩,Z2887,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z985,Z4999,Z985,Z985⟩,⟨(R u101 Z1895 101),Z6871,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z190,Z4232,Z190,Z190⟩,⟨(R u85 Z1189 85),(R Z5175 u112 112),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2251 108),Z7212,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u94 Z3197 94)⟩,⟨⟨Z499,Z4552,Z499,Z499⟩,⟨(R u27 Z1399 27),Z5472,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2438,(R (R Z7478 u16 16) u80 80),Z2438,Z2438⟩,Z3339⟩,⟨⟨(R u94 Z717 94),(R Z4767 u8 8),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1590 91),Z5748,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2771,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3996 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1036,Z5061,Z1036,Z1036⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6940 u16 16) u80 80),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4328,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1227 u8 8),Z5221,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2278 37),(R (R Z7304 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3245⟩,⟨⟨(R u91 Z550 91),Z4616,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,Z5505,Z1446,Z1446⟩,⟨Z2558,Z7528,Z2558,Z2558⟩,Z3390⟩,⟨⟨(R Z774 u80 80),(R (R Z4806 u8 8) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u94 Z1647 94),Z5805,(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R Z2804 u102 102),Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4080,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1122 85),Z5093,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2100 121),Z7026,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3105⟩,⟨⟨(R Z352 u69 69),Z4400,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1248,(R Z5333 u112 112),Z1248,Z1248⟩,⟨Z2329,(R (R Z7401 u16 16) u80 80),Z2329,Z2329⟩,Z3272⟩,⟨⟨Z605,Z4680,Z605,Z605⟩,⟨(R u94 Z1532 94),Z5589,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2593 u116 116),(R (R Z7755 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3510⟩,⟨⟨Z898,(R Z4867 u8 8),Z898,Z898⟩,⟨(R Z1760 u102 102),Z6725,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2841,Z3784⟩⟩,⟨⟨⟨Z139,Z4148,Z139,Z139⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨(R u108 Z2155 108),Z7179,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3155⟩,⟨⟨(R u65 Z447 65),Z4484,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1364 27),(R Z5399 u112 112),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2382,(R (R Z7447 u16 16) u80 80),Z2382,Z2382⟩,Z3295⟩,⟨⟨(R Z668 u69 69),(R Z4735 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1549 94),Z5674,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u37 Z2712 37),(R (R Z7839 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3577⟩,⟨⟨Z933,(R Z4903 u8 8),Z933,Z933⟩,⟨Z1822,(R (R Z6790 u16 16) u80 80),Z1822,Z1822⟩,(R u104 Z2899 104),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,Z5011,Z1006,Z1006⟩,⟨(R u101 Z1901 101),(R (R Z6879 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4264,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,Z5181,Z1201,Z1201⟩,⟨(R u108 Z2258 108),(R (R Z7253 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u94 Z3202 94)⟩,⟨⟨Z507,Z4568,Z507,Z507⟩,⟨(R u27 Z1403 27),(R Z5481 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R Z7482 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3353⟩,⟨⟨Z738,(R Z4781 u8 8),Z738,Z738⟩,⟨(R u91 Z1597 91),Z5752,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2779 u38 38),Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4016 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1041 u116 116),Z5075,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1998 101),(R (R Z6955 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z317,(R Z4344 u112 112),Z317,Z317⟩,⟨Z1234,Z5255,Z1234,Z1234⟩,⟨(R u37 Z2291 37),Z7356,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u91 Z558 91),Z4632,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5509,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2573,(R (R Z7563 u52 52) u116 116),Z2573,Z2573⟩,Z3437⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R Z4812 u8 8),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5848 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2813,Z3745⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4096 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z5098,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨Z2112,(R (R Z7033 u52 52) u116 116),Z2112,Z2112⟩,(R u57 Z3112 57)⟩,⟨⟨(R u104 Z386 104),Z4428,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R Z1329 u25 25) u30 30),Z5369,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨Z2342,(R (R (R (R Z7407 u16 16) u52 52) u80 80) u116 116),Z2342,Z2342⟩,Z3276⟩,⟨⟨(R Z612 u80 80),Z4696,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u94 Z1536 94),Z5595,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2632,(R (R Z7763 u52 52) u116 116),Z2632,Z2632⟩,Z3545⟩,⟨⟨Z906,(R (R Z4876 u8 8) u112 112),Z906,Z906⟩,⟨Z1765,(R (R Z6749 u16 16) u80 80),Z1765,Z1765⟩,Z2856,Z3810⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4164 u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1156,Z5138,Z1156,Z1156⟩,⟨(R u108 Z2159 108),(R (R Z7188 u16 16) u80 80),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3175⟩,⟨⟨Z462,Z4500,Z462,Z462⟩,⟨(R u91 Z1379 91),Z5404,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,(R (R Z7451 u16 16) u80 80),Z2398,Z2398⟩,Z3303⟩,⟨⟨Z676,(R Z4750 u8 8),Z676,Z676⟩,⟨(R u27 Z1559 27),(R Z5690 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2734 101),(R (R Z7849 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3596⟩,⟨⟨(R u27 Z941 27),Z4940,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1848,Z6801,Z1848,Z1848⟩,(R Z2907 u116 116),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3926,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1014 u52 52),(R Z5040 u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1970 37),Z6911,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4280,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1206,Z5189,Z1206,Z1206⟩,⟨(R u108 Z2265 108),Z7282,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3211⟩,⟨⟨Z511,Z4584,Z511,Z511⟩,⟨(R u91 Z1423 91),(R Z5490 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2519 121),(R (R Z7486 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3375⟩,⟨⟨Z763,(R Z4796 u8 8),Z763,Z763⟩,⟨(R (R Z1629 u16 16) u30 30),(R Z5772 u112 112),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,Z2788,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4032 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5080,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 Z2056 104),(R (R Z6997 u52 52) u116 116),(R u104 Z2056 104),(R u104 Z2056 104)⟩,Z3052⟩,⟨⟨Z326,Z4360,Z326,Z326⟩,⟨Z1240,(R Z5296 u112 112),Z1240,Z1240⟩,⟨(R u101 Z2310 101),(R (R Z7366 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3264⟩,⟨⟨Z579,Z4648,Z579,Z579⟩,⟨(R u94 Z1483 94),Z5550,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2585,Z7673,Z2585,Z2585⟩,Z3446⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4847 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5852 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2827,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5103,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨Z2135,(R (R Z7076 u16 16) u80 80),Z2135,Z2135⟩,(R u121 Z3136 121)⟩,⟨⟨(R u104 Z398 104),Z4448,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u94 Z1345 94),(R Z5375 u112 112),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R Z2351 u38 38),(R (R Z7424 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3280⟩,⟨⟨Z643,Z4712,Z643,Z643⟩,⟨(R u94 Z1540 94),(R Z5635 u112 112),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7787 u52 52) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3563⟩,⟨⟨Z920,(R (R Z4887 u8 8) u112 112),Z920,Z920⟩,⟨Z1787,(R (R Z6764 u16 16) u80 80),Z1787,Z1787⟩,Z2863,Z3816⟩⟩,⟨⟨⟨Z178,Z4180,Z178,Z178⟩,⟨(R Z1174 u21 21),Z5145,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7196 u16 16) u80 80),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R Z3183 u30 30)⟩,⟨⟨Z475,Z4520,Z475,Z475⟩,⟨(R u91 Z1388 91),Z5412,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,(R (R (R (R Z7457 u16 16) u52 52) u80 80) u116 116),Z2421,Z2421⟩,(R Z3313 u112 112)⟩,⟨⟨(R u94 Z703 94),(R Z4756 u8 8),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u27 Z1566 27),(R Z5710 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3616⟩,⟨⟨(R u91 Z964 91),(R Z4972 u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z6825 u52 52) u116 116),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u57 Z2924 57),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z977 91),Z4993,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),(R (R Z6852 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z187,Z4220,Z187,Z187⟩,⟨(R u85 Z1186 85),Z5168,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2203 108),(R (R Z7201 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u94 Z3193 94)⟩,⟨⟨Z491,Z4540,Z491,Z491⟩,⟨(R u27 Z1396 27),Z5417,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2431 u112 112),(R (R (R (R Z7475 u16 16) u52 52) u80 80) u116 116),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3322⟩,⟨⟨(R u94 Z714 94),(R Z4764 u8 8),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1584 91),(R Z5736 u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2764,Z3633⟩⟩,⟨⟨⟨Z35,(R Z3984 u8 8),Z35,Z35⟩,⟨Z1027,Z5055,Z1027,Z1027⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6934 u16 16) u80 80),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z2973 121)⟩,⟨⟨Z287,Z4308,Z287,Z287⟩,⟨Z1219,Z5214,Z1219,Z1219⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z7298 u16 16) u80 80),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,(R Z3236 u59 59)⟩,⟨⟨(R u91 Z544 91),Z4604,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),Z5497,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2541,Z7525,Z2541,Z2541⟩,Z3384⟩,⟨⟨(R Z771 u80 80),(R Z4803 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u94 Z1636 94),Z5787,(R u94 Z1636 94),(R u94 Z1636 94)⟩,(R Z2800 u102 102),Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z5087,Z1108,Z1108⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u112 112),(R (R Z7023 u52 52) u116 116),(R (R u104 (R Z2063 u102 102) 104) u112 112),(R (R u104 (R Z2063 u102 102) 104) u112 112)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z348 u69 69),Z4388,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1245,Z5323,Z1245,Z1245⟩,⟨(R u101 Z2320 101),(R (R Z7392 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3269⟩,⟨⟨Z593,(R Z4668 u112 112),Z593,Z593⟩,⟨(R u94 Z1529 94),Z5582,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2590 u116 116),(R (R Z7683 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3495⟩,⟨⟨Z892,(R (R Z4861 u8 8) u112 112),Z892,Z892⟩,⟨Z1736,Z6715,Z1736,Z1736⟩,Z2837,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1136 94),Z5126,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u108 Z2145 108),(R (R Z7173 u16 16) u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z434 65),Z4472,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5389,Z1353,Z1353⟩,⟨(R (R Z2377 u102 102) u112 112),(R (R Z7431 u16 16) u80 80),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,Z3291⟩,⟨⟨Z660,Z4731,Z660,Z660⟩,⟨(R u94 Z1545 94),Z5651,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u37 Z2703 37),Z7836,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3570⟩,⟨⟨Z930,(R Z4899 u8 8),Z930,Z930⟩,⟨Z1813,(R (R Z6784 u16 16) u80 80),Z1813,Z1813⟩,(R u104 Z2888 104),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,Z5000,Z989,Z989⟩,⟨(R u101 Z1896 101),(R (R Z6874 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z191,Z4251,Z191,Z191⟩,⟨(R u85 Z1190 85),(R Z5176 u112 112),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2252 108),Z7228,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3198⟩,⟨⟨Z501,Z4556,Z501,Z501⟩,⟨(R u27 Z1400 27),(R Z5474 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2456 u40 40) u44 44),(R (R (R (R Z7479 u16 16) u52 52) u80 80) u116 116),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,Z3341⟩,⟨⟨(R Z719 u80 80),(R Z4776 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1591 91),Z5749,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2774 u38 38),Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4000 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1037 u116 116),Z5067,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1995 101),(R (R (R (R Z6942 u16 16) u52 52) u80 80) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z4332,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1229,Z5235,Z1229,Z1229⟩,⟨(R u37 Z2281 37),Z7311,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3251⟩,⟨⟨(R u91 Z554 91),Z4620,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨Z2560,Z7552,Z2560,Z2560⟩,Z3417⟩,⟨⟨(R Z775 u80 80),(R Z4807 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1657 u80 80),(R Z5819 u112 112),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2805 u102 102),Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5094,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u121 Z2102 121),(R (R Z7027 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3106 57)⟩,⟨⟨Z382,Z4412,Z382,Z382⟩,⟨Z1253,Z5338,Z1253,Z1253⟩,⟨Z2332,(R (R Z7402 u16 16) u80 80),Z2332,Z2332⟩,Z3273⟩,⟨⟨(R u108 Z606 108),Z4684,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u94 Z1533 94),Z5590,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2594,Z7756,Z2594,Z2594⟩,Z3512⟩,⟨⟨Z901,(R (R Z4869 u8 8) u112 112),Z901,Z901⟩,⟨(R Z1761 u102 102),(R (R Z6727 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2850,Z3786⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,⟨(R u94 Z1141 94),Z5134,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u108 Z2156 108),Z7183,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3158⟩,⟨⟨(R u65 Z450 65),(R Z4488 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1371 27),(R Z5400 u112 112),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2388,(R (R Z7448 u16 16) u80 80),Z2388,Z2388⟩,Z3297⟩,⟨⟨(R Z669 u69 69),(R Z4738 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1552 94),Z5675,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u37 Z2714 37),(R (R Z7843 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3579⟩,⟨⟨Z934,Z4905,Z934,Z934⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R Z6791 u16 16) u80 80),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,Z2900,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1010,Z5020,Z1010,Z1010⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6895,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4268,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1202,Z5182,Z1202,Z1202⟩,⟨(R u108 Z2259 108),Z7254,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u94 Z3203 94)⟩,⟨⟨Z508,Z4572,Z508,Z508⟩,⟨(R u27 Z1404 27),Z5482,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2488,(R (R (R (R Z7483 u16 16) u52 52) u80 80) u116 116),Z2488,Z2488⟩,Z3359⟩,⟨⟨Z739,(R Z4782 u8 8),Z739,Z739⟩,⟨(R u91 Z1598 91),Z5760,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2780,Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1070 85),Z5076,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1999 101),Z6976,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z322 u8 8),Z4348,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1235,Z5256,Z1235,Z1235⟩,⟨(R u37 Z2296 37),Z7357,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3260 u123 123)⟩,⟨⟨Z560,Z4636,Z560,Z560⟩,⟨(R u94 Z1476 94),Z5523,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2574,Z7646,Z2574,Z2574⟩,Z3439⟩,⟨⟨(R u65 Z859 65),(R (R Z4842 u8 8) u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5849 u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2819,Z3746⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4100,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1127 85),Z5099,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2117,(R (R Z7038 u16 16) u80 80),Z2117,Z2117⟩,(R u57 Z3117 57)⟩,⟨⟨(R u104 Z389 104),Z4432,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R (R Z1330 u25 25) u30 30),Z5370,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2345,(R (R Z7408 u16 16) u80 80),Z2345,Z2345⟩,Z3277⟩,⟨⟨Z618,Z4700,Z618,Z618⟩,⟨(R u94 Z1537 94),Z5596,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2633,(R (R Z7764 u52 52) u116 116),Z2633,Z2633⟩,Z3546⟩,⟨⟨Z909,(R Z4882 u8 8),Z909,Z909⟩,⟨Z1771,Z6754,Z1771,Z1771⟩,Z2858,Z3811⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4168,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1157,(R Z5141 u112 112),Z1157,Z1157⟩,⟨Z2168,(R (R Z7190 u16 16) u80 80),Z2168,Z2168⟩,(R Z3180 u30 30)⟩,⟨⟨Z463,Z4504,Z463,Z463⟩,⟨(R u91 Z1380 91),Z5406,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,(R (R Z7452 u16 16) u80 80),Z2401,Z2401⟩,Z3305⟩,⟨⟨Z678,(R Z4752 u8 8),Z678,Z678⟩,⟨(R u27 Z1560 27),Z5699,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3613⟩,⟨⟨(R u27 Z945 27),(R Z4959 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6819,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u57 Z2915 57),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1016,(R Z5041 u112 112),Z1016,Z1016⟩,⟨(R u37 Z1971 37),(R (R Z6913 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4288 u112 112),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1208,Z5190,Z1208,Z1208⟩,⟨(R u108 Z2269 108),(R (R Z7283 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3219⟩,⟨⟨(R u27 Z518 27),Z4588,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),(R Z5491 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2523 121),(R (R Z7487 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3376⟩,⟨⟨Z764,(R Z4797 u8 8),Z764,Z764⟩,⟨(R (R Z1630 u16 16) u30 30),(R Z5773 u112 112),(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,Z2790,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4040 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5081 u112 112),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u112 112),Z6998,(R (R u104 (R Z2058 u102 102) 104) u112 112),(R (R u104 (R Z2058 u102 102) 104) u112 112)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨Z331,Z4364,Z331,Z331⟩,⟨Z1241,(R Z5297 u112 112),Z1241,Z1241⟩,⟨(R u101 Z2311 101),Z7383,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3265⟩,⟨⟨(R Z586 u16 16),(R Z4652 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u85 Z1487 85),(R Z5568 u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2586,(R (R Z7674 u52 52) u116 116),Z2586,Z2586⟩,Z3463⟩,⟨⟨(R u65 Z872 65),(R (R Z4852 u8 8) u112 112),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1712,Z5869,Z1712,Z1712⟩,Z2829,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1131 85),Z5104,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2138 u44 44),(R (R (R (R Z7078 u16 16) u52 52) u80 80) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z400 u80 80),Z4456,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1347,Z5380,Z1347,Z1347⟩,⟨(R Z2353 u38 38),(R (R Z7425 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3281⟩,⟨⟨Z644,Z4716,Z644,Z644⟩,⟨(R u94 Z1541 94),(R Z5636 u112 112),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7791 u52 52) u116 116),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3564⟩,⟨⟨Z922,(R (R Z4888 u8 8) u112 112),Z922,Z922⟩,⟨Z1788,Z6767,Z1788,Z1788⟩,Z2868,Z3817⟩⟩,⟨⟨⟨Z182,Z4184,Z182,Z182⟩,⟨(R u85 Z1175 85),Z5147,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2197 108),(R (R Z7197 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3184 u30 30)⟩,⟨⟨Z478,Z4524,Z478,Z478⟩,⟨(R u91 Z1390 91),Z5413,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2424,(R (R Z7458 u16 16) u80 80),Z2424,Z2424⟩,(R Z3314 u112 112)⟩,⟨⟨Z704,(R Z4757 u8 8),Z704,Z704⟩,⟨(R u27 Z1570 27),Z5715,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3617⟩,⟨⟨(R u91 Z967 91),Z4976,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1857 104),Z6827,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 Z2926 57),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),(R Z4995 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6869,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2939 121)⟩,⟨⟨Z188,Z4224,Z188,Z188⟩,⟨(R u85 Z1187 85),(R Z5172 u112 112),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2205 108),Z7203,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u94 Z3194 94)⟩,⟨⟨Z497,Z4544,Z497,Z497⟩,⟨(R u27 Z1397 27),Z5448,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2432 u112 112),(R (R Z7476 u16 16) u80 80),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3327⟩,⟨⟨Z715,(R Z4765 u8 8),Z715,Z715⟩,⟨(R u91 Z1585 91),(R Z5737 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2766,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3988 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,Z5056,Z1029,Z1029⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6936 u16 16) u80 80),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z294 u69 69),Z4312,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1224 u8 8),(R Z5215 u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z7301 u16 16) u80 80),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3239⟩,⟨⟨(R u91 Z546 91),Z4608,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),Z5503,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2547,Z7526,Z2547,Z2547⟩,Z3385⟩,⟨⟨(R Z772 u80 80),(R Z4804 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u94 Z1643 94),Z5788,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R Z2802 u102 102),Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4072,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1111,Z5090,Z1111,Z1111⟩,⟨(R u57 Z2067 57),Z7024,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z349 u69 69),Z4392,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1246,Z5325,Z1246,Z1246⟩,⟨(R u101 Z2322 101),(R (R Z7394 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3270⟩,⟨⟨(R u108 Z595 108),(R Z4672 u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 Z1530 94),Z5584,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2591 u116 116),(R (R Z7684 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3508⟩,⟨⟨Z894,(R Z4865 u8 8),Z894,Z894⟩,⟨(R Z1737 u38 38),(R (R Z6716 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2839,Z3776⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1137,Z5129,Z1137,Z1137⟩,⟨(R u108 Z2147 108),Z7174,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z437 65),Z4476,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1357 u89 89),(R Z5397 u112 112),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2379 u102 102) u112 112),(R (R Z7432 u16 16) u80 80),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,Z3292⟩,⟨⟨(R Z665 u69 69),Z4732,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1546 94),Z5652,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u37 Z2706 37),(R (R Z7837 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3572⟩,⟨⟨Z931,(R Z4901 u8 8),Z931,Z931⟩,⟨Z1814,(R (R Z6787 u16 16) u80 80),Z1814,Z1814⟩,(R u104 Z2893 104),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,(R Z5005 u112 112),Z995,Z995⟩,⟨(R u101 Z1898 101),Z6876,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2946⟩,⟨⟨Z192,Z4252,Z192,Z192⟩,⟨Z1194,(R Z5177 u112 112),Z1194,Z1194⟩,⟨(R u108 Z2253 108),Z7229,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u94 Z3199 94)⟩,⟨⟨Z504,Z4560,Z504,Z504⟩,⟨(R u27 Z1401 27),Z5475,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7480 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3351⟩,⟨⟨Z724,(R (R Z4777 u8 8) u112 112),Z724,Z724⟩,⟨(R u91 Z1592 91),Z5750,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2776 u38 38),Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4004 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1038 u116 116),Z5073,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1996 101),(R (R Z6943 u16 16) u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4336,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1232,(R Z5251 u112 112),Z1232,Z1232⟩,⟨(R u37 Z2285 37),Z7315,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3257⟩,⟨⟨(R u91 Z555 91),(R Z4624 u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),Z5507,(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,⟨(R Z2563 u52 52),Z7554,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3432⟩,⟨⟨Z830,(R Z4810 u8 8),Z830,Z830⟩,⟨Z1659,(R Z5841 u112 112),Z1659,Z1659⟩,Z2806,Z3742⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,⟨(R u85 Z1124 85),(R Z5095 u112 112),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2106 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u104 Z383 104),Z4416,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1307,Z5340,Z1307,Z1307⟩,⟨Z2336,(R (R Z7405 u16 16) u80 80),Z2336,Z2336⟩,Z3274⟩,⟨⟨(R u108 Z607 108),Z4688,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1534 94),(R Z5591 u112 112),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R (R Z2616 u52 52) u59 59),Z7758,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3539⟩,⟨⟨Z904,(R Z4870 u8 8),Z904,Z904⟩,⟨Z1762,Z6729,Z1762,Z1762⟩,Z2853,Z3787⟩⟩,⟨⟨⟨Z150,Z4156,Z150,Z150⟩,⟨Z1148,Z5135,Z1148,Z1148⟩,⟨(R u108 Z2157 108),(R (R Z7184 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3166⟩,⟨⟨(R Z455 u89 89),Z4492,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1374 27),(R Z5401 u112 112),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2389,(R (R (R (R Z7449 u16 16) u52 52) u80 80) u116 116),Z2389,Z2389⟩,Z3299⟩,⟨⟨(R Z670 u69 69),(R Z4748 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1554 27),Z5684,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2729 101),(R (R Z7844 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3589⟩,⟨⟨Z935,Z4909,Z935,Z935⟩,⟨(R u104 Z1845 104),(R (R Z6792 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u104 Z2901 104),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1011 u52 52),(R Z5038 u112 112),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1958,(R (R Z6902 u16 16) u80 80),Z1958,Z1958⟩,(R u57 Z2950 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4272,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1203,Z5187,Z1203,Z1203⟩,⟨(R u108 Z2263 108),(R (R Z7261 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u94 Z3204 94)⟩,⟨⟨Z509,Z4576,Z509,Z509⟩,⟨(R u91 Z1421 91),Z5487,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2490 57),(R (R (R (R Z7484 u16 16) u52 52) u80 80) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3372⟩,⟨⟨(R Z747 u16 16),(R Z4783 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,Z5767,Z1606,Z1606⟩,Z2781,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4024 u8 8) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5077,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z2000 101),(R (R Z6978 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z323 u8 8),Z4352,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1236,Z5276,Z1236,Z1236⟩,⟨(R u101 Z2304 101),(R (R Z7358 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3262 u123 123)⟩,⟨⟨Z565,Z4640,Z565,Z565⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5526,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2577,(R (R Z7648 u52 52) u116 116),Z2577,Z2577⟩,Z3441⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4843 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5850 u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2824,Z3747⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1128 85),Z5100,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2126,(R (R Z7049 u52 52) u116 116),Z2126,Z2126⟩,(R u57 Z3118 57)⟩,⟨⟨(R u104 Z392 104),Z4436,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1331 u25 25),Z5371,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2348,(R (R Z7409 u16 16) u80 80),Z2348,Z2348⟩,Z3278⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨(R u94 Z1538 94),Z5616,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2639,(R (R Z7765 u52 52) u116 116),Z2639,Z2639⟩,Z3547⟩,⟨⟨Z913,(R (R Z4883 u8 8) u112 112),Z913,Z913⟩,⟨Z1773,Z6759,Z1773,Z1773⟩,Z2859,Z3813⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4172,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1158,Z5142,Z1158,Z1158⟩,⟨Z2170,(R (R Z7192 u16 16) u80 80),Z2170,Z2170⟩,(R Z3181 u30 30)⟩,⟨⟨Z471,Z4508,Z471,Z471⟩,⟨(R u91 Z1381 91),Z5407,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2406,(R (R Z7455 u16 16) u80 80),Z2406,Z2406⟩,Z3308⟩,⟨⟨Z680,(R Z4753 u8 8),Z680,Z680⟩,⟨(R u27 Z1564 27),Z5705,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2738 101),Z3614⟩,⟨⟨(R u27 Z951 27),Z4963,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u104 Z1851 104),Z6820,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 Z2917 57),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,Z5051,Z1018,Z1018⟩,⟨(R u37 Z1972 37),Z6916,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4292,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1210,Z5191,Z1210,Z1210⟩,⟨(R (R u108 Z2270 108) u112 112),Z7284,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,(R Z3232 u59 59)⟩,⟨⟨(R u27 Z522 27),Z4592,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),(R Z5492 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2525 121),(R (R Z7488 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3378⟩,⟨⟨Z765,(R Z4798 u8 8),Z765,Z765⟩,⟨(R Z1631 u16 16),Z5778,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2792,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4044 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5082,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R u104 (R Z2059 u102 102) 104) u112 112),Z7003,(R (R u104 (R Z2059 u102 102) 104) u112 112),(R (R u104 (R Z2059 u102 102) 104) u112 112)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z334,Z4372,Z334,Z334⟩,⟨Z1242,Z5310,Z1242,Z1242⟩,⟨(R u101 Z2313 101),(R (R Z7384 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3266⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4656 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u85 Z1493 85),(R Z5569 u112 112),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2587,Z7675,Z2587,Z2587⟩,Z3483⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4856 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1726,Z5870,Z1726,Z1726⟩,Z2830,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4120,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1132 94),Z5111,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R Z2140 u44 44),(R (R Z7114 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z411 1),Z4460,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1350 94),Z5381,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R Z2354 u38 38),(R (R Z7428 u16 16) u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3282⟩,⟨⟨Z647,Z4720,Z647,Z647⟩,⟨(R u94 Z1542 94),(R Z5637 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7792 u52 52) u116 116),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3566⟩,⟨⟨Z924,(R Z4890 u8 8),Z924,Z924⟩,⟨Z1789,(R (R Z6779 u16 16) u80 80),Z1789,Z1789⟩,Z2874,Z3820⟩⟩,⟨⟨⟨Z184,Z4188,Z184,Z184⟩,⟨(R u85 Z1176 85),Z5156,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2198 108),(R (R (R (R Z7198 u16 16) u52 52) u80 80) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3187⟩,⟨⟨Z484,(R Z4528 u112 112),Z484,Z484⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5414,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2427,(R (R Z7459 u16 16) u80 80),Z2427,Z2427⟩,(R Z3316 u112 112)⟩,⟨⟨(R u94 Z705 94),(R Z4758 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1571 27),Z5716,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3619⟩,⟨⟨(R u91 Z970 91),Z4979,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1859 108),Z6843,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24362 ok24362)
