import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s31319 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506487) (lf 155655) (lf 155655)) (node (lf 26941055082509) (lf 1008911878976176192) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794187) (lf 127557308932176) (lf 1794187) (lf 1794187)) (node (lf 68727060930667) (lf 15571075166) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3309935) (lf 1138699) (lf 1138699)) (node (lf 105564995961000) (lf 1144037459110920203) (lf 105564995961000) (lf 105564995961000)) (node (lf 51132995510293) (lf 8117450174931155845132) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 8707800059272789360708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838725143) (lf 954870333855924252) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751532957909018) (lf 9371954890327439704108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 8707745986390446866446) (lf 1810525) (lf 1810525)) (lf 16980599005)) (node (node (lf 2885984291) (lf 1135001673426501676) (lf 2885984291) (lf 2885984291)) (node (lf 581699) (lf 10335182874) (lf 581699) (lf 581699)) (node (lf 13134604257418382426148) (lf 891797393312661530) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162371))) (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 26941189349391) (lf 1008916277022687304) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906513101) (lf 7231790286609372577804) (lf 15906513101) (lf 15906513101)) (node (lf 1067481769849749676) (lf 8707655926492527198244) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16443154597) (lf 1135033563021803622) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 1044957168736649228) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1044956073788407888) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253525) (lf 878300893987373086) (lf 1253525) (lf 1253525)) (node (lf 16980123829) (lf 9298276011418640646208) (lf 16980123829) (lf 16980123829)) (node (lf 8265136760400524181660) (lf 84672327663636) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358985967)) (node (node (lf 8412526040113757855906) (lf 95666840666158) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630687899719) (lf 16577511494) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229124) (lf 129753378816036) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211535))) (node (node (node (lf 1220741) (lf 3490133) (lf 1220741) (lf 1220741)) (node (lf 131404458745999) (lf 1008922877850550356) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449862223) (lf 96766418878476) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 127556502716458) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 149538950479886) (lf 878297595049787416) (lf 149538950479886) (lf 149538950479886)) (node (lf 1466519) (lf 711654510547943452) (lf 1466519) (lf 1466519)) (node (lf 16711868617) (lf 96766553096206) (lf 16711868617) (lf 16711868617)) (lf 13872528070710259515448)) (node (node (lf 1286173) (lf 878297596123529256) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 16577036300) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862815) (lf 140747421515796) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841345)) (node (node (lf 8486285992611741450374) (lf 1026927929504596020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 17181335680) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394310) (lf 120958090969136) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277083))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 3288703017) (lf 117660831318102) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 8707601870102859120652) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132323012656) (lf 8117504237917893689392) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 83418980732527781374738436) (lf 1135014318682636312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825541145) (lf 1144001175227334686) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 882783596853936142) (lf 1794139) (lf 1794139)) (lf 8523833403)) (node (node (lf 1302559) (lf 878297596391964716) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1112518859728715788) (lf 17114325151) (lf 17114325151)) (node (lf 15101305041) (lf 1044956069761875988) (lf 15101305041) (lf 15101305041)) (lf 70926084087873)) (node (node (lf 15637749925) (lf 1008913531397734458) (lf 15637749925) (lf 15637749925)) (node (lf 745551) (lf 135805524607018) (lf 745551) (lf 745551)) (node (lf 1117020816129425576) (lf 122059079008326) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260715)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 11879686309) (lf 1035933476740448320) (lf 11879686309) (lf 11879686309)) (node (lf 5436448837) (lf 1071971072536854608) (lf 5436448837) (lf 5436448837)) (node (lf 62129722662957) (lf 15839592556) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 1482931) (lf 1035953271707844708) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 1044943974596919308) (lf 14832804051) (lf 14832804051)) (node (lf 8121131093) (lf 1044957172494745668) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546515) (lf 1026906486276390940) (lf 10671546515) (lf 10671546515)) (node (lf 12953542837) (lf 9298276000423524368428) (lf 12953542837) (lf 12953542837)) (node (lf 53332555767837) (lf 8781541969884674048014) (lf 53332555767837) (lf 53332555767837)) (lf 141304224653533)) (node (node (lf 1351717) (lf 878300895061114926) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 882803943590625306) (lf 1859779) (lf 1859779)) (node (lf 128108474425509) (lf 8707655920994969059354) (lf 128108474425509) (lf 128108474425509)) (lf 3326211))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 109958679560203) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758931085) (lf 1044916486805815308) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 8707745998485074772004) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3441021) (lf 5301985295) (lf 5301985295)) (node (lf 466983) (lf 136352529055856) (lf 466983) (lf 466983)) (node (lf 14967038163) (lf 5682263785514463297550) (lf 14967038163) (lf 14967038163)) (node (lf 16443547829) (lf 1071984268622544976) (lf 16443547829) (lf 16443547829))) (node (node (lf 32437673631771) (lf 954870333990141982) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148121757) (lf 1117015860944175200) (lf 12148121757) (lf 12148121757)) (node (lf 53332690034775) (lf 8781343814799604269076) (lf 53332690034775) (lf 53332690034775)) (lf 141304358887615)) (node (node (lf 8412526040113757855876) (lf 1135014320159031342) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489772093634) (lf 14765416540) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9003074085041038983332) (lf 13153894442) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490065))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731410574) (lf 116557561593940) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14966989007) (lf 120955675049996) (lf 14966989007) (lf 14966989007)) (node (lf 70926084202605) (lf 999913472794427434) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10403094675) (lf 878307490654584856) (lf 10403094675) (lf 10403094675)) (node (lf 1368215) (lf 8412490002516081475612) (lf 1368215) (lf 1368215)) (node (lf 16711950549) (lf 120955809267726) (lf 16711950549) (lf 16711950549)) (lf 17249018101)) (node (node (lf 51129237020685) (lf 954870334661230632) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341791) (lf 806241099718197260) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 1044925283435839508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023743073)) (node (node (lf 1333096278779019300) (lf 107214464221236) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14027399365) (lf 891811143516471332) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 130853695766576) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3457381) (lf 13355901063) (lf 13355901063)) (node (lf 4362477609) (lf 1135024766928781398) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322191048) (lf 936825693676060684) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 111830139851395718072385586) (lf 8781587024572645507120) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525670547) (lf 774704907143184412) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622761) (lf 783720900679024684) (lf 12416622761) (lf 12416622761)) (node (lf 8255168603) (lf 1071934784022069262) (lf 8255168603) (lf 8255168603)) (lf 17114816731)) (node (node (lf 105014032031887) (lf 900827139401121836) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806492703664705568816) (lf 12013649934) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1153045214564942032) (lf 10335109146) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304358969569)) (node (node (lf 15637881001) (lf 102263910432826) (lf 15637881001) (lf 15637881001)) (node (lf 1695949) (lf 936847140595564592) (lf 1695949) (lf 1695949)) (node (lf 1117020815994978472) (lf 140750776959046) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3440943)))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 15906250925) (lf 1116998270033264704) (lf 15906250925) (lf 15906250925)) (node (lf 6241755205) (lf 78074720927756) (lf 6241755205) (lf 6241755205)) (node (lf 110016824881924623630630956) (lf 140753327095916) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1117018065000661092) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 1044949472155140108) (lf 14832804037) (lf 14832804037)) (node (lf 8389566517) (lf 8781713136357328388164) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 107212853608476) (lf 1253401) (lf 1253401)) (node (lf 12550840493) (lf 9371954894725486215220) (lf 12550840493) (lf 12550840493)) (node (lf 105180088500219139439820828) (lf 1044956069359222798) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16980549869)) (node (node (lf 55528894341157) (lf 954858787842981934) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 16577232932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134706081112293) (lf 11006197796) (lf 134706081112293) (lf 134706081112293)) (lf 3383707))) (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 1117002671837872200) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 693631311247785996) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 8781587017975575740452) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927837190347636870) (lf 3408255) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93696104730989123072213014) (lf 139651063988336) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9076798001593970114710) (lf 8707529813608332689422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974951) (lf 1071986469256413292) (lf 974951) (lf 974951))) (node (node (lf 85232590957988797898440714) (lf 1035935127282958366) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 864793395117523100) (lf 9372063005305799114848) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 52232909938719) (lf 107762072190996) (lf 52232909938719) (lf 52232909938719)) (lf 9445881521099734106302)) (node (node (lf 6912598055) (lf 878307492533633076) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 1900723) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012120989734) (lf 14898937898) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3244381) (lf 13221798021) (lf 13221798021)) (node (lf 26941189365801) (lf 1135023663659057236) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 130851279847436) (lf 16040714439) (lf 16040714439)) (node (lf 70926084202545) (lf 130857453862954) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7748434236364146507923) (lf 1008913529116033048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 783712104586002460) (lf 1515577) (lf 1515577)) (node (lf 16711852185) (lf 130851414065166) (lf 16711852185) (lf 16711852185)) (lf 17249018041)) (node (node (lf 10537361549) (lf 1026927928699289640) (lf 10537361549) (lf 10537361549)) (node (lf 12953575599) (lf 891811141905858572) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329693) (lf 8707655917696434176020) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590881)) (node (node (lf 11879653543) (lf 1135014320561684532) (lf 11879653543) (lf 11879653543)) (node (lf 1646789) (lf 107764152565802) (lf 1646789) (lf 1646789)) (node (lf 136904835915977) (lf 120959433146436) (lf 136904835915977) (lf 136904835915977)) (lf 3375401))) (node (node (node (lf 13490266245) (lf 3457383) (lf 13490266245) (lf 13490266245)) (node (lf 97318524526761) (lf 1035951072684589152) (lf 97318524526761) (lf 97318524526761)) (node (lf 123159329734856) (lf 1152998479011069964) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007219) (lf 8781713125362212110384) (lf 2007219) (lf 2007219))) (node (node (lf 7822122132367603810436) (lf 810733704162213916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 9150449846254446313516) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 8191147080333092323342) (lf 14832853203) (lf 14832853203)) (lf 70926889492573)) (node (node (lf 122608365592719) (lf 1026915282369413164) (lf 122608365592719) (lf 122608365592719)) (node (lf 1441222253865271344) (lf 1112496869630050318) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 15369789603) (lf 114359544709146) (lf 15369789603) (lf 15369789603)) (lf 141304224555201)) (node (node (lf 90068884532266470469812234) (lf 1135014320964337722) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1679499) (lf 891820490371940420) (lf 1679499) (lf 1679499)) (node (lf 8255299691) (lf 129756331606096) (lf 8255299691) (lf 8255299691)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 1144019867797536832) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241755149) (lf 9445372553860781031436) (lf 6241755149) (lf 6241755149)) (node (lf 110016824881924623227781164) (lf 936838887815594020) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 774704907278172292) (lf 3473785) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11363716797751741530132) (lf 1144039662764933220) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14295802005) (lf 8191345237617185357836) (lf 14295802005) (lf 14295802005)) (node (lf 16980582645) (lf 1044957172628963398) (lf 16980582645) (lf 16980582645))) (node (node (lf 153935386189846) (lf 1135014318951071772) (lf 153935386189846) (lf 153935386189846)) (node (lf 16980074669) (lf 9371954901322555981888) (lf 16980074669) (lf 16980074669)) (node (lf 123709890928797) (lf 1071984264193359886) (lf 123709890928797) (lf 123709890928797)) (lf 2089087)) (node (node (lf 99517413531813) (lf 1026916381881040942) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 16577331248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 114360215797796) (lf 128108474179749) (lf 128108474179749)) (lf 3260685))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155279) (lf 1144024269602144328) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465167) (lf 8781343810401557757964) (lf 5436465167) (lf 5436465167)) (node (lf 110621361578709332299202606) (lf 882802288551657514) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435940877) (lf 125353654517827) (lf 5435940877) (lf 5435940877)) (node (lf 1515671) (lf 1144050657881211000) (lf 1515671) (lf 1515671)) (node (lf 14430150809) (lf 6493947546356924235790) (lf 14430150809) (lf 14430150809)) (lf 2023655)) (node (node (lf 6862900449933387776138) (lf 1116999920575774750) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1135009372759752860) (lf 9372081032898448162936) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 105785658228184424664121374) (lf 122055723565076) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2105473)) (node (node (lf 15503532199) (lf 963877534721294388) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 15838666860) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777063) (lf 17180917802) (lf 131407277777063) (lf 131407277777063)) (lf 3490073))) (node (node (node (lf 4764852231) (lf 3162463) (lf 4764852231) (lf 4764852231)) (node (lf 4362477615) (lf 1008923973604081750) (lf 4362477615) (lf 4362477615)) (node (lf 16040714383) (lf 7231862344203410636812) (lf 16040714383) (lf 16040714383)) (node (lf 62129722499121) (lf 1044942877501194288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190542357) (lf 107212585173016) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 8486285987109820284958) (lf 8120639541) (lf 8120639541)) (node (lf 16711753881) (lf 7674584203072756809742) (lf 16711753881) (lf 16711753881)) (lf 8523849851)) (node (node (lf 121506572181645) (lf 1116999921246863400) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325087) (lf 1112510063635562508) (lf 12819325087) (lf 12819325087)) (node (lf 15101321437) (lf 1044942875622146068) (lf 15101321437) (lf 15101321437)) (lf 70926889394241)) (node (node (lf 11879653541) (lf 878307492936286266) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 135803645329450) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899561) (lf 130855037943876) (lf 136904835899561) (lf 136904835899561)) (lf 3522857))) (node (node (node (lf 109962438164612) (lf 3342701) (lf 109962438164612) (lf 109962438164612)) (node (lf 864788446912544936) (lf 1117015862219309152) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916691) (lf 8707655913298387664908) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 8707755023276515573828) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309060) (lf 864776899690758172) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622809) (lf 900814490990870572) (lf 16711622809) (lf 16711622809)) (node (lf 16846151899) (lf 7305793436785970806798) (lf 16846151899) (lf 16846151899)) (lf 141304224768237)) (node (node (lf 999903581552459918) (lf 94565516730412) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17248559281) (lf 882803943187972116) (lf 17248559281) (lf 17248559281)) (node (lf 55531981545509) (lf 129752707727386) (lf 55531981545509) (lf 55531981545509)) (lf 9482770506747171569856)) (node (node (lf 59926672416811) (lf 954868683447631936) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695883) (lf 1112519962998456388) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 15571058780) (lf 16846266603) (lf 16846266603)) (lf 3359031))))) (node (node (node (node (node (lf 286727) (lf 3359035) (lf 286727) (lf 286727)) (node (lf 59926672416805) (lf 1008913531800387648) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925259) (lf 135805256990800) (lf 1925259) (lf 1925259)) (node (lf 59930565189677) (lf 129757271130206) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 106507) (lf 3342703) (lf 106507) (lf 106507)) (node (lf 105564995944616) (lf 1144037459983581280) (lf 105564995944616) (lf 105564995944616)) (node (lf 12544308438262509879364) (lf 8191237151226128269324) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 8781587035567761784900) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 963856091493089308) (lf 10268893331) (lf 10268893331)) (node (lf 12819325083) (lf 1116987273641852972) (lf 12819325083) (lf 12819325083)) (node (lf 53332555817045) (lf 8781532962685419290638) (lf 53332555817045) (lf 53332555817045)) (lf 141304224719085)) (node (node (lf 11208532131) (lf 1135014320024813612) (lf 11208532131) (lf 11208532131)) (node (lf 1614019) (lf 12013748250) (lf 1614019) (lf 1614019)) (node (lf 13134604257418382180388) (lf 936833390257455130) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3227907))) (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 61026184060971) (lf 1008916280780783688) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027432077) (lf 7674512144379207122956) (lf 14027432077) (lf 14027432077)) (node (lf 1135037413930401964) (lf 8781442902787499622436) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 16443154581) (lf 1144040758518464614) (lf 16443154581) (lf 16443154581)) (node (lf 52232641372183) (lf 1062977064804384780) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549845) (lf 8781641085360360095824) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393365) (lf 864777999202385950) (lf 12416393365) (lf 12416393365)) (node (lf 12953428125) (lf 9372062987713613070400) (lf 12953428125) (lf 12953428125)) (node (lf 9298167940976811278492) (lf 7231817312605183361044) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358985951)) (node (node (lf 8412490009117514285188) (lf 107214061568046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768226848834) (lf 13960110160) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8707908163813707907236) (lf 130852890460196) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326223))) (node (node (node (lf 1351813) (lf 3539285) (lf 1351813) (lf 1351813)) (node (lf 855780697969049742) (lf 1026937272601968724) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989263) (lf 107761535320076) (lf 6375989263) (lf 6375989263)) (node (lf 1076488969238724782) (lf 1071964470836232234) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 810731505138958360) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 7084306414808068325404) (lf 1564839) (lf 1564839)) (node (lf 14430052505) (lf 107761669537806) (lf 14430052505) (lf 14430052505)) (lf 1693419988264583224)) (node (node (lf 15944730714125) (lf 878300894658461736) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592287) (lf 806234502648332300) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 7231862348601457147924) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808625)) (node (node (lf 1384489) (lf 1035926879670681652) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 17181892736) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 122057602613296) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293467))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 4362477613) (lf 1117010364661170262) (lf 4362477613) (lf 4362477613)) (node (lf 7584096337) (lf 9445471633052583362572) (lf 7584096337) (lf 7584096337)) (node (lf 13577380161132188794928) (lf 8191291214212866113584) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 83418980840614172431630340) (lf 1143997877564981272) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639529) (lf 900812291967615016) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 936826793187688462) (lf 6376104027) (lf 6376104027)) (lf 17114833147)) (node (node (lf 52228882915343) (lf 878300894926897196) (lf 52228882915343) (lf 52228882915343)) (node (lf 9371810785588751483038) (lf 1071955127001006092) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17248821469) (lf 8707854076080038838292) (lf 17248821469) (lf 17248821469)) (lf 141304359002361)) (node (node (lf 12416589993) (lf 1026922978950807610) (lf 12416589993) (lf 12416589993)) (node (lf 647179) (lf 135805658841130) (lf 647179) (lf 647179)) (node (lf 1049465172316979368) (lf 15570878534) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309867)))) (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 1035935129564659776) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241787981) (lf 1112519963803762768) (lf 6241787981) (lf 6241787981)) (node (lf 68727060930605) (lf 15973810286) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 1532083) (lf 125353654616164) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 8707754992490189996044) (lf 14295916741) (lf 14295916741)) (node (lf 8121131061) (lf 1062977068562481220) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642899) (lf 1026927927893983260) (lf 14429642899) (lf 14429642899)) (node (lf 12953542829) (lf 9372062976718496792620) (lf 12953542829) (lf 12953542829)) (node (lf 68725987057693) (lf 8117504219226196017166) (lf 68725987057693) (lf 68725987057693)) (lf 17249050861)) (node (node (lf 29140078370853) (lf 878304193596047406) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 1112496870435356698) (lf 1613893) (lf 1613893)) (node (lf 130307497681093) (lf 1044942876024799258) (lf 130307497681093) (lf 130307497681093)) (lf 3416479))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 34637770743823) (lf 109960491827272) (lf 34637770743823) (lf 34637770743823)) (node (lf 15906611405) (lf 8781316788803793485836) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574823) (lf 1044943976207532068) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044522893318) (lf 3539325) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 466967) (lf 138547794247792) (lf 466967) (lf 466967)) (node (lf 14430134471) (lf 81373390077966) (lf 14430134471) (lf 14430134471)) (node (lf 16443416757) (lf 8781713142954398154832) (lf 16443416757) (lf 16443416757))) (node (node (lf 50031738724379) (lf 1008893187278503966) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980025517) (lf 1135030259722092640) (lf 16980025517) (lf 16980025517)) (node (lf 69825498701915) (lf 90169885884436) (lf 69825498701915) (lf 69825498701915)) (lf 141304358756543)) (node (node (lf 1368103) (lf 1144009972192886830) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 16577691740) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 13288128554) (lf 1892455) (lf 1892455)) (lf 3227925))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715618958) (lf 116561319690324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730831) (lf 122055186694156) (lf 16040730831) (lf 16040730831)) (node (lf 62129856946257) (lf 127557308121130) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161191059) (lf 900803497686532120) (lf 14161191059) (lf 14161191059)) (node (lf 2023591) (lf 774704905331245084) (lf 2023591) (lf 2023591)) (node (lf 15101239449) (lf 122055320911886) (lf 15101239449) (lf 15101239449)) (lf 16712114409)) (node (node (lf 1279072873654468628) (lf 1008898684836642856) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8523341883) (lf 1112485874379390988) (lf 8523341883) (lf 8523341883)) (node (lf 9371950412022486253726) (lf 8707601874500905631764) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023743041)) (node (node (lf 1333096279248805926) (lf 1116991672963498036) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 128107132035269) (lf 936847139790258212) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835916005) (lf 140749300564016) (lf 136904835916005) (lf 136904835916005)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3506533) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446953) (lf 1144031962425442390) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912791199944) (lf 999876089398771724) (lf 114912791199944) (lf 114912791199944)) (node (lf 2023669) (lf 8707863098672456384560) (lf 2023669) (lf 2023669))) (node (node (lf 99516339658901) (lf 878296495806578716) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 7379508371979579588652) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 7231916388498450808846) (lf 6376087579) (lf 6376087579)) (lf 17114816699)) (node (node (lf 122606218076303) (lf 954870334929666092) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441222253865320504) (lf 16577052686) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 6913040483) (lf 96767358402586) (lf 6913040483) (lf 6913040483)) (lf 141304358969537)) (node (node (lf 8560118009301034123428) (lf 107214866874426) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679555) (lf 1112503468981616688) (lf 1679555) (lf 1679555)) (node (lf 1925227) (lf 120960238452816) (lf 1925227) (lf 1925227)) (lf 3457327)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 1116999922857476160) (lf 130304007577741) (lf 130304007577741)) (node (lf 7315497029) (lf 7231763265011608305676) (lf 7315497029) (lf 7315497029)) (node (lf 110016382146554406048989228) (lf 140753461313646) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3020136461) (lf 3408249) (lf 3020136461) (lf 3020136461)) (node (lf 31339638464533) (lf 1135032459752079460) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482325) (lf 8707800028486463782924) (lf 16443482325) (lf 16443482325)) (node (lf 7852564565) (lf 8191291226307494019142) (lf 7852564565) (lf 7852564565))) (node (node (lf 1261038683667218452) (lf 1116978478823964700) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12550840477) (lf 1008911877164236864) (lf 12550840477) (lf 12550840477)) (node (lf 105181121531399715726917660) (lf 8781641049076476379150) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 16980549853)) (node (node (lf 88255274378863047984037892) (lf 954870335063883822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 1466410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 96768029491236) (lf 130307766132933) (lf 130307766132933)) (lf 3178765))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122137102) (lf 1135017066589290568) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465223) (lf 6493947545257412608012) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567834702) (lf 1044956070835617828) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 927837191354310794) (lf 3441023) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1515699) (lf 1135043454868357240) (lf 1515699) (lf 1515699)) (node (lf 15101255893) (lf 8781316789903305113614) (lf 15101255893) (lf 15101255893)) (lf 974935)) (node (node (lf 87421711769747) (lf 86870747643934) (lf 87421711769747) (lf 87421711769747)) (node (lf 1135012671697354924) (lf 1135043453861691504) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 69825364418591) (lf 108861583835156) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099733975230)) (node (node (lf 11342766243) (lf 900818890849321012) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 2023656) (lf 1646665) (lf 1646665)) (node (lf 131407277777123) (lf 1900586) (lf 131407277777123) (lf 131407277777123)) (lf 3408153))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 3288719405) (lf 1135023667417153620) (lf 3288719405) (lf 3288719405)) (node (lf 13893165199) (lf 140746884644876) (lf 13893165199) (lf 13893165199)) (node (lf 62129856716849) (lf 1153051255569743914) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 1026904287253135384) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 864776897878818844) (lf 4362543157) (lf 4362543157)) (node (lf 16711950537) (lf 140747018862606) (lf 16711950537) (lf 16711950537)) (lf 16712016057)) (node (node (lf 121506572230797) (lf 92368305782824) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 936847138179645452) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329681) (lf 7305793440084505690132) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590849)) (node (node (lf 128104984289447) (lf 1144013270727770164) (lf 128104984289447) (lf 128104984289447)) (node (lf 15638012101) (lf 135802839924778) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915945) (lf 122058944790596) (lf 136904835915945) (lf 136904835915945)) (lf 3408169))) (node (node (node (lf 13490266265) (lf 3178861) (lf 13490266265) (lf 13490266265)) (node (lf 106114751783085) (lf 123152819290123) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 7231916387398939181068) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 8117459212916736180292) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957885309074) (lf 878300893853155356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711688377) (lf 9298023798844391161900) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 1044931880103051278) (lf 16846135515) (lf 16846135515)) (lf 14020102025499227619436)) (node (node (lf 855771350710796430) (lf 1026927928967725100) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575601) (lf 936847138313863182) (lf 12953575601) (lf 12953575601)) (node (lf 15504007331) (lf 120956614574106) (lf 15504007331) (lf 15504007331)) (lf 141303956119745)) (node (node (lf 1417261) (lf 1144021520219095098) (lf 1417261) (lf 1417261)) (node (lf 1695939) (lf 936856486645727300) (lf 1695939) (lf 1695939)) (node (lf 7449960491) (lf 130855843250256) (lf 7449960491) (lf 7449960491)) (lf 3473717)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 15906218125) (lf 1144021520621748288) (lf 15906218125) (lf 15906218125)) (node (lf 7315496973) (lf 5682263784414951669772) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590573) (lf 1062939679261016100) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918820095354028164) (lf 3506553) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568007182266614972436) (lf 126456924340326) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443416725) (lf 1044956069225005068) (lf 16443416725) (lf 16443416725)) (node (lf 16712114405) (lf 8781650087062056714310) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893333) (lf 1144000076588236828) (lf 10268893333) (lf 10268893333)) (node (lf 16980074653) (lf 1116998268758130752) (lf 16980074653) (lf 16980074653)) (node (lf 139103322218653) (lf 1153049057486176270) (lf 139103322218653) (lf 139103322218653)) (lf 70927023726687)) (node (node (lf 125905692598437) (lf 1026927929101942830) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 13154803780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134706081079493) (lf 120957285662756) (lf 134706081079493) (lf 134706081079493)) (lf 3293453))) (node (node (node (lf 4630683653) (lf 3293521) (lf 4630683653) (lf 4630683653)) (node (lf 131404458762415) (lf 963886877818667092) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989319) (lf 9445426597056309575692) (lf 6375989319) (lf 6375989319)) (node (lf 110621361574202983892762670) (lf 936845484885409834) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5436219407) (lf 878287699444989976) (lf 5436219407) (lf 5436219407)) (node (lf 2023609) (lf 1144052856904466556) (lf 2023609) (lf 2023609)) (node (lf 15101255881) (lf 9445426598155821203470) (lf 15101255881) (lf 15101255881)) (lf 2023639)) (node (node (lf 8043492070650799079562) (lf 1135014319085289502) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1135012671294636188) (lf 806222408020246540) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 105785658228184424395685918) (lf 15570468884) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023841401)) (node (node (lf 11745419427) (lf 1008905281906409524) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 16577822828) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 107763951239216) (lf 128108608413863) (lf 128108608413863)) (lf 3522841))) (node (node (node (lf 1171591) (lf 3211615) (lf 1171591) (lf 1171591)) (node (lf 62126769446959) (lf 1026938372113596502) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 7674584201973245181964) (lf 1712209) (lf 1712209)) (node (lf 70926083956785) (lf 8707746005082144538672) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 46732801155093) (lf 1116976279800709144) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543145) (lf 783713204097630238) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253227720) (lf 1044925283033186318) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8389615707)) (node (node (lf 14832345237) (lf 1134999474403246120) (lf 14832345237) (lf 14832345237)) (node (lf 17114325179) (lf 127555362455564) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212113) (lf 8707745989688981749780) (lf 123710025212113) (lf 123710025212113)) (lf 70926621089889)) (node (node (lf 128104984289445) (lf 954865384912748602) (lf 128104984289445) (lf 128104984289445)) (node (lf 1908937) (lf 15570722858) (lf 1908937) (lf 1908937)) (node (lf 128108474212521) (lf 140750642741316) (lf 128108474212521) (lf 128108474212521)) (lf 3162411))) (node (node (node (lf 900812294652477572) (lf 3162479) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 864788446912544936) (lf 1117015865977405536) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134419) (lf 8781442889593360089100) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 8781541999571487998020) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 878307490923020316) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9371846803936382615596) (lf 1531963) (lf 1531963)) (node (lf 14967070875) (lf 7674728318260832927758) (lf 14967070875) (lf 14967070875)) (lf 17249050875)) (node (node (lf 999903581552427150) (lf 107213927350316) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1153027620231119024) (lf 1112496870032703508) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930162274341) (lf 130852219371546) (lf 59930162274341) (lf 59930162274341)) (lf 1157564759124213952)) (node (node (lf 24741897609229) (lf 954870336271843392) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794243) (lf 990900781685899334) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 129757136912476) (lf 16040943843) (lf 16040943843)) (lf 3408183))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 59926672416781) (lf 1026926277485690944) (lf 59926672416781) (lf 59926672416781)) (node (lf 8634058124478226382986) (lf 1062963873282097232) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68726792478765) (lf 130856782774366) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 122891) (lf 3441009) (lf 122891) (lf 122891)) (node (lf 434227) (lf 1144037463741677664) (lf 434227) (lf 434227)) (node (lf 12544308438262509879316) (lf 1044942875085275148) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 1044956072983101508) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671562903) (lf 1008892087766876188) (lf 10671562903) (lf 10671562903)) (node (lf 16845856923) (lf 1135001672419770412) (lf 16845856923) (lf 16845856923)) (node (lf 68725718605853) (lf 7674737325460087685134) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719069)) (node (node (lf 15235063971) (lf 1144008872681259052) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 10335739930) (lf 1630403) (lf 1630403)) (node (lf 130307766132963) (lf 1153006175592464410) (lf 130307766132963) (lf 130307766132963)) (lf 3293443))) (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 61026184060943) (lf 1026930675532202056) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738501) (lf 8117234002149041668108) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 8117450188125295378468) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3154239495) (lf 3391869) (lf 3154239495) (lf 3154239495)) (node (lf 9002839869819446395028) (lf 1144040762276560998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 1071984264059142156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 8781650092559614853200) (lf 16980549813) (lf 16980549813))) (node (node (lf 1515673) (lf 878307491057238046) (lf 1515673) (lf 1515673)) (node (lf 16980123821) (lf 9372081002112122585152) (lf 16980123821) (lf 16980123821)) (node (lf 9298154428528259072156) (lf 8117261028144852451348) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358985919)) (node (node (lf 8412526037914533249156) (lf 1116988374428614702) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 16577593424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003056068993060733092) (lf 140748495257636) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408145))) (node (node (node (lf 1613957) (lf 3359063) (lf 1613957) (lf 1613957)) (node (lf 1071961176731410598) (lf 1035944471856726100) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731087) (lf 108861046964236) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696787118) (lf 999907975236206634) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1812111379) (lf 878304192119652376) (lf 1812111379) (lf 1812111379)) (node (lf 1564823) (lf 756690506821730332) (lf 1564823) (lf 1564823)) (node (lf 16711868569) (lf 108861181181966) (lf 16711868569) (lf 16711868569)) (lf 1693423836756623416)) (node (node (lf 51129237069845) (lf 864783496760524840) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523358271) (lf 98415686270988) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194702) (lf 7674584206371291693076) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023808609)) (node (node (lf 10920724719606218145828) (lf 1035935128759353396) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646791) (lf 882803944261713956) (lf 1646791) (lf 1646791)) (node (lf 9076843046387410583718) (lf 15570698288) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326235))) (node (node (node (lf 11208351879) (lf 3375461) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446957) (lf 1117010368419266646) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487368) (lf 792710503452721164) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1007733) (lf 1044949474571059248) (lf 1007733) (lf 1007733))) (node (node (lf 83418980840616371454885892) (lf 711654512359882780) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639513) (lf 9371954888128416448552) (lf 8120639513) (lf 8120639513)) (node (lf 6241869851) (lf 127552878624782) (lf 6241869851) (lf 6241869851)) (lf 16980598971)) (node (node (lf 87421577519247) (lf 864785695783780396) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 1112519959240359948) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 8781650059574266019860) (lf 141302345474257) (lf 141302345474257)) (lf 141304359002337)) (node (node (lf 128105521225897) (lf 1026927929907249210) (lf 128105521225897) (lf 128105521225897)) (node (lf 876635) (lf 882803945067020336) (lf 876635) (lf 876635)) (node (lf 9150634525732254580904) (lf 129755660517446) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326251)))) (node (node (node (node (lf 548899) (lf 3408193) (lf 548899) (lf 548899)) (node (lf 130304007577765) (lf 105562445316160) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315529805) (lf 135805659840622) (lf 7315529805) (lf 7315529805)) (node (lf 68726792429613) (lf 17181769856) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171595) (lf 3506547) (lf 1171595) (lf 1171595)) (node (lf 1466531) (lf 125357412712548) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 8781541968785162420236) (lf 14295916693) (lf 14295916693)) (node (lf 8389566565) (lf 1071984267817238596) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546503) (lf 1035935127148740636) (lf 10671546503) (lf 10671546503)) (node (lf 12953542813) (lf 9372080991117006307372) (lf 12953542813) (lf 12953542813)) (node (lf 68725718556701) (lf 8707800029585975410702) (lf 68725718556701) (lf 68725718556701)) (lf 17249050845)) (node (node (lf 55528357437477) (lf 878307492130979886) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 1153006175593095194) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681061) (lf 8781541976481743814682) (lf 130307497681061) (lf 130307497681061)) (lf 3514795))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 61027123585067) (lf 109964249923656) (lf 61027123585067) (lf 61027123585067)) (node (lf 14832738445) (lf 9445399575458545303564) (lf 14832738445) (lf 14832738445)) (node (lf 62129856897071) (lf 1044949473765752868) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 783713206178758790) (lf 3359103) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516135) (lf 138551552344176) (lf 516135) (lf 516135)) (node (lf 14967038151) (lf 7231790287708884205582) (lf 14967038151) (lf 14967038151)) (node (lf 991351) (lf 9445795929609149972560) (lf 991351) (lf 991351))) (node (node (lf 50031738707987) (lf 1026907585788018718) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980025501) (lf 1144037459111051360) (lf 16980025501) (lf 16980025501)) (node (lf 69825498701911) (lf 9932455956) (lf 69825498701911) (lf 69825498701911)) (lf 140203773386943)) (node (node (lf 3154452519) (lf 1144021519413788718) (lf 3154452519) (lf 3154452519)) (node (lf 8486430125394151096454) (lf 14898937907) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808365639) (lf 13959299114) (lf 61029808365639) (lf 61029808365639)) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 1117009265149542484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448463) (lf 15570403340) (lf 14027448463) (lf 14027448463)) (node (lf 62129856946225) (lf 1062963868517138474) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403111059) (lf 963853892469833752) (lf 10403111059) (lf 10403111059)) (node (lf 2023575) (lf 9371720694350722990108) (lf 2023575) (lf 2023575)) (node (lf 16711852233) (lf 15570419726) (lf 16711852233) (lf 16711852233)) (lf 16712114361)) (node (node (lf 86322065875085) (lf 1008913530189774888) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341871) (lf 882803942651101196) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1153002877057581076) (lf 1843297) (lf 1843297)) (lf 70927023611969)) (node (node (lf 1333096279248805924) (lf 1116999922052169780) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 14027399365) (lf 1112503468176310308) (lf 14027399365) (lf 14027399365)) (node (lf 128108608659657) (lf 108864805060676) (lf 128108608659657) (lf 128108608659657)) (lf 3309861))) (node (node (node (lf 11342651527) (lf 3359079) (lf 11342651527) (lf 11342651527)) (node (lf 7583703081) (lf 1026943869671735392) (lf 7583703081) (lf 7583703081)) (node (lf 123159329751244) (lf 127552744407052) (lf 123159329751244) (lf 123159329751244)) (node (lf 2056437) (lf 1062977067220303920) (lf 2056437) (lf 2056437))) (node (node (lf 117110136348821) (lf 783712106397941788) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 7379562415175108132908) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 7305703364793423233038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9372081034554964132026)) (node (node (lf 122608365592731) (lf 1008900883859898412) (lf 122608365592731) (lf 122608365592731)) (node (lf 1441222253865320496) (lf 806241099852414990) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 15504023779) (lf 107762474844186) (lf 15504023779) (lf 15504023779)) (lf 141304358772929)) (node (node (lf 32438747504683) (lf 1116994971498381370) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794253) (lf 1112518862144634928) (lf 1794253) (lf 1794253)) (node (lf 7449976939) (lf 122059750096976) (lf 7449976939) (lf 7449976939)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 11611185293) (lf 1135012668542779456) (lf 11611185293) (lf 11611185293)) (node (lf 5167947789) (lf 8190993956846249820172) (lf 5167947789) (lf 5167947789)) (node (lf 110016824881924623630434348) (lf 792723697592254500) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5167751181) (lf 3424633) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 1135032463510175844) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832803989) (lf 8781587004781436207116) (lf 14832803989) (lf 14832803989)) (node (lf 7852564533) (lf 8707800060372300988486) (lf 7852564533) (lf 7852564533))) (node (node (lf 1261038683667218452) (lf 1116999920441557020) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16980074677) (lf 9150593972437638709312) (lf 16980074677) (lf 16980074677)) (node (lf 105181121517887267174711324) (lf 1044957168870866958) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 16980484317)) (node (node (lf 88255274414894044026257412) (lf 1008901983371526190) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 2023466) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307766132901) (lf 107763145932836) (lf 130307766132901) (lf 130307766132901)) (lf 3195149))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 1135017070347386952) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376005711) (lf 7231817308207136849932) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 8707854084876131860516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7600842271574514024582) (lf 3473791) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564857) (lf 1135043458626453624) (lf 1564857) (lf 1564857)) (node (lf 14430150857) (lf 9445399576558056931342) (lf 14430150857) (lf 14430150857)) (lf 2040055)) (node (node (lf 102815008792731) (lf 107212987826206) (lf 102815008792731) (lf 102815008792731)) (node (lf 1135012671697354908) (lf 1144050653250650224) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 105785658228184424664186958) (lf 114359142055956) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445881518900173848766)) (node (node (lf 11745435815) (lf 954862086377865268) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453701) (lf 15838576691) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643271) (lf 15838576682) (lf 128108608643271) (lf 128108608643271)) (lf 3424537))) (node (node (node (lf 1543626759) (lf 3293533) (lf 1543626759) (lf 1543626759)) (node (lf 3288719401) (lf 1144030862913814612) (lf 3288719401) (lf 3288719401)) (node (lf 16040845519) (lf 738667307521572876) (lf 16040845519) (lf 16040845519)) (node (lf 70926084186193) (lf 7305793455477668479024) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 29139004465171) (lf 1035911486507892760) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825639465) (lf 900805694897848348) (lf 3825639465) (lf 3825639465)) (node (lf 15101141145) (lf 6493992582353198022670) (lf 15101141145) (lf 15101141145)) (lf 9445854497302812360888)) (node (node (lf 14832345243) (lf 107213658914856) (lf 14832345243) (lf 14832345243)) (node (lf 17114341567) (lf 1112503466565697548) (lf 17114341567) (lf 17114341567)) (node (lf 70925010313297) (lf 8117450179329202356244) (lf 70925010313297) (lf 70925010313297)) (lf 70926889525345)) (node (node (lf 15637749927) (lf 1144021519816441908) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 108863664209962) (lf 15638077641) (lf 15638077641)) (node (lf 128108608430249) (lf 15570862148) (lf 128108608430249) (lf 128108608430249)) (lf 3424553))) (node (node (node (lf 92369178378372) (lf 3244397) (lf 92369178378372) (lf 92369178378372)) (node (lf 106114751783081) (lf 123154631360608) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 7674638245168773726220) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 8191246189211708604484) (lf 2023651) (lf 2023651))) (node (node (lf 7822230218758660702340) (lf 837755301926486044) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416524441) (lf 9371810775139363586092) (lf 12416524441) (lf 12416524441)) (node (lf 14832853147) (lf 8707655914397899292686) (lf 14832853147) (lf 14832853147)) (lf 14020102025499227619420)) (node (node (lf 999886538786652302) (lf 1035935128222482476) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17248559295) (lf 12013699092) (lf 17248559295) (lf 17248559295)) (node (lf 8634112179769926238370) (lf 122056126218266) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564759124410592)) (node (node (lf 26941055131685) (lf 900825487919087680) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794255) (lf 1062957276212330564) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 140751448047696) (lf 16040960235) (lf 16040960235)) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 1062946280693858444) (lf 954873081494143048) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027432133) (lf 81373255860236) (lf 14027432133) (lf 14027432133)) (node (lf 1135037413930598604) (lf 1153011673150603300) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918828891447050372) (lf 3539321) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416622757) (lf 1117019160754192486) (lf 12416622757) (lf 12416622757)) (node (lf 134705007206549) (lf 8707854071681992327180) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114389) (lf 1062977068696698950) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253527) (lf 1144021518205829148) (lf 1253527) (lf 1253527)) (node (lf 12953493677) (lf 1135012667536048192) (lf 12953493677) (lf 12953493677)) (node (lf 139103053717661) (lf 8781713106670514438158) (lf 139103053717661) (lf 139103053717661)) (lf 115457138711704186634747966)) (node (node (lf 125906229469349) (lf 1035923581135798318) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172895966150788) (lf 16577495108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134706081079461) (lf 122056797306916) (lf 134706081079461) (lf 134706081079461)) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 963886881576763476) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731143) (lf 90169349013516) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 1062946276330831914) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219405) (lf 878294296514854936) (lf 5436219405) (lf 5436219405)) (node (lf 1564851) (lf 9150395792063801491480) (lf 1564851) (lf 1564851)) (node (lf 16711950551) (lf 90169483231246) (lf 16711950551) (lf 16711950551)) (lf 2039929)) (node (node (lf 8043618171440365453450) (lf 1144001176099864606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 806225706555179020) (lf 1564735) (lf 1564735)) (node (lf 140202833862871) (lf 129752305074196) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841393)) (node (node (lf 15503515811) (lf 1008913530995081268) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 15973376110) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526599) (lf 108863462883376) (lf 131407143526599) (lf 131407143526599)) (lf 3162395))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 7583703087) (lf 1026938375871692886) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192777) (lf 8117306059743079727116) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132323242064) (lf 8781532981377116962864) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 46732801187861) (lf 1116999920173121560) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543129) (lf 9371729702649489375262) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253227672) (lf 8707601871202370748430) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8389615675)) (node (node (lf 14832345229) (lf 1135014319756378152) (lf 14832345229) (lf 14832345229)) (node (lf 12819226783) (lf 135805256433676) (lf 12819226783) (lf 12819226783)) (node (lf 15101321425) (lf 8781532965983954173972) (lf 15101321425) (lf 15101321425)) (lf 70926621089857)) (node (node (lf 12416524453) (lf 954870335869190202) (lf 12416524453) (lf 12416524453)) (node (lf 745549) (lf 16577789994) (lf 745549) (lf 745549)) (node (lf 136904835670185) (lf 114362497499206) (lf 136904835670185) (lf 136904835670185)) (lf 3195179))) (node (node (node (lf 109962438312070) (lf 3211631) (lf 109962438312070) (lf 109962438312070)) (node (lf 97318457409704) (lf 1135030260728823904) (lf 97318457409704) (lf 97318457409704)) (node (lf 8043744303020015894674) (lf 7305793435686459179020) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 8117504248913009967172) (lf 2056371) (lf 2056371))) (node (node (lf 2080579607) (lf 900805696709787676) (lf 2080579607) (lf 2080579607)) (node (lf 67623924883483) (lf 8265096202707324796972) (lf 67623924883483) (lf 67623924883483)) (node (lf 14698569883) (lf 8191237152325639897102) (lf 14698569883) (lf 14698569883)) (lf 139105067180253)) (node (node (lf 8191210140077751713934) (lf 1116987274916986924) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1597507) (lf 891811142442729492) (lf 1597507) (lf 1597507)) (node (lf 64328208785445) (lf 140747824168986) (lf 64328208785445) (lf 64328208785445)) (lf 1157564758855778496)) (node (node (lf 59926403964965) (lf 963875882702389312) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925315) (lf 1112519963132674118) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 130856648556636) (lf 16846282987) (lf 16846282987)) (lf 3424567))))) (node (node (node (node (node (lf 286731) (lf 3440955) (lf 286731) (lf 286731)) (node (lf 59926403915789) (lf 1026927930309902400) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1112518864292118608) (lf 1679437) (lf 1679437)) (node (lf 68727060930661) (lf 140752387571806) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 221195) (lf 3457393) (lf 221195) (lf 221195)) (node (lf 483379) (lf 1035953267949748324) (lf 483379) (lf 483379)) (node (lf 12544308434414017740820) (lf 9445615748240659480588) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131109) (lf 8707854102468317904964) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893319) (lf 1008913529384468508) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078618) (lf 1144008871808729132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057749) (lf 1044943974731137038) (lf 68725987057749) (lf 68725987057749)) (lf 17249050869)) (node (node (lf 1017911383462019235) (lf 1144021519279570988) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1728707) (lf 16577151002) (lf 1728707) (lf 1728707)) (node (lf 128108474425541) (lf 7674638252865355120666) (lf 128108474425541) (lf 128108474425541)) (lf 3318163))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 1026930679290298440) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906480325) (lf 8191020978444014092300) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413527748780) (lf 1044942876695887908) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3154370575) (lf 3416479) (lf 3154370575) (lf 3154370575)) (node (lf 516153) (lf 136348770959472) (lf 516153) (lf 516153)) (node (lf 12618104419007622332438) (lf 9445795892225754628108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547861) (lf 1062977069367787600) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 900827138461597726) (lf 1269787) (lf 1269787)) (node (lf 16980123805) (lf 963880278936961096) (lf 16980123805) (lf 16980123805)) (node (lf 1826911) (lf 1044919785877618708) (lf 1826911) (lf 1826911)) (lf 141304358887647)) (node (node (lf 8412526040113556504708) (lf 1116999921649516590) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 14764703795) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 11811553322) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440913))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (node (lf 1071953480082833550) (lf 1035944475614822484) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448519) (lf 114358605185036) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712428351662) (lf 127556636950570) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10134659219) (lf 864774700667502616) (lf 10134659219) (lf 10134659219)) (node (lf 2023615) (lf 7084324429206577840156) (lf 2023615) (lf 2023615)) (node (lf 15101239497) (lf 114358739402766) (lf 15101239497) (lf 15101239497)) (lf 141303956283625)) (node (node (lf 51129237069837) (lf 878307491728326696) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 135799081615372) (lf 4228341807) (lf 4228341807)) (node (lf 8265145767599913156766) (lf 8117306064141126238228) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023808577)) (node (node (lf 1333091880732508196) (lf 98965375549492) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15638012103) (lf 1112496871106445348) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 129754184122416) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3391845) (lf 13355835527) (lf 13355835527)) (node (lf 7583703085) (lf 1135024763170685014) (lf 7583703085) (lf 7583703085)) (node (lf 1008921229322191048) (lf 882782497342308364) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958515) (lf 8707800048277673082928) (lf 958515) (lf 958515))) (node (node (lf 83418980840616371656237060) (lf 878294296783290396) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953526453) (lf 7379481350381815316524) (lf 12953526453) (lf 12953526453)) (node (lf 6376087635) (lf 1062927584633110542) (lf 6376087635) (lf 6376087635)) (lf 17114816747)) (node (node (lf 122606218076311) (lf 878307491996762156) (lf 122606218076311) (lf 122606218076311)) (node (lf 1441187619047669808) (lf 1152998479011700748) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 17248821457) (lf 90170288537626) (lf 17248821457) (lf 17248821457)) (lf 141304359002305)) (node (node (lf 15637815465) (lf 1035935129162006586) (lf 15637815465) (lf 15637815465)) (node (lf 99740291233317385855844362) (lf 1112496871911751728) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1117020816129196200) (lf 130855172161606) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3408175)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686285) (lf 107215269527616) (lf 11879686285) (lf 11879686285)) (node (lf 5436448781) (lf 5682236762817187397644) (lf 5436448781) (lf 5436448781)) (node (lf 110016824881924623630630988) (lf 130857722298476) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 1117018061242564708) (lf 1466515) (lf 1466515)) (node (lf 121510330785941) (lf 8117504218126684389388) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 1153049061110054980) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429708439) (lf 85771236016156) (lf 14429708439) (lf 14429708439)) (node (lf 16980123835) (lf 900818889037381684) (lf 16980123835) (lf 16980123835)) (node (lf 105181121531399715726983244) (lf 8781587005880947834894) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 139104664527069)) (node (node (lf 55528894308389) (lf 900827139535339566) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115943860034904130) (lf 12013830180) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 125909316706469) (lf 9445795899922336022554) (lf 125909316706469) (lf 125909316706469)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 1117002668079775816) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906480269) (lf 84671790792716) (lf 15906480269) (lf 15906480269)) (node (lf 69826572574767) (lf 8707800041680603316260) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927828394254614662) (lf 3383707) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 516119) (lf 139647305891952) (lf 516119) (lf 516119)) (node (lf 14430036119) (lf 1044916486940033038) (lf 14430036119) (lf 14430036119)) (node (lf 1040503) (lf 9445804936808404729936) (lf 1040503) (lf 1040503))) (node (node (lf 85232590831888008332066826) (lf 1026927928028200990) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16979959965) (lf 9298276029010826690656) (lf 16979959965) (lf 16979959965)) (node (lf 69825498701855) (lf 96766955749396) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099734106334)) (node (node (lf 6912548903) (lf 864790093830291508) (lf 6912548903) (lf 6912548903)) (node (lf 8486466154191170060422) (lf 14899634270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208400242012121219110) (lf 14764703786) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326229))) (node (node (node (lf 13221666949) (lf 3178845) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 1117009268907638868) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 129751768203276) (lf 14966972615) (lf 14966972615)) (node (lf 70926084202577) (lf 1071971067906097194) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14161240211) (lf 1008889888743620632) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 8412499009715336232988) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14295834777) (lf 129751902421006) (lf 14295834777) (lf 14295834777)) (lf 17249018089)) (node (node (lf 10537361557) (lf 1026913083346157608) (lf 10537361557) (lf 10537361557)) (node (lf 12953575611) (lf 1112496869495832588) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051153) (lf 7674638249566820237332) (lf 53332690051153) (lf 53332690051153)) (lf 70926889590897)) (node (node (lf 11342766245) (lf 1135006071473012788) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 135801497583658) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659625) (lf 114362363281476) (lf 128108608659625) (lf 128108608659625)) (lf 3326245))) (node (node (node (lf 11342651525) (lf 3424615) (lf 11342651525) (lf 11342651525)) (node (lf 7583834161) (lf 1026943873429831776) (lf 7583834161) (lf 7583834161)) (node (lf 123159329751240) (lf 1062926485121482764) (lf 123159329751240) (lf 123159329751240)) (node (lf 2007267) (lf 1071984266475061296) (lf 2007267) (lf 2007267))) (node (node (lf 6641530511650192507012) (lf 878297595318222876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526441) (lf 864785693971841068) (lf 12953526441) (lf 12953526441)) (node (lf 14967087323) (lf 7674638246268285353998) (lf 14967087323) (lf 14967087323)) (lf 2072701)) (node (node (lf 122606218043535) (lf 1008913530458210348) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806492703664705568816) (lf 882803942785318926) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15772459235) (lf 108861986488346) (lf 15772459235) (lf 15772459235)) (lf 141304224751841)) (node (node (lf 90068884478223274941366282) (lf 1116999922454822970) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925325) (lf 1112519961656279088) (lf 1925325) (lf 1925325)) (node (lf 7315742763) (lf 15570960464) (lf 7315742763) (lf 7315742763)) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 15906218149) (lf 1135014321366990912) (lf 15906218149) (lf 15906218149)) (node (lf 7315628109) (lf 8707502790911056789516) (lf 7315628109) (lf 7315628109)) (node (lf 110016824868412175078228012) (lf 882795691481841700) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11363716797751741530148) (lf 1144039659006836836) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16443416773) (lf 9445669791436188024844) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 8781587036667273412678) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261038683667218452) (lf 1134992877333479452) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12550774941) (lf 9298167925027583557696) (lf 12550774941) (lf 12550774941)) (node (lf 139103322218709) (lf 1062977064938602510) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345131228)) (node (node (lf 99517145063587) (lf 1008913530592428078) (lf 99517145063587) (lf 99517145063587)) (node (lf 7822338331541218279556) (lf 12013928496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134705812644005) (lf 108862657576996) (lf 134705812644005) (lf 134705812644005)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221927) (lf 1144024265844047944) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747535) (lf 1044919785340747788) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332567638062) (lf 9445795905419894161444) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288457229) (lf 3539327) (lf 3288457229) (lf 3288457229)) (node (lf 1515687) (lf 1144050654123114616) (lf 1515687) (lf 1515687)) (node (lf 16711868629) (lf 84671925010446) (lf 16711868629) (lf 16711868629)) (lf 2089207)) (node (node (lf 120407194837147) (lf 1116979578335592478) (lf 120407194837147) (lf 120407194837147)) (node (lf 1135012671697289372) (lf 1144052852273938544) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 105784551419033653416149022) (lf 120956211920916) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9408965512754617893054)) (node (node (lf 11342766215) (lf 963869285632622644) (lf 11342766215) (lf 11342766215)) (node (lf 114912455614661) (lf 15839158380) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407277777095) (lf 15972810794) (lf 131407277777095) (lf 131407277777095)) (lf 3473689))) (node (node (node (lf 2617368583) (lf 3342685) (lf 2617368583) (lf 2617368583)) (node (lf 62125695688745) (lf 1144030866671910996) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966972559) (lf 6493992581253686394892) (lf 14966972559) (lf 14966972559)) (node (lf 70926084186161) (lf 7674728336952530599984) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 29139004497941) (lf 83572212760600) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 9371954881531346681884) (lf 3825639449) (lf 3825639449)) (node (lf 16711950489) (lf 7231862345302922264590) (lf 16711950489) (lf 16711950489)) (lf 2056315)) (node (node (lf 10537312397) (lf 1116985075893731368) (lf 10537312397) (lf 10537312397)) (node (lf 12819325103) (lf 990890333708189708) (lf 12819325103) (lf 12819325103)) (node (lf 1585337444088922192) (lf 8191237155624174780436) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 70926889525313)) (node (node (lf 101716705222821) (lf 864793392365174842) (lf 101716705222821) (lf 101716705222821)) (node (lf 1712329) (lf 114361222430762) (lf 1712329) (lf 1712329)) (node (lf 136904835899593) (lf 129755526299716) (lf 136904835899593) (lf 136904835899593)) (lf 3457321))) (node (node (node (lf 109961364422788) (lf 3309933) (lf 109961364422788) (lf 109961364422788)) (node (lf 106114751766697) (lf 123158389456992) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107603027) (lf 1044931879968833548) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1044943978355015748) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 878304192388087836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622825) (lf 8265042159511796252716) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 8781442890692871716878) (lf 14967070931) (lf 14967070931)) (lf 14020088513050675347548)) (node (node (lf 999903581552459926) (lf 94567329038380) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953526449) (lf 16577101844) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 15570518042) (lf 1876069) (lf 1876069)) (lf 1157564759124410560)) (node (node (lf 26941055131661) (lf 900827140743299136) (lf 26941055131661) (lf 26941055131661)) (node (lf 1925327) (lf 1071964475467087940) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 122060555403356) (lf 15906726115) (lf 15906726115)) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 954873085252239432) (lf 1433647) (lf 1433647)) (node (lf 14832771277) (lf 666609713483513868) (lf 14832771277) (lf 14832771277)) (node (lf 1135037413930598572) (lf 7674638258362913259556) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 918828892453707914) (lf 3187075) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12148056213) (lf 1117019164512288870) (lf 12148056213) (lf 12148056213)) (node (lf 9003002017000365523092) (lf 8781641047976964751372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114357) (lf 1071984267951456326) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393365) (lf 878297595452440606) (lf 12416393365) (lf 12416393365)) (node (lf 12953493661) (lf 1144019866925006912) (lf 12953493661) (lf 12953493661)) (node (lf 9298167940976811344076) (lf 9445795893325266255886) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 115457138711704186634616894)) (node (node (lf 6641602578041397330052) (lf 1035935128356700206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 13289021510) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 15570599972) (lf 130307497435301) (lf 130307497435301)) (lf 3162383))) (node (node (node (lf 1155205) (lf 3391829) (lf 1155205) (lf 1155205)) (node (lf 131403384938639) (lf 1008922874092453972) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302181903) (lf 9395585036) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712696983758) (lf 936856480001851434) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 149536802717708) (lf 878296495538143256) (lf 149536802717708) (lf 149536802717708)) (node (lf 1466535) (lf 8412426952121298173980) (lf 1466535) (lf 1466535)) (node (lf 15101255833) (lf 9529802766) (lf 15101255833) (lf 15101255833)) (lf 1693423836756623476)) (node (node (lf 8043618172539877081226) (lf 878296496611885096) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592315) (lf 12013633548) (lf 4362592315) (lf 4362592315)) (node (lf 123710025162911) (lf 130851816718356) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841377)) (node (node (lf 15503581351) (lf 1026919680415924276) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035271) (lf 16577839214) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143297191) (lf 114361021104176) (lf 131407143297191) (lf 131407143297191)) (lf 3195163))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 117657073221718) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223433) (lf 1044925282898968588) (lf 6510223433) (lf 6510223433)) (node (lf 13577380161132323242032) (lf 1044943977012838448) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 83417800140907063963435012) (lf 1134990678310223896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120705081) (lf 1008893185466564638) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253129368) (lf 792711602964348942) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8523833435)) (node (node (lf 990878240020267148) (lf 1144021519011135528) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 1062947927746248716) (lf 17114325167) (lf 17114325167)) (node (lf 17248821471) (lf 8781541973183208931348) (lf 17248821471) (lf 17248821471)) (lf 70926620958785)) (node (node (lf 128105521160357) (lf 1008908580441292858) (lf 128105521160357) (lf 128105521160357)) (node (lf 876621) (lf 129754385449002) (lf 876621) (lf 876621)) (node (lf 1117020816129425608) (lf 120959567364166) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244331))) (node (node (node (lf 109962438312068) (lf 3285391) (lf 109962438312068) (lf 109962438312068)) (node (lf 105564995961004) (lf 1135030264486920288) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 7674728317161321299980) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 1044949475913236548) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 954848892238331932) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957909034) (lf 1008900882047959084) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16846119067) (lf 1044942875219492878) (lf 16846119067) (lf 16846119067)) (lf 16980599021)) (node (node (lf 1335331) (lf 1116999921515298860) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 936847138716516372) (lf 565315) (lf 565315)) (node (lf 13134604257418382426180) (lf 9445471640749164757018) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 1157563659344150720)) (node (node (lf 59926403964941) (lf 963877535526600768) (lf 59926403964941) (lf 59926403964941)) (node (lf 1925339) (lf 990906279244038224) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 140752253354076) (lf 1941613) (lf 1941613)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p31319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x364519cf451a41276e7a28d24936f023c0458c491a6e050c6b94957876601e246fc40107e2023c045815f065a147a467c3671ebe04623dac8970f6921c600d801310e2132c263807a90e3040c5538a790eaa3d1c1908ab2820709240818f5d0b8e26ec35a88710daa0bcc7b289ae90e31a644e78755138d1fe644488708f671ad434d8f67056e1b522e3c6b50d3e0bb436a41038036004c7a780250522004c12486b50b8e1b5434d81a50d3a1a644a288cf020629443aa8a48820709244a289b70d6a171c36a86830d361a6434e80250522004c0d288cf0f660fc4013839d0cda040c54987551515040e1f884010a3e128435a818f14ce1fe426c8a330e7e28dc1aa81028ff3063c16a82910046004c07a87f91c66237a3fcc2850d6603fc06d829b1a8e1fb42a887910ff1233e1f8802700260e741488023147e29b40c78a671442136407a88cf01b635223d9c02707e2004c1ce82d5050a255c51f8a6d031e0a5c3f7878b0f66299c51084d91e6a03fc06d811692af255c01383f100260e7416a875914b22a4c0c789db1e6a13645198a67871a389a4edc28501fe036c79e495787e2100428f802700260e74148802313f228045028a15031e141c712838d13ea136407a8f3501b6351a3fcc84509491b3678f87b08b8f26dc25080270802299c26684d305f20bcc15c82b5128a0b5435a824907f2023c046801b0d9a0ec44ab85c71e6a233c3a688e30dc63d4439945c7856e0ad415982d5050a1acc04780ff155628fc2e38a590e9a046452a87b10dc61e4418387f913b60cfc1584aab81fe0a1434b80db1ec5255e35989f91402231c23a869701b603fc08b87b10f661e443c58845107e12942a884848d9b299c26684d305f21b3417982b7128a0b541488285136e1ad4124802500262aac0d2895713f2231c502869701b603fc0c78f3d822e0a6c7a687b292af008c009829101ea255c07f8f3d147e29b406d818f1a913cf616a82850ec204645248a8b0f661a5c06d818f0f161fbc14d4aab804a004c7b3856d077216942d0819f0c363d2c5558f3d14193d9e2b685c49e9b229c3f749918dd61cca2e3c1af035a29144c885c70c7a29243a58a549e731e443fc82b0936f1ad4124801b002626dc36a82f91e9a092435a89b70daa0bcc79c84c11ecd3ce612486b5136e1b54533c2f91e711f5644b87d490db22bc4364a5994a21d644fc49b78036004c34f8a5914ce26da52cc01300362964533c4c1098a01ea52cc0250d3e004c34d81a50d3a1a644a2824908020fc451d8a5b14ce063c7ae8a590a3e38ce2838e329ecf27f452c876114bd3d963b089c69ec70a647b0c7ef0f161ecc08a4957919e1d8446b49458492255c4a289529ebf1ed444b880e928b25144a58f5d89ae3c924a2c6b50ec21d544a2895b05e63d6e34c86d4910f2224443410382061cca7acc01b00263d5e26a80789eab1d843a48a188f6f0b840e581190fae22243db410388020fe4047808d004e009400d80130a8e040c0b94f538d520a927a8c1730a8d3d3e26b8f4d89a601ea7a5cf4b0ec21d5450a4f4b94021d5c53e4f498dc6084438b4f4794221d8453c4f45983a3d0e0a38d369e830e846af4f3f87aa11aa79ec75914e91ee63c687b89e770a2c35b86eb0d013ce600d801300f53cde15e8680854b0a241524f35919e237c3ac88c69e67296c1c68a3a9e63006c0098f2f824201ea710c08b1c423cb67958e3d040e3192795c1fb03fa31e2794c6dd05ff0a1c17f4e21811638567108c5703fe3852793c3db00f109261ed82489e4b006c00980749e471d345064f2189ae01ea78fc8af10893b7637187308493006c1244b3580360ecc124c01300f1091e12382c304911eb643f87ac966713d409d4b3186820dbc1588edd101516a635c81bd0ae6170a2d1c5a30cde16a258ccb19165a1d745984b1b96362ccc3a08b349e3b1a9c2d04f1b8eda0d543994f1980923b1a78bc4ad07553c560458219085e012404e4f1390ea2076447881c82b310b4023815901353af60258ebc8fd308cc15887e9112e1ff21d6c38507593c46045804b08520272787c20b01391fae44487ea820704140818547080200ba786c08d01613c2e04680af016201e403b810f06ba0bd475f4ec781163b1a0f7c08903dd3c2644f87da9e0f0dfc3c98819072211fc04b8f0582821492781c5131e031e6477fc87f10a53bf61bf857b07253bee1bf84130af600f41c947e38d421a023c3c7870fc53be62fa8404832b00f41bf8393032a3bde41087cd90ba1f3277ac5f50c411f7645087dc9d973b2c3ee4ef3889a11aa778c4fb08093bbe2f9822303dd3bb600f80171dd7079c03c4ee980f201dc773c2f503d53b96211846a904b227c4124ee3803e005c03c4ee18c9a184a76fc5ef0c253b7645787f89db70d441264ed983b201e276bc7db113e1e4a76ac1e100f13b4e2108ed1889611aa760c3610dc63b023cfc89f0f3d3b3e44f87bc9d9b1efc765c8a10f413b2643b885d0f353b1e211809c9d8b1e5c3e5c88f0f9511c622680b088df11bc1f484709d87141c34786f4894b11d42524ec18d6e15043b287329d7f1ae40dc82ce9d7b10a41cc4ebb8d6e18f475cc1bf0b913ade0dc85c28b0315ac2c041e585a60a140c8829683a707940e982ce9d6b0b4c1b44eb38ad616ba35fc6ad0d7d2af616982dd1579) (ReplayFast.packedGroup 6 0x23c0468a4d071a256c3998361126e330c6b681631ba5256e20183f10046004c2ac87170c420cac19780f70f1a244a4a5c6e30d6e1ccc7a782bd0b661a024a2c6e30d6e15d42ef8699099212f423e895b0d021c5c15e85590e6509263a5875d020603ac20183f907e2009c00d8013156e1ad417b86990daa17742e984d7099212f44828399146e0eb431f8aa311c629545358a970d6215ac3498475074203fc1c684a71cf62114324879110ca15fa081c10312960fe40758103128a0bdc35a86990daa174c0138403004a24142ba808d1442190c1af81b503ce090a081c0eb05de040c350890512ee2a9c4b6824892ef03ac17781030d4224144b682491c4d25b620183f9011a009c00d86b70dc60d543998edd1256190c0dc85cf1ece0f1478b492b836a09d412149058d6a176436a410386420c9c19280eb0116009400981a7020625b44828a75138e2a2c4bb890f050a1a540c8831b154e1774515809308be316a482c0eb020625b41f88403064a18840098321004a069c1878905125626ec53c89cb151e064430484631c5d26ee3ad89df137629b4143868b14b125b61fc83f107aa119a495c97d0eb625b2482c0eb02060c9419083270bba241449549a18cb6195c3288eaa9257004c07582ef08020fc400d837b06aa0d4c1a8807709a20484290892b0f1a1d2448d490583ce040e1f88403064a18840098321004a069c193830f05de0fe408181eb04ea11b44d089050d6a3d6a4d0c013004a069c4e389e9151625dc4d0819103da3642482c08b1e461d6c4b6890514da18240498ca29e4729e44be8a8f08c618246f8410388060fe416182cb036a06e43218edd04923d6c0814e27956e1d2453c4cd783b2168a541c4890d0129f60f680a7197d29660c8831b8d5a0b6418d4a3f86aa0dea510c6e30e623cdc371840107f23d3c53e873094031ccc7a7899586be190a4a2c99514ea251455349959e8e26543ad8a00932b1d743af8a749257004c01281a7004e0fc41ce808d137624ac536896d132a28fc510838d0322029c66b494b94b228044a58a8294b33d547918aae92b71adc17b86d50ba617642ba86210d020af415f87310c8609c4121494b8e9629d2081ca79156e1d2455340eb81d6040c4ad894a92a70e846f1410381d6252c3ad81031eb2254c192832112ee147452c4a338d5a1a2425286c31c4e21124a5c1031eb203ac4a58a33064a0c844b6851d137528ce0758f5914021d7453a4a158d4a0a9248bc1010949237e4e980dd14a9092650a8a3282073c9412480eb1eb2040c46f81210f19237e4828751122d1e3646f878c820703ac7ac8102849303ac7ac82489a4b0d6c69247f7850a1a2c361831305311e3e3c787f69ea30a1414c4f4f8d6e1b8c397483d82021ab4047808d0d1211d4242883d0f2221142538f4f1ea235b41da8d709eb33d647924f518202058c2524f4f998e0ed46614f4b988a310c1da8c4691bf034c047808b11bd3d1606e8e329e7b28dc3a18a2a9e63036406d8f309e6b008c00980f1065a03d26a3c023002603c4047808d02ea23e44fc88c7124626de06c8e32936b023c045815f136e23e2478c9b51a8e23c2798c8f9065a26ba719c08f011a32ac69c81631a41389e4578890939f0b8c35689ce9a9326040e547d791121f5a6a3c0d90f19349e047808d0a8205d2692c08f166b0a2c37583069567203c44ac897112929f61b084a90a8d29664dd875b138d28ce53a8743150528563ad8745155d1fa605387e8913704643dcc7b91135273e0e586c313031f5c444889892b71d6c4a2c75f1419092620083f10a46040e12483230206256c18f894492b7252c3a8895a928b14744dd8751139d147617186ad050a1a2c0c5831b8d860a5c189cf4d112509261248a7d0ea62802124c7510ebe2852081c96d0ea22602075c10301d6272c4a28249004a004c189897d033e062c6cf431394660c8c0818313156628443ab8aa68627251408180eb13960c4c51982d5050a14745268697064e0c6c1978a1113da25f419f818b04be0a5c3f7c7ef0f1620341b34a33862603ac5198023002605e624a80f682eb05d416281789467040c1248a3294a302e469a4a33922634ec047808b1aee050c62643138206023c045831313b7057c48989b78f1a237e4db814910e30514617478d811e022c51943139e62034c3c68945020603ac4e582d5050a008c00984cf096a236c0778a6301fe0c4c1938ab30d223d8a189c4c706251e364a2810301d6272c16a802300262934438878d1566233c07a80f709aa0c9c18948cf811e022c0af891301ba29444ed478d9396293434b8285011e022c0118013119e057c06980f509aa130c14c8a7914c61fd428384750f1a210424248cf949a272c0118013122603dc06e850d13b521c6124810301d629344e58f31011e022c0af891301ba3d1469343139e8e2a9a075c0eb020629644898b35145e21c44a288df06520c4c18f84d5097625f44f68a1111b6298c12f82db067e03fc46740eb8206296448980eb1e49212e425836715571e3c40a4a5990e2008c009814114b2299e09080f094b305040818b35145e21c4526840107e2022c52c85210a4a135446d80d9183a34b4195871512fa07fc69e49db811e022c4ed4a51811e022c5284a5982062cd45178871149a023c04589b714a3142453c84d511b6)) (q (ReplayFast.packedGroup 6 0x3d9a239c0eb0492040c193808d0046004c23986b70dc60d546928ec11e3624ac2ac8325064203dc3c688ed11ea23a453e88e488e703ac124810308e60a6419083270fee023c0468023002603dc3c5855902ea20fc3a188df1c6624f241fc08f011a05d452689cb1e8a24da3c5c02300260c9c07b878d0fed11ce0818249064e03ac20183f90046004c23985d90b9e18fc19080f7064e1fdc192878b0f1a158438a89a103ce078471047f792261d0c48d478b92fa1d0c4c2447381d60924081832707e2009c0118013073a11cc3a1891b14aa2a5c3c584d51e7a0e343fb832101ed1fde19088df1a611e2e52a868912361ab4471832105ca03644e9866f92b61b0a239c327080610041fc808d0046004c3c581610fee18fc41f866f01e20c8442285dd097a152c461884b1486295450e84731475230e1fc84030c7e0c9c48488fd123611cc481484b9c66036406e88c2908b008c00980f1011e023455b8a4d1226236c4ed884501b234a465981631ac91fde01383f100260e74193808f011a008c2e985d5149a2a3c4898a2f071a1fdc07888db13b603646ab8d2302c632b23fbcab702c210041fc84bf14c6152c2998dd28f17023c046878b0ba624dc1a9817502e604144ed478b804e0fc4009839d064e100c1fc808d004618fc337883f01e20c8442589ab11c6274c52a8a97154618b406d878b0fed212e1938023002620fc078832107f2006c42287f707660eb42ef84bd109611cc4df8a871486234c06d8f409097008c00980f1004e0fc41ce88cd120628ec79980d91ab92116317862b133920fe26b84d50bbd1fde193808f011a0c843fb84d3126e276c0ba47f78046004c07889b3143a232c06d8d3e88e70fe4013801b09420ec41f88013073a0c9c01183b30bbe135c07883210fee0e8431584728fef26744e18a4511aa18bc06d878b871a3572337c275048d11ce047808b191a39ec6c68d5f071a050c47f42498492040c075840307f20fc4013801b002619bc23989231d8228643a18a110bba174c26484bd0bb227d41d58397141218fc4fc89fd140a0e84315838d1cf511ce3378249020603ac201840107f20fc40468027004a008c00d801302c211cc50885dd0ba6132425e85d913ea0eac1cb8a0913f227f44a28a05074228642a5838d0a6639d2239c66f0492040c075874314321adc3718473096627f41fc801b004e131c1d589f50996145c351871708060fc40118013136a12343c589df0c420cac077478b8b9e186c2ca85851412259434083a111e111ce37186b7080610041f88027004627e423989fd08fa04043c585270ab228cc16c89af0d4a1c5c195862105121e462c286808f1727e423989fd08ea009c011840108fa1a24356808f011625b44a585cf0baa1a9450289f5135e0e3416c86c311261e2c41f8483090e140406980dd02be23e2239c6890dc61adc35684bb097e14f44fa88c70e663d3c4b682e5058a16dc2e786c3096228144498473071a1e2c41f8f31090d19be124810301d60fc4013802300260a6450886ad0e86286435b86e31d82248c3fb866f0d061a8c35286a113f226bc1ce8a0505b21b0c4488791108a212c399896d058617141cf891713fa12ec25f89f5118e03d41c680db1ab1245e0808475094d212e293853d122e27f23fbcec1124634944eb86e30d6e0a64508884b056a1fdc399484b9a4a275c37186b70532284420183f1011e009c009884b13ea1fdc399896d057a0b0c51b83991442281428d851711f227e4094838d1b151fde356808f011615644a988f902be0cb406989af05b21fda4adc3131ea1254e0478a009097131c26a884b0ab23cd44da484b898e009c0118401097611f426a86e30d6e100c1f8873312da0af416186810ada288428d8d4685331ad44ad4249820603ac200802700461d7412486b70dc6349414c895b13da0cfc4a984c709aa12ec52688db14c611f416e80ff0d6611d44ed873312da0b0c1b0835f126e26944db825b0cde17141cf884b094d276e047808b0ab23cd44ed49b78d6e256c46d8a4d0dc6100c1f8802300261ccc4b682b5057a0b0c340856d1442146c48980f1136d28863718a590e2d254e35b829912b6254c0dc8a2094b3188410b8f4903d528de1fc8027003615b47b3868109560eaa510c9531a4a27b437186b707f2009c011801b0026349c49b8a211e2e0eac3998f4f096612fc25582bd0b7a293446d86810d4a272c07a80db1c65288604785c51ece19bc4ef8913140304a46bb49df88060fc428d871713770cbc310495392da14f44a9495b85ee3d6a4a9c01b07f20eb45178a9d12a6298a14cc6e30d6e10041fc808f0116009c011801b05321a842ec85cf0bb628bc54e83ad12da156429e871714c6186c2ca8585074225f4478868108fa12344ed48f181162f245a888cf83f62f5214cc6e3011e022c14c84d3098e13542ea8a4d11b625b42ac895b1e6a057c35288cf11e125b637186b708060fe45004299880610041fc83f1011a009c0128023003625142e98a2f05323c5c2db8f4e853334944f6833f050e2a3c1f88013004e0e644b6866f0d061a8c3528ebb1396269412d82d3149a1fbc16981e5053225f406e832f122525b654786e308060fc44b684cb0a2e12cc46d871714c60b7407f862106560cbc4e589130d2a035c4bbcf611ea125b654786e30d6e) (ReplayFast.packedGroup 6 0x113c78b487b81163c3a0f8c08903e116c635885b08b5f1ac42d7439186fe0e4238fc0891ddd0e561bf8394871f0dfc1c7439386fe0e4a252c6b309491b1635686c48d831ab436046c38d5a1b0a253c6b3094d1abe357871e8e3b1abc38e4131810e04c21d1c38107450e9e1c083a6825f021c0974297850a0a5a14dc285053502ae04280aa874b0e041d24869867e3ad204bc083012d21864048976902f115c4d04809886625b23ecc8170fb11eee40b87ba8ff7225c3fd400f9012003a3f2c8090fc91f3e40487ce8f8b20243e247af90121eba3d1c8090f4520a6450882889db2184276484990c22122420c86110811ea643087a890cf22244344859914e222a426c8a7114920c64538866900b229c40247c7914e1f1a3c1c88f0f051ffe44f87fe8f03227c3c0482f913e21ea416c89f10b119a6446866889db213427643e7905e0f9a415c82d07cd20a641583e6900320c41f347ff90520f9a158c80105611ff63ff82b08ff71ff415847898ff60ac2007c789001d1e163c2800e8f071e0c00747818f02003a522c08f011a05d251dc045073123b61a688ec82071ae40814a378d6e3b72482c2f712091ece2e587b2945f1ae47b34a2b8d6e3c6a510c08f166504e60478138827b023c09e413f811e04fa1d8c38507610ea61c283a8815b023405640b5811a02d2397c6b70e5d287616f8abc860f0a2c18347378d6e1cda398c6b70e6104ee047813a88fb0e1c23e409f8116027a050c08b0141026604580988dab1ad436a439787060e5a39ac6b70e69034614780d08b8b1ae42e24a198d723ae22e4c6b90b91170635c85c083cb1a540f24a118d723ada2e1c6b90b850ebe1c283ae87570e141d54575871215d21cdc38307350e661c18398830f0a340c340af811a02ba238c08d08e10276045809c8137022c04d44b18d7612c2058c4590161245e33b891692671134499401b8e72006a075c73901d528361c18ebc9097020c0a180c51096025a4fac4f313e9220611a82ce90bb2174440439d884a0e0c248839c9413020c2f781ff11f9280638d8636936701142128383092226ca0d4c05d00be0b3a0d0cf130c2501fe0f3807d80fa004403f40178352005c0d040b1811a019411f80b093fb0b9c17880ee93f3059416749f589e21a024bbc977087610f475249ed87b601da4f4c1e9059d277e3c387c28f7f22843df49db8bd2179c2b685c893af010c0f081a893a70e0c20e83969343023427d816b13411e56450879493570e1c202487f870601441cc485390a621fc40f49a1935604ea374c6e90e651f6e4d087da9397016c0208074938f108c4e1c3d708d521be44b886e936f157c4ce488b911619a24dac3830852012c4d9c3d1072d26be00f81a2935700740574159811605624d2c3d908dd1eae44787aa8f7b1ef44d0c89f1031267636787749323016c786498580b600fc03c497d8bfa17ec34040b3811a02ca4bbc96d1d2e1104749496d886e10d474d496587ae11ba4a9c02b0809252e3968548928b0e24340493d87ae01e2461c5510a250f8e784887287c30f8c1f088c28f3b20243ce492b811624aa49bc3830852012c2cc839892670234495c05b015d248e1f683e912371aec35b8544922f0afc33f85c28f8321fc3e046fb8df61c1c340491391f22152487c3eb07e2240e147828d005d23fe764861490ef217443b861491fb106c01980971d92184a47cc85d10ed23d61fb83ff0a8d23c635b835b13211cce35b873291db1b64357873d0c5e1c72419c83307cd23a640d883691cb023442248e3811a33040458c4107e20fe405c8dbf08d60f646e248df89ae01da46dc47f0a3d235e047808d06a6043c0b942b7856e0dea180c28702520c0246ac287060123360cd821c915f202c456c8af1159232e35a82f70da9231e2758163025d230e062812e9037228440d484b825e3b3c3c9483f8f3a2024411483d8d623aca40ac815102e22aa401c12100ed1fc644b87f08fef036c7a8478d915e200a3c5c101146519be66180b91b9d11ce0a38d228493399472f83b51cb1040e0dc85c48037040c047808b049211cc506801b0992132c28b84b3154e235c52f82e50e8e03fc557866f065a271c345815f01a625da337cec1126634944f48517121e04a43c686a30a2e1b8c38b86b70996100c1f8808f0046004c24680ef05120cac34086210b0a35da00dc24901d6040c1f8808f011a009c0118013149219bc28085610ab2146c0ba890f1266006c06980f109ae135425f8aa7072e28ac41e8a5e8037023c0468175126629241fc83f10116009c00d80131c66036406e88d7138e0bd426a84bf142a0e5c1d58a2b033a3d2c5458143071a35b2337c08f01161e2c0af878b0492040c2398a0d01a6292479a832d09ae271c55382d30d2e1ab4337478b8492040c2398a0d080610041f8808f004e008c009890f0f1a03c407b84d7097e0a243528aa708fa1d1c55786b70dc6349476087170d0227a4499832b0c421614500447388e62924193890f011e02340118013064203dc4e380dd0f1a15640ba8e33126511ce193890f0046004c2658517107d092608180eb08060fe41f8808d004e006c124847309921a8c2658517098e12cc1d5878b0fed21161a8892a8fef0c9c3fb8023002620fe19080ef0f191e2e35b86e306aa1c5c4958edd064a188432185cf0372))) (q (q (ReplayFast.packedGroup 6 0x10dc3ff453b82c2128429d504582d624ca821c1610a8d41060a384e5025d3e860448fa0a07f01641d3410d821a041403b503d80ee01e40da8ee6a07701dc03c81b51ee140e601f8f82a06f07cc81ac03f1d8d40ce2268468a0631c6c29c502f82ba083c04f48ff883623fc04b43a580b20e92816c04507763db273ac4e51ce940ae1eb8ed2a0530f0423450278f8a215a812c793012d408e1eb807ca0430e4480fc8530a2140762118f46a03710241c850198bde07c280bc56108d1405603b8079020a25b2809c4eb00112d4601f8b5113213e0e2178f82a02311644c84a2b80b62962431c3c500f613141d546278d0e1afa30fc61f07de189a3ddc6e30a7a28aa2abc1190aae1eec431500f81fa0462806c34d0e39402e271840b100140261e3806112ed401e37187650e2d401634586c2a0071b8446a50018d1e143437a4f1780ce3c5a7ffc68f05ba1fda7fecdd10de2375a7fdc061075612fc03b47b9822a1ee43604ff98e820d141b54ff786860daa7fac41d14753fce34487471fb93fc63a982df0d822acc1b54fef8bea188a7f6c6e30e653fae21084669187138c461439d89de1154202405180a20e727f4c54f08c93f9e2aa864f08c93f2e2b18fca9fcb1ffc28a85eb0dde188a7f1c7ff1fc321cc30a487b809221ea47ac8f50a8a0d843984fdf8fae1fca7c4cf8914bd3f763608fdb95660da27ecc48909263cf27ebc4f502793a4e22a8e929fab0f9c77f850e9fa71ad42f04fd183b608341414fcf8ffe20d27e6c0c509ca2f523e7c7cf10f13f2e384851e873b167c1ce4fc98302064a7e3c4e510513f1601e87db1df93f0e00e807a9f830ba403e4fbf89f605ea77ec4131df93ef62fa864483df06041c987db03dd3eee10f864293db04844f64fb784063eda7dcc12113953ede2f68faf1ef1002604385ef10661f143f280089f6b10a46a34ef79dee064a798c43d1e613ece440816f82de02ba004c009025d3ec62f781f90c263ebe47c88009f5b115c0574fab807a15ec1ca4fa98bde1ffa7d3c4af07553e96023814d01353e8e1ed807c9f4317bc4144f4387a63d0a7cfc92b06ba26420b8c45702e224aa7cec077023a27a27cdc2211f3317bc0f74f9783c206927cac3c51edb114c0308f6c9f2701841c283c51111054e01f8152801300240f7415382a6026a7c8c2d90d81003e0c0800e9f1f1f6c1c945c3895a3e2c2e183b09f1b0f0c4bb4f8b870a0f0c44446eb8dd60d6c3984f8986b204f2783c03b1e0d3e1e22b816b12553e1642686f29f07084c04e4f81845e389a7bfc4ff09fa162e2c5859b0d013c6e77f83e68f7f1efc78d4f7d87720e5a7bdc04b085221ea7bcc57b1dc13dce02d888112da3dca7bbc5590a3d3dd61678f73823e272a770c5ed1dc13d960228383084e28ec1cb858b1d723d9424b49e983aa27a27b8c125023a0b3a7b7c4410ffd3db61d588a50759220605788811e193dae2478f3c94c7016c5314f6982de05c4167488186ba22027b3c04300b63b627b2c4ff08093d8e064813c8b0f0e5c1cc8587092d3d862f981ee9ebf116405749f982d227e27aec11f03513d6e79c87d10395048e0918f5a9e5f01047974f5b82360b3a7acc06b059d299e020849514cd1276215870f093a14926aec08f1ab93d562178f469e9306d4122497788a225da7a3c03f01353d160b1884a9e87109c2c98a3a9d4b010c7524a5988b229627a0c83f07253cf62fc85f70d013cde0628143111d038e01480c3033e0a440714f3583f62a762f9818115393cce4fa86810bf21012798c5f310513c2e414885a81f3109c78540cb819611f2079c0f9002a03ca4d5c4fd0d011bf6215861d0e1e1bf44fa89ab0d013cae21585910b0a27d429185210dfa2a0a719c1431c653c962fa820d0c413c1e2088f069e4711644954f1b90b614da78bc4531e193a5e0228e969e1f0f4403b4f0b8b3e28ea783c48107213bc61098f109ddf0f3c1cc4edd8efe1df437187368f2316443c84ecb87d20fdc3104ec98f820f9a75ec5770c413ae62fc85f7092f122c24b86809d6f16543104d47808a12646a34eb587a20e62710ce211ce93ace024820b01313a960f08074955f00ec5574e9b88f2034274bc3bb00c201da4cec7271339003e00788229d271c9c2a24e75818a05140974e5f821204340174e33818a04ba713c0ab1d9607ba302c6a7093d180e240803b082e1814301851510a629d2710c7bd14e9363600e80769acb06040f74d5f903213943ff4d5d88aa3bc26abc5770731351e1e883969a5301840174d2789720eaa646c4ad075100363ee80850bde0884414800d03dd2f562f78181001e20ca5a8c3e901352cce2718aa7954e07ba55ec84f0a212ade0d48074955f184c7898a74954f1f944194aa38852012c04d4575830a15d254ec22f03dd29f6271883294f30524019809694eb12041ca4a6b808a01841dd807880173b3c272812f00161ffa098c4e5018a04c2531c04303b201d252fc0c90275296611e8f0c94ab13ac42545758b1216cc2ba4a4d88a6019c05a4a498b7207024d0c5ed044a18da4bbc5b70759000e00180aa92db07440f182ce9297114c03380ae91fb076c14148c7884a28ea453c4151e0d229602d8f0a9143020c47e484b8066212a18dc68b0635227e2b3846c912f11544a5488f810e231a446c1f51e55222e0a18f429113) (ReplayFast.packedGroup 6 0x2a4c0128023152d009600980eb004a0bbc1aa837b011a004c0758025108a266469289e300362a4c20183f104ee25c43128a8b0c1607b46da40258026006c5498a050eae2a2a011c73d1515004e0468cd30026372c04580b718a5004e0128971041200944b88013140a09dc4a782110225004e009833f068a235a009c02512e2004c4df802306522422011c023002626fc6dc802512e20154407880d0f6a213419583111526278c17e900114861aac7f88a8f05da134425b82a511a6296c06982dd02290156127836c8047004c4df824f004a25c419583111526278c36e88d5100a20341b6401386ca093c6dc802512e222e4047808b0102023414282d306d2203c40587f10f1a004c5c68d7f187632ec1088035030201546c785ef0836008c48482951526185c18c887313c61e0446a80d50cca3d4214ac2910dde1a4419a8f5105f603543c14023862e0cbc4f190c71525004e12782d306d22034426880f112a1fc41428db9004a25c445c808b010202346c28c1916ce318c1088055194e004c4848317065e278c54982fd0d221bd47a88f91082e13940628039151e2f5421c8d4d192d004e0a080131ea23e4406e80d7151e290c26888d280270a44045801300461a2c34b8295151e290c6168e1d89a203ba6c2c24f05a60da440787b50fe236140a18f510d161a5c5478a4309a212dc4698a5b022b03fc08a4d85849e0b4c1b4880d109a203c3f88db9004a24246c281c312e20c5c19789e315260bf434882970de63d4437a8035083629e47628fc89b0b242412782d306d22034426880f0fe20d946dc802512e202344a790b31516435c5478d4d04220c5c19789e31526361417e869108360a5c7a886f5030229e476b8f989b0b347c05c8eac9a9b0fc41fc846b09a611b2638c78d0fd9009620183f1011e022c012801303e638dc6388d8521be38740d390cd1b960814729829f1a9a1892866c1f31c6e437c8668e1ca1bf38dc0458c7103e6100c1f882070c42394a71bce3707e2100c0f986209c6f07cc04590df1c6e438c65381f721c1438e0f981f921c343346e54d4d865a35340a18908a1bf07ec0fe8ca69c6f022c71b8e1d03fe318a86bc2db0d161d747ee417392e2435c0b950dd8d0a1b0286dc1ad0389434e3488f50902b0b7c34286dd06d6205437948d793c6349454b47b18d160a5a0b9c08b004a004c0d38c3d004a004c4b881a721a5044e047808b011a0874139831d06160dcc1918999137e278c48481ad068e044c49680a7025232da089c2d5050a023c04688d702e6296c07d81050d663ce446987b101ae044a86bd0d7040e43660fd8db4a1af022c61f90d583fa313a869cda121a307fc6c8484b89ca212a867c20703fe3862866c0250026432e0ec81a2a19318bc3a586e12019431e36e88d4a18b0d7c39a50c38e821b6435748e584ba09bc13688e4a1831d5c1b848e593322814472894e9aaf355c7e450bf901622b438e4fcd80723f3285ec8b715560dba7f8c6851fe142ee1af8feca17311fc1ca50b78e1a148a85ac2c9049925de37086ae8ff70ba4354819d0549015e1df897680ab015402b87faa167087c14050b18e16188a857c7150c4542b60ff90ab8836025a415c81d105540ee1ae903aa15301e408689e8900701044014ecd82c6223c7669054a14f0bd416750a582ba427238fc1810e3d428e3898680853b019c01741df853a077c0cf50a1895e16fc167509d8092427284fc049042a027284ec215014118ce21190648a73019c41d853910ba0f943194c8d889e323284dc06100f1426622988809f9f3f3c23247838f061f7c0f85097824201f24d7c011135d425631a90938fca220a848c4470782423e03083aca11b15b42e0508b80b611c20a9c42d02a518e614f819e8b3b019c4bb458d8b3a1634340453988a620ec41a885d105a14e429a8161094202d41d8821f0b5618e2844c04507353f9e21b84091e0e23a47f34953811e13fc1828952a10f1084235487f883a21fa77ec03d1dfa20843c388f90af6104c0c081fd0bde065480c861705220bec3778338a10b108c43d50658aba419223ec3d7007e111c7fd847ca1072644840cf9f2075231e1e788c6a0ff0f4c51d50438942410a80bc41f202d40a62238561205141f62ad8468a0f7208447c860ea0f3159c23750778b2a187a23ec4232051033e067847ca0eb0e141dc8888a0e71c2c30f41d786ee075c141507189de3f2e2158fca894b04042524f5980d23d62837c429072d41b675383b51d3941ae0e289810d85121623a8484a0d3019c22983aaa0cf20c4449495392a604f2832c44908d10e9621f83a4a0c71c5438985a0a0c3145c3518716a0bf150482ec3610e69336e66d8cff0af6345a7d8c42d02ba028257bc4130812324a0bcc289051e05e2408c81115fe118457b481188be118c57c47eb81123ec230cc7eb1021184630883df0c312d2659d8b4896db1b243bf4b4997d22db405c8b4896772cec05b80bd16e52cee5a980bb1675304e63f80bb1825416e3cd809698f316144fa4c17a0b631e460b80bb1925416e82d8e67017233d282dc0bd016e343282cc109005d321682c8c910812321282cc415081e39fa82bc52d0949415602c843f0155414e05b8cfaa0a31a2c7c8504f912a2212826c78d1145412e35c86b70c7d412602680ee945f173451750478bda)) (q (ReplayFast.packedGroup 6 0x7ec5eb50e789ca051c28950e587da0ffc31150e38d721aec03383b0a03f407c7834e47812e20fc1c84e2b9c8e07ec71550e18b5201f23decf070f7a39d286fc2110e2a187a86ecf07107e29e286bc4370866379a866c54f0aaa381a865cdfd0a9e3812863cdf9029234ea7b9c5a91e2e08e411a894b08a60e1402d808d00823cc44e58903023e3dcc7fa8fab8d720ec22d4cf170472252c2298a2b00b6079c0f185a900e20eb41d58917021e3afa2d4c1e303ce3c5c11c82351296114c1c28a2b00b602344818f6d1fea0ec435c85a91f55430e1da8de2a16b084465350af977a2efc7b850a59b3636bc6fe8f6183023d82799c42b1e654206215861d07fe147a83acb9517263dc265dc3e9197541be6cf81fb1b6538b671681fb1c95416e27587fe9edf138c2f98f6ea0b3298c0928fb388ae016c7d94eeb80b60104775505785120a2c19c5047851e0a2c09e503f886e34fa817c0af02ca2202814c457201705ac05748db8a9a236a802c01d015d400e064814f009a0a7c07b49ab89fe26aa800c019005a067a7fdc66d0cf216927fcc4890a492c6638d8b189fef057c1984ff58d76043c1674ff3866604d419d4fd38d723f4a500c44114013eae02d808d12da01c482c4fa38f0e416a7c8c6a10b493df61eb90869ef30ddc1414f7783ce3e8a7a2c44d10193cc608d89ca9e4b0a7c00b445d807a11722c3c3cf0b0d229601f88a49c4300ec710400d83f20032557c417155d002e043800a822b3d3c08a48158ea6205277bc4eb1e893b6620690469d9b0f147fd4ec5886a402a761c0891e61170e22785c28c070f9430149a18c9a268261dc20d18753ade1ec8eea82e70b640b94ead8e9e4372750c20d1d6d278e20989e294eb00ec53a431b850a0c6a729c3d91dd925c62178970876f10741db4e37887e40fa57bc41515ed363e216902e9b0b104c7d54d7f85b2401253cc41914f104c60a281308343104c0d083929a9b10b48524d25809641ba2bac5fb0ae9241634d890499770fdc3114ca7885642ba631c0610782242261dc42b03ce010c75b85951e4a068c0c1818507ee0f6c00f88638bc617a443185c8985b0f647694c19820a05ea5eac56108dd2e3622487b096cf111c1e0846a94b7084452d424b86a2092a54bc71512ed2a4e3268634951f078403e453789c614da545c4470782421a543c1fb154d01fe090807e93db01044f64889870a22224cac9950c7d29b602190ca942315b42e78a1094b7079c13d4a45878a3cba31cc04d0c71290e1dd8a3a944b0f347fa4a05883e158481949e384063de24dfc42b0e2a25dc0bb899989de3dda4bbc4f502aa14924b8c21b0139253e0ab8f46928b107c814492d8a9a40ca484c0431db123b6020805b13d923961ae824491c7010c76a48d78b2a068a469cf7100f5231e02283d31dd522e602d803f01362d441f49080915f111c1d548a9876a3bea451c3f5015d21fe3e587de901b0f5484347b1884211b23c1c0671f191bd61c38944876f111c1db846a8d5f019c83a46478796166443f46418702138c21d87fe8a67164c463452d89c6145225bc44708d512ce30d851e88cf01147be445d9dee0e4a1fcc04701410fc62718f6e86d70f34189c41d1da10bf61128ecc8557016c499903b21150a560628ecc82fb191c1fb864082e71ec41899050823310bc05041158e6a23c41aa8336810306c4316883c804b1a1c011c2e30d81006e17186c48027006c54980130e72008c5028081152e34943b189e3151e009416f8113901e225436240818026006c549870b0102278c18c831502e502060118a05068a004c00d8a930e161ce4047808d004a1b84405878d115a400c4bb871d0a4e18a4040899902260454496835d216a05f208ac01b152604a4484832d02e5044e04089990dc2004c39c8023140a0d14012880b115a1c74314878d2006006c549808d065e2a2c484862b02522a1c49681bf06ba0932040c6e100261ce40118a05068a009440588ad0e3a18bc54540558c521c72012c33f00362a4c0098739004a0dac16989bf065625c41328a8a804b004c39c833f06d9006e0098739004a0154502876b151e1a14040801b11510206012801300aa28143b58a8f0d0a2a2c3b68a6d1a4a278c36e87390dea1bcc285860b12120c8c4b84055804a34944f186dd00261ce419f805514da044c46982dd06d63fc4407880d01022a3a089c055004a34944f1833f02263fc4547411394da1bbc009840107e20fe436784d109b22a2c521851f144a119c283845d1d4102063da884d1d86290c25b8a5b01fe046202ac02500261ce43b4808100aa2a3c407868501d72254360402580461bbc009877b004a266454b8023140a0d1436c80130e7202342af8081148a24b402a880b115a1c7486186290a66091c52d824f096612f45218ff3151d0156009855f148a24b404087391fed009654b8023140a015404080251ff1020616f82dd151e135c46940558026008c377877914da281454b86d90e72015415582dd11a613442628a4314b63b0c82b8f1f114501560118a0504b2004c01186ef0ef229b454b8a05068a1b6439c805514860da454b86d900261ce4406884d1d8501565368a97140a0d140098739096e296c296836f115e1aba012c80b115a23b454540239516008c47288e280470de4009401b912a1afa009c0130036) (ReplayFast.packedGroup 6 0x14be021817100b632441ed8ed483bb0f6c6484197865206920c9c1711926301401f8f951d2a00fc602819703ba3aac21e8ea707b6261484188b90386447c1f4819283bb301422c908307b63a9a0cbd1271d4d05c62ce863518ae407c0b881dd032e364a261c4e51db1077601f8efb007a15ec410878703ba372432585ed034207cc04c809d07d210b40a88157125637046b58d2f02c21ef20eed011043e360c6d341978b3a18d462b901f02e2449c6e241718cb210240b881970242077426190d716a231dc1ed8985036a087c32c803f0812444412282bd1f3e22e41f4809d03e60544382881b106e21f423290cb0bda18dc88e852f1b39206e3ee881b214a3bec7838d2a96a3016c5a880ad02c205443824b198af61172382d111224617bc88e8d2b1ace1ef46cd44c388b240447cf84c283bb065c08e8125081219640b8912718ca1c1458c81dd1e912c6601f8125023a449c6328121130a135426c86591a76382c7008db3007617b40fc81a10aee3e1c1af83510efa2c627c3c245037608540d14b199c1a154c58c4c659762444a0cbc4090cb205c401f805b00ee0f6c0cb8c7700b62d444c880ad07d205846324e998af6367a632d11102a2253c88741979d32016c01f8075039e065c382824503bb07747cf4705932207761f4909e832f016c01f8075039e0774204808d08b240447918f9f043e05845d88c6513f204240cb8705221e055c0774705807e0dfc2168f47013a05040f98d771c02404c6d94171807e016c1c5808d08ae2644892817118ee0f6c84186710cfe240c88d8b8e8987087c0588f7120ea1f2c5c741718242115c4c8892b02c205c47c3838b011a449c7f18f49048a261415f81bb09aa130c2678705221f35dc69d87bd1bf13f8e8938171007e016c1c580b1221e3f8a893c3db03c22612892c03f00b601d403b83db221f115c4c88bb1221e31da891cdaf1ad21ef4696511388b23c8c05889f9222544862bd8edea23f115c0b8816f13d126064c086c0a23b00f42bd82030341446e2d3857b144d446626a84cf0a3d445e10a90048e0b00fc21684ef1e8e147c2a2832d146e1b8c0d287050b421bd42b784049d3310cc21a8e98a2273e7c0bb892aa03f315c2ce8e092226380c5db840900b60f6c4f688b91a7a05040a88d7909d644446fd84810a9e407a889cbb708ae444a88ac3db1309444e1ed9082a22310b40ae8f46a21f115c0b8816f18c940160ab8098832f065c0cc802f07d602727f1c0751ee231ee144828d0ce219fc2d081a498af315c6274c6583ba073c1674c578b3a3f8c8828c57007a15ec8028c7b0c9617b40d0888d18c9401677d88210f0e40148084f2f87b63cba7f1c4090b3a44147f1510d83d201f2885c14f027944260f080431e4d441662690ef83c2010c02d8f26a1c7041416748d387b6234a802c21f1b06319231ac05b011a0e1431a803f12063e526c1c5ef03fa359263bc21f1b3e1f2c6d94635989e360c229805b0b3a401462b8efb18ee40241e383ad0b5618d2802c59d1b0610247f1cc3d1df600f42bd8821179630fa76fc5ed0341393e3258e6e8ef30d5c12245438a861de26c1c38521de010c7ca4be988a6438a2cec59d0d6a19d433586b907660e2c5f48b55130a300c0f085a70bbd2f662bd841317962f625f4c6bb0d720ecc02d83af076a2e825e5c20311f217bc88288a4936f115c0b59005027d22960fc8ede8b3b16741d989b7007e26140e18def03c222946028d82914b0ecc4db89850b3a37bc0f081c31fc620843e688a517d22f2c01e857b04063f245eb4d83a106360c45c49b78b3a324463a8c9315ee3f8c41088f9136e316c01e857b0406393c4728c69220b1e1c3e68fc904ae3592727cc930bde31a22cece4f0b3918d6410885d220a31ec32584370bda18d2882c82111f231444f18c3c9fc722947278b53180a0ecc02d803f130a01dc4878f47180204840f08b7f17963614240815d17fd393e1da8b9f00b602341c28903007e2cfa724c5ed0c9a3f8a066c105019a2882452c59d114a0ecc882803f130a22e484181c303c2360e21883e908ae11640c9c09d03e605446f88d991b7e064c0c08d828327064c6f94d83882639246c18e4f010e13ac7db5107848208fc7b8500b88ae016c80545498e4e157c2a447cb840617bc3e54fb786fe3eda882c59d188d440e02081211c8b03240a780f09b0307542dc85e6936f016c1d988e28f9f1c9c4db459d8f9e115c2ce83b30716420c7a547cb8f9623923e7c59d114a440c1d9908308b210c445c898503c20ed40a88dbd076a37941da8d811bcd064e01e857b13c61f3c0c94d81876a10246cb85ed06fe278c87d88731c8a416c6c051038b3a0e2c7a550fb844607e487d47cb87c63592003c7cb000e064a880c0c9029a03c287fc15701ed43f6064814f2091416e043905aa1f73d841f189e28b3b167445248e58af6080c309459d88a60ecc03383ad0b7616744a588e51e2d43e67b890f793d201f231ac635043e3c5a452c8a508a643d68618dee914b22941d990f52106324287ac3b3076a3224841c05b007e420a452c3b300ce0eb41d588a5189943ce0a88098a1e305440bb50ef811a016c0218902a1db08e4059835304fd222e44590ed029235ca876c88b1a4143ae00b83210505439e20a8037028e439c780809682df018c0b750e99796)))) (q (q (q (ReplayFast.packedGroup 6 0x29410481d922ba18e4729817f22b5029605480c322ba105401b80831d320e4c411879d012e33346cf839310320dfc6d98d3b0e0a0604052819501aa1e02095c14f14bd02a606980c322ba105401b80831d320e4c411879d012e33346cf8db3072620843c387cd10320dfc38285ef03023f24054822b180e1ffc0ca90190db60b543488f51025631c446a42278892152a061d15d044e0f64237912b08b6105401b837f0106093c8b887a70faa3bec2bd88211032208c3c3879d012e05042b287050bde06048948efd015202940ca901906161ffc3c0812b0186035409e8d208acb00dc69690dd1b5e107c2b28ed11b723b7c6db47d59a5643742b08d9a8f4f32f40608cab197e15ec3d3870503021f5422e8195035a0a4c0e55171844e01fe1ec807ea2df0dcc0d4516d8d721ad42f34227844e45742ff8415006e0dfc041916d198e36646d682411a6a3bec38281811032208c05281950f3a1e0406a8096844f034c8ae85ff082a00dc127916d198e36646d682410e0a17bc0c08227180e11740ca869105aa3d447ef81caa2db457401b80b9197a32fc2bd85ef225206841bc865519a545ae1ed9026a2d30de4141515d83fe36cc8a9915d22cf0f6c7b3516585120a340cf48fd86f223f28b1c3d7212d45760ff81f322ba454c6d9916183b2010c1ec8e531d6e0a0c0eb846f00fa067c02f805d06e60a2416784d70d72179a8a9c1ff22a5457e1eb9064a2bb07fc8add157197d456611d82cea2af02e46d65155882a391c1968520a28f0f545ea417f8412451c10f8037082a05fa11ec23d229e368a8a9c2071b2145462b0846ca2833bec4108787043e453c8a08db2a29f087c11e8d831b6d43b686e8d9a9edf0f5483c453f883e3cfa29bc5ed06fe10547b7844d01060efc4a58f17096e445c2378161043e107c250853f0a9a14dc77d9141103236bc1f88db08a6f366c6ce84e308823c2c29b4f6f889a020c0f9820703fe43b46c881db04fa0a0c10f823d046a2e545c98db703ae0de42f682cf1b72018c0b78649205e36c47b78d68896f0efc25b514d87aa452e2ae846ea293107c7ccc3d51da13c760ff8cbe809b013414f8f250c7200a40c28f1d01ed05fe31c8f2502fe15dc7c78f98a28f082413e51458aee26ba8a1c57b1b0621fc7e451419df61f6c7b04f6f88823dbc500513f8e7e119289ec4eb154d41ae171906aa27715ec60351398aa6119241fc41514f220fc53a513787e2206289ac4430ffd3f562208fd4a24f1bc489340e7903e1eb407345e58b4e1792899c3e71e6f3bfc28a4ec9810613ac7648f36a26301841d74f8b9f163234008806900d61ae40cf81df05120b3a7eac6f10bda1054041837f0aa2138c1f88fd510e60e34896512f843e41526afcd5f1e0d44b62f686490c1d05f635b817ca2570fd41f6846aa25315ec77d88210f9a1e1c859cd8321663f22893c6490a5d42862bd8edf8c923b7a792c2091e491b4635a86b70ef9185e228877f0ef61b443948f59075642841d645058106208440c882311f21ffc3ce86170a0a025a892c5ed0c96185284dc5ed0c96184a2a3c3c72135113e256844f0a8d448e2f485e70ada169a890c6cf0bcd42ce0e190b2a23f0fcc1f5846ca23700dc20a88230f3a025c40c808306fe17b45e68505180d2a0e2498a82a22f019c1d54e47806e147c291847f0282391a889c4f502aa148a887c041055543f614f90fca20f192c76f4f41812e15dc7a0501f8286407c81242419be215ec6cc4171848205c46df50cb82423a925ecc14911ff1bc447f45f180b6238a0b8c05b048217c46f783db02e237cc4718d9921f636b20b8c24100b62e945d1845902e2441c786417188b209040b8805b0be237bc1ed8ba51746081420a803717b2025c4f680b1015e01f469a81e9028627e46b84bd9848205c42f8805b1bde3a946cc857b082a00dc5ec879a8be309046f844e98be213a43ff424184820ecc88790cb08a6016c1d584af075a2fa46e285bb12963c5c5cb835d21f1443e12083b5219636f240dc6a10b4d090602d8171006e432c6e382411b92192c2f68dc507b6238c6c9857b040e0682120c45900b610540588f0d17322e5c6d3824103fe3dc46e283db1d4a01f46c981c31035432e05e8170a04f1b3c2f44e1b840207dc70d4e2189ca388280fc44120b5404e02d80ac8c7b18f42f04fe99f52409c73a4611922618427f1c64b22413f1678388531f53139424081450a2123a623288e920353e1e11185f303022a9a7b7c4eb1ec720a443e4ed581123ea274ac4351fd131de3b38a3698cb1c343bf4c5786a20912603c41307263c4c30b40c7818e00ba5f5c5ed07e12f665e58dac979b17b421e87fe8cd30d5439a44ed89da19a24cecdf91e0e34ea31ac5ef03f218522bac0891edd13de2af8575133a1bec27b84a91d25130e04384c28b3b012488b452f8bda18520c9c14d1ec505c62ce817103262d546038beb0a5e2f3477d803d17b22082297d1271805064e0b8859d18ae2e645dd86590a5e2efc2f6911d032514be32c84092022087c5ca87cb03272e448938bb282e305c46df81710b3a064c2978c65082636b46cc8efb007a18d2632d1271bdd2d461368a0e9633193475448b99796208240dc18116311c167e28d828c6b20842bd8bca8a5f05c42978c5b0326167477d8821082615ec01e8bcb18d1) (ReplayFast.packedGroup 6 0x28ac0f3807d048211bc26b89db097e445a071c0e30766016c5158ab7046a08e452290f4956f038c78b90c301c637ba522cbe908a643841d68917922e3dc22f2c70121450c3609f813b061a0c5c14140e38766079c03e8eeb1ece0e2c02d8125023a038c5f4845312963c5c88b888106ba131425c84bf16fe08444df85e90aee17944088b9303f62e3a2f2d0e9156d038e1d981e700fa04740928eeb1ece28ac071821122da09f411a823913b63dc426b84d10bca29142158715119f439428f45e5a1d20ed44678bc881c70ecc0f3807d1ece0e2c51580e3046a08e41208f710ce219fc50c85a70bc5090635a86b90cd619d42f240e38766079c03e811d00b601e400a8eeb1ece28ac78680ad07d20fd422b8bfb06e60de40bb8bff01c60c8c13e40e386f204f4187852316fa090486780e297ff15a4265815512ee0c3c09e4bfb83ce0a025bec3b51bca37a46f08de71faa377a120c24116f92dfe338912296fb34d441f8dea948b0ecc8b6823504720b3c33f8a190bc615dc52283b5156f2ffc41f8b7e948b2fec41f8b7c8a6338b41da8e2a82cf0184522411b865203d2071ce2f03f6393203fc07f0236425c0718d3b21ba37e2071d073212e40c408d807f012634ec5c88df9133a206440f87ad1dfe10540f98481104a1e7c2108bb1176600dc1bf808320de07640218c6303ae0a0c13e8de306a2087c21f9055074a2adc7f281610a62044427084e51c02038c6bb816721670c3409f4b8d8aba2e3284bd0730236152c5c8507382363332457c061078222ba818c11b0f4f0134704411b8236079c3d3842107b212dc8438ed314bf11bc03e821114bd3d7626b85e894bf09f4765858509ae28642f347a7823601fc3d38f5d017229443e38d991bd6297c86e4f7387b63dc403e4f5d8f4e079c08d8c3b0172366452f842b006e020c10890b50e2a09f42f583ff114e087c6d68c079e1235923e3c20d180d1e9e08d807f0f4e32ac3e390dd19911f1e1088c070f8d1e9e08d8037082a437c2bb839310421e1c61d81e7042242d42f587c704fa32fc3d38cbc980f076c2ca90eb20ed046e03f804d02360f642378c071a7a43742b08dfa980f0f640f3807d22da01340f9828304fa0bc41a88bb7035224244e5448f817237c208dc04d1be202e40268cce80ff105401b838b06fe01fc6038f5d022a3dcc2bb83931032208c3cf879d012e05045c8811b1bf2051c6bb8211019236cc0b38e010aea40ac705416797662ec422484fb210e04ec1e0816102ce05b46f1896d091d046e5d98bb102353dce5c883d7210e0844765448fa25e09f208dc42b0422056c38a90df216a046c87285f9091e16327aec11519993d061ea8f25889215747f54edf842241ca729c0a50c8531c61ff8524980f013408a8e088f4f087c6b241bba09608f208dc71521be42d487285f7093a169203fc7a70236076403f906e8237010403f81f317622ecc13e828306e60ddc55b811b20de0b3c0dd86388fab37ec0a38d788f4f1e9c3ea8b91817237ba3eac1e7009a02e46f887d51b32297e0fd8dac939743646d047d58b2a3c923d3cccd009a1e9c3e3ccbd03f632fa3d3c1e71e4a165466747a58df21a02247c48f0a491b6e22284eb02c640c22b2c1d922c5152e1eb8bd48a6f010403c8f5d00f90d5e05c8cd0847b0b3c052828104570d54322417f86ae04f20a5c1e70a8d04560f380d587b6425a060c35902f502a62bb916a814b08dc8ac404d818202a40528f67009a0f5c6f7404d8bfe030410480a5015245740ec804d008645945318f6700b628ac01b84cf023a049426a8e0b176634ec883888121ba15dc1f483f51bf2455400b40c1815202948ae80c11bde422c8a08d9e818302a40528a2b22ba00dc74c91071c1502a6052916703ce029402d8a2b22ba105401b80a9022a0e4c41087cd0f0e030406a908b126611341ec821f046a08f4237807d22da14dc2b2810513b61c1417c8b8f110103566cc8df31b5a3b7c06a90b2818300dc20a915d014a02a408a839310461e7404b8819049e028c06087a50f8e079c02d8a2b06fe020c06980411ee6272c75b8ddd023e2e945d18df3179a3ecc88d8ded09d6052a08ac1e70bfe15dc12083d90bd2033623784d700f902a60528a2b22ba00dc0548efb0af6208488387cd0f0e36dc2f790b303420de432a8e12815303340f380a500b628ac8ae8415006e0dfc5c78da3172202a42f68d2b21ba366c1ed807d00f2049408e80151f6622046ce83e907ea407c6b38155027a0c6429284cb1c8d03360f380a51456457420a8037019a0e4c88388211b461e1c8a7827c819b0294515915d0af6368c32583db15f1030e0aa8114815323b4052404d8412105401b838b009a3c940a08f40814b02a4052820903b2010c8b2915d0bfe105401b838b018602e4066839310461e7404b8141009a37bc0eb828306e634ec86e83d7121211bc0d48561175503561bc8df4819b030c05c80a9014a08240ec80430aee26bc49e8dee81873334054c0a504120764021916522ba105401b80a922c203540bf90dd018615dc1c9882301721e7447e8ba51bea37ac04b8edf0282050c6f98d7103ae0a0c13e8373046e0b3c0668ab682ff08248b08a5081ab0294104916122ba00dc6638cbf0bde03542bb81a10caa23f466940d5814a030e10481d90086068c1ed8eec8153)) (q (ReplayFast.packedGroup 6 0xecc81c800100b628ac21584b5132202bc11a8239099e2fa42d488890af2445c1d6811d1ee212fc25c86930b6a05dc5a9822d09ea12cc40844cf846a10ac1d99039000228ac07181e722da01f44ed82110e2a135c26888ce896b01c481c80010716114c7a540e399220ed46444071896a40e4000807101c63d9c531804303b208343e3916509aa133c2748b5d20b113a66238c9b09ce2bf42408c2889cf153c62540e3800240e461e80712072000402d8a2b0ef62644057821f046a08e40b084e702de05ac2748c2b01c6327a274c0c706fe13a40718c1f183602240c085f309ca2a9c81f8c2281c73c1c3de88210f0e038a274cb5716b225b47b8807d07b6326a273c0c706fe3144623843709d2139c1bf8c3f011206042f98aa709c631223bdc001207230745158001207201c422b8c51018e312c81c8001187e0dfc04485f3189244dc78344e9983e30946138089030217cc59944e798d632642f98d650fb63c1a063c4090822323a038d0390002016c0388a630086076410687c722ca047409280c703df2d7444040c79ece298c21583f50e2a4462038d03900020e2c02d8071018e10245aa8b5309ce40bc0f1812500fa0f6c64240c7818e40e40008c3c818f0004273877b09d101c681c800109ce30f481c800100e210246234071932208e411a805b015e40e4000807102de07bc5a38b4512da3dc4063807c8ef7264411c8235207200040f381ef168e2d147b941ef9322087c01e90b521be17ac2bb81ee80e308e410f9039000228ac0bb81051eee30dc2bc886100e231b22bcc3c521c101c60c0837f010e32840388ca489d340e462644e787ee42d226ec05b047202b41a9828081c730c47b08c3880030004071804d07160e447048001096b11347be44a387ae28121c8c3d9148901c62f9913c800301c400080e30f110a4e0ad8a6684533cc47ba40ed976e2eec167407181da01c40f984e703b23ee4021916514c608e411a800101c628ac41b84e911463dc448b90ae81db01c43ca906e818f016c22b80af02de20dc515808d085613bc4518559137e01d425a80190a8a10142fc873080e3139c11c8235043e00040718415006e0e2c02d8a2b011a08a40ec81e30b52079c038807304e209d46f790d7176215e414987a7018e02bc2518ff5024e1dec2b480ed0dde0a6426e847f072220843c390a5219a439a076c61f1ff6241418384dd066e03b4199477b8e163b7c7fd87370ef6134c3bb457997663eca063c3f31d9632ec35085a50cea15c406382ce8453139c11c823501c608a45318043041a45942bc8fb910b1228e38a842b00b604742679119137e228a2bcc22918760834021916514c6139c11c82350af108a6273821f01c6105401b805b1456229c22b80af02d628547dc822911163e8a50ac0e3133b105421584ef0e2a156472348a789ce087c00080e314561e547dc8def078a218414987a784521e9c3ef42938422038c515871521ca10ac2808415006e0a4c7238097098e3c1241bc21122d108a645390a521ba08a2273c83703ce076483784e6922f2eac5bb8fe71785216642c8f7089cf038c026891703ce3824000891703ce01cc0e881e309ce010402d80ad1e1a115c2518127042209fc65d8353064e0c840bb810901dd245e7dc84e780b63c3422b83f5086202b4071804d145620dc0f181d103ce37bc2738e08906f20dc13e48a7a1da34aa42ccb7721ba2eaa41bc00101c608443c447a7903a26723cac3db00011e2602683db1c1107c60b08d3b1c02295425140019ece000483781f08d271ae448b43a397ba2f6c7b842299a7e3d8469641f1874608e411a80011ece038c02d8a2b100607c46f7822904e22be44088e0b0c9e34ec70690dd0ac637e2114c21f00fa08a42bccbb31ee113a65d28ba31ee10e8e0008f6720de000451583a303a2078c0f8805b10063c3422b83f5086202b40718def09cf128c69d8415006e43740a18293012d128e5d98bb113f235da1d1c0011ece41bc1d143a78e2a444a1d1c05b1006000469d81f100b601f4786845707ea0fa421880ad0002038c20a8037145643746f78293012e050c0828df91aee05a438a89bf0996444a149c7970f2a207441b839108fe38047058df91f963834327913883e3000407187a68003079c03e8eeb1ece038c026838b1456000410f8235047207c48b682291ee108b62f485e3098a41a450c4229882a00dc041837f16ea41d48578ba3171e17cc0c0843703f6359455390dd1e1213845d4842b0e2a229a0f8c07d04822edc7b8400183ce0004108827c8003038c0268f671396038c026805b1e1a115c1fa83e903ce01e400a8eeb1ece28ac69e800115ce437420a803701060dfc6da8da11c1e380c6fd85f31ec2407c7848d79114e055418c813c80030e2c7b381e70482038c026805b1e1a115c1fa83e9086202b478b807d024a01e400a81111dda3bac51590dd082a00dc041837f176e36d46f28da11c1e2ee45da8e031bf617cc0c0822d0452407c6bc89f9038216ac0008141027a0bec0f887df1e1220744538391142a0c6406e8aea8003105401b808306fe025c3c98797104a13a43ff87ab103a0e8c1d384e707260e4425180010d2615e406f885905261e22071c38b0766038c522844d210e3d9c02d8a051006382469d8df920de3a6441f4a45a11608d422690871ece) (ReplayFast.packedGroup 6 0x2bde1f98f0c95d7019c22983ac853b0f0c2db85e6851b0234146828f070a0a721cec5f508560e72573c00102e124de1e789368473023411c406f96be07dc5ef406d80de01b401749d7884e164c30e44b3842e16544eb41a18966068405e8b3e89670684127845b096600fc05d8b9b16d225c40b84a458c36169a259cae70342016c05d8b6883432e5c57b8b6901722cfc0d081d11735068657b8b69172e02e459f9039176e103450a8b9f09662e3c01f8439010a22a41da881f1dfe363c10781a1175202645ba8481148a050457583e50a292bde0008b9695d70dfc6c781511752357c5c14a1581162852573c08b0706012c4814ab789323492543c3b500fd12ce10584b2942b00fc50a4a2b82b628aa533c2bd05820a2c14781391f7e411a531c20d0965291614582890dde1bc45e08379066512ce0ec84b294571c5482b4a15851a0a3c1c28d28936f13ec4db423980b608e24c8c21b023124ae0ae87150436415a48dc419082a39f248bc5911e650e6e20b8873109e184c288857708fe0e6a487c0c9060a442a47ec6a90d0123d60ff8da8919f164463c48a7808e0682063c415018d22262bb8888914712441e78d2489530fdc2ac84a911e9133e267879691130f3c8134881841223f206fc7ad01bd2166367885890bf158c384842b21023f6430e485986f231921d3c42b074d2046384861e8ff7032488547db882e449a3dfc6f122591e2620b80891f990d6617181c482d31134772400182d23d9c1e8800102d23d9c1ed8dd482d30d6402d8169118e2eca25ac3d114750d660b48001173905a6000805b145602340b4835904722fda1acc05b096a0d643c484b502d228ac0e88c508f4f13ac3df8e328f1305a45158da302d228ac69f816914561e240fd8db68f1328ac0b484b5006a011402d878907a226cc03c80771bfa070c0f1811d14f222043cd83e90f9a355a3c4c169145636da25ac169145600046ec41698002016c0468169173608e61c18045120505a60b4805b04720d661e88802847305a400088ed1ba908d604485f303022a1a0b4c1690f1207461078f1082d305a4212844d03a212d400083d7210e3a2a0b4c169096a31320f8c7c510bd05a63d381f103e6000402d82351e1a02b41f48d95008a0f444d9901500f20e640b4835906a61fec7fb42358002016c11a82390f2a36523d3c1f103f612d46d941f1896a31343d38789096a1f6c02d80ad1e1a115c207804507a2405416182b503e11f6e02d823504721e5602283d10f8d16a62f990951ec1074625a8789084a07442d490d118bd16a610381fd18d9109602283cd0555074625a8d9f096a1e243ca87a7189a10340f18fb303a2016c21281f1015910962d481d1008a016c10f8239084a0ecc3e3cf7100ed1e9e25a8dee8f2b011402d83d100f11096325840d086e17b404180351bc636cc1c081811ec22a9c3c38f0909c21e6c41d8873012e11948928141218e153437784250a45137626e8c5903fe385a26ec20709b91e2600084b51ba91dee4b1818f12e513760fe8c66896b016c0f383db00fa01e400a805b024a047444083f51f6613747b88235015a09f4140817706460c2c09e43a384223de20f7c0350066350a0d0c20f200900c60fe8fc88003000401881ef1b3e00fc02d887b1ece298c1f483ed121e068443d83e914c624ac0828f9f21e23aca0d0d05909aa246a000c1a10002313402d839183ce3c9a0d0c0310002010c61e4031834200fc02d8a2b00620e441d980790b52079c25183a31d51128e1da8e9e87230e44251803114561e244c8821f0e0a3942018c1a1007e016c25a83b300f200c41d1d03504e2422a018c1a1007e016c25a83b300f2079c2d481d1038601dc018906d0ef6087c11c84e907451dee0d0803f00b61dec78644b5834212d481a908b04e20f5c4c244b583420e4425184b50f12264410f87051c951e260d0803f0ef70fa4349c20f013912d677d8819007e0dfc2bc81f303fa026404e842d1b5e05442618d6889470e44251416f88ae05ba251c0311c110f8e24084e320410e460d081ef83ce44520d0c1a11456000462841a1806200040d0841308220f8c57b41a1871606848458391043e128c25a81ef0766000403e81c318da13a601e81fd228507be4998105089a000409281ee896b00c40008ca289470684845821f07160e4401880010d250f8e2518c9c834300041f181e7192200041f185a903ce038c01881a087c7000462384e9076601f4092811d00020f8c071845303dd0f8e27483b5076601f4092811d031200c4000838b04821dec2bd8789043e08d411c84b503fa360c1f1909a8f1313a41c580011e2e3d2a3bdc0310002016c5af909919151a4e651870518d913a600084e9188d06860d08ca28af300f47f144e9800213a40d0c03d0c9615ec2f681a103fa30fa274c0010062313a25acb47168a0b3a259c04322c900c60009039189a00c40f981e704fa08d426e800103ce40e41ed916d00fa2cfc7b841ef80b62d6c0f7422d807a3e3c7b04031800240e4018807191da3132018c071076600c42269086806301c41d990390002016c51584b3018e12d44c88235047200c407185790d260eb2018c239046a087c7b390390002016c51581e722da01f403c8f71006219fc5a28b43167a2d8c5ab822d1ec212042bb87df099f20741ca44b380e2))) (q (q (ReplayFast.packedGroup 6 0x19f48958ed11da604fc20f80ed17062ea42f781ff028e416c812467d87ae2e8a126cb97174600047fb80910cfe0afc20e836b079a0edc235912b0b9211242a58fe9057a0afc1268a67058205ec5b4867d057a1cdc5d78b83177a2e4c0b18ad89ff710741e48ef29fef074459f4fe9857a0b04145828f009e05ec09f815e967317fc10e4b25963a2ce45924b4d969a07fc5e84fe5835e07227e6c7d9113a008a59dcb3b1f9a02f4717cae704722fca5ebc381087e38ba5b9cb7304422f5a7f1cae704722bf27e6cae704722d32096c12d20313f16321873098ab31545a04f5f9b863d7c6e04c739f8a38e40ff8c729f8b07e41028c669f7f0f641e685a49f7330745288caa8ff713ec3fd4fb387060fac31185a6959f2b3c65342318dc208c200dc73900353ebe6b381fd1af13ea61aa876b06f5039e01d8a750902039a7cacf95188530d644588711891308661a8c81028a308262acb99017a2e920c1c043030521c64388c1c963f2c7c1018c549f4700fc04c4f959ba205246984f8f86a60d448094c9d993a37027c4c1d91ef13e1e0c68d9e98bb05c460b4bdd97ba317264ec0b71991317664e820318b931560fc8c549f0b32fc8ab8c3e9f0330fc86a8c3c984b016c1a880b4839f309458f4183839e060a08cc03f023111e623c8d769efb058c70b4ec988863b22298cc4d09b7371405b8ccc88f314c46fc40d18216034423c84da9ef3010c4d780789eeb00047874531828e31321a4c0bd01723302071c53101c50c061a483009ee718bc8064f6d82e23d9e6e28f65999a3d8605d8dee9ebf153c6df4f3f9bda3cce6e180bb19953cc602480989e5b37046f580bb19913ca61218f5f04893c661a981768b5f21bc2d74f0f999a2e4462641838306068a782c3eb07f61482638c1ad20d52b3e1f78c70957f2afc0538ace98271ad435b8774900b14342858a408fcf1f9c60980bd20a51f9e6398e57017233aa17fc2ff1cba192c72b42ff8cb2193474140ad80ca02b20dbc417083632020d9c1b7036508c61a3825303da08c417f88050fcd3bae271854f1dd5180626188731aad143e271854f082212047838819103e20743208eff1072143c3008d269e070f6c4f48e2c9df31bc44614eeb8292103c01983b50902408276fc45900b602c403b807916ae041c853438f90023f3c3ff88f91032183c283838e836706cc0174ec38d0e1b02373c6e70e5d3ab60f080d4899f15ec2674e9f86fe10442ba46ab8d56069a74dc3b500993a5604684591df10c4e1e583129d1f23c41b0817502f61ba4084813c8f4b1a2c8288f851125187e3d28f3d0e06164430f47a58c42188c2c885850f493a162bd8e849cfb0f5c83c4e518be63e02236c55d08d9393e1eb8c8a8ae315c40c34add9d32382256dc03d227519e633686790b4d2b661178add15b218ac56d4b37966e1b02725c5d3020515ce2b98e478c52286245ac62f0ae71c743308887116906f60de8573030d0fe60ab83f88f4f058c3d34e3587924192719c459210526660fe8a9c8c670f5c31944cf840e133a249c493133138be02c87889c5b01f403c805f1ee10fe6217821b07f108fe11f89f89c2b21bc4424b37a09e198246ac6dd0de6413446a4255835a09540e5437186a605ea1b6c3491e510a9e1b882a706d90fde1fa83f70dd9256e345895b20a12c7e7968e1496372c7458d8b37163d38ae03083bb008a3a5c03c84b9142244c2710cf1902e1386e02283bb00c201ea70bc4111fd12c7638c8b1c899f1054267428d851a3e526c6c4170f7d35962088fa89aaf103484d4b198cb22c626a1c4111f8934a632c8e4e9a4f102c74a41d78412075a40ac33f1029326e1c08ec299330a347b64c8f882238824d0c44513411c7e0fa871e9917108c7684c8981923e2214dc697053515261a5854896ef107c5bb4c85847210920f7c03703dd31e611c902c9237103c48d45f187b217c2636c2e31d5929d62088a74974706845d14c0583423012553c089154d14e6220853898d71b9c2024295845e0a52632c44718bf108c79f4c59878a200a1dfc3bf08dd0016110844302c6003400487a1000a02aa549c5ed08822a4a61cca4321120fa46934c3783c2151a005c5ef10aa213c3c3800b014e360a48bc585122d30c620b8c2b8bda3ebc770458f8b1e125a496c4d713b5013e027892c818303045104c29808a3c3a613c0151b1930961028e1a984705247818a78983f3a2c72c86571d1d306e1f683e920aa410c1d24197832e068a5ffc35f0e612fee50c81bf0cfe0b3a5efc015003a01e25eec201040a38d259ccb3716362c8659b8b38963b2c8458d8b3716392c863a1874b0e7a2c8259cc75716712cde3ae8747166d2c763a1873b16392cde3a98b3697b71d0c3a58af0960b2bbc5828741160d133e01b84cf012d2f2610080b719b924b61e4849913a5243e1d9892c89ff13fc487456d8ada125a5dcc21b1f612ed60478f6496ff01841d68a1100f12df60b080c5208126de814816b136e01943bc80b296ef112483e4b63807e25c25afc1bd0ae617125aec1f51f0d2d6e000807e96b31d4c0b941c9852e3f7c0e4429b85ae036c14d41338b3e2892083c105020e02ba074c109026603a474d4b579e1a0d740574b43a18e31322a4c6e105fd11ee22a8548821711ec08580d0967b158c85b4b33889a11b257ec1a117e5) (ReplayFast.packedGroup 6 0x140e20b86f10c223be2276c1e7050501264e58f8080230edc62781f31b6a07d46d08049002243cc1134011876e313c0f9824f1e22375c2768ccf02e2108c2268ec7013e253c008815d1a7a02bc6fd81610f7a243c70b44ed817640d46f8449d8176333a1dbc205076e07dc6da43df96d62fa45d043b7876e07dc1008d910b2a36ca1dbc1f7040207cc1db80bd1b590ede6c883df049e02dc65f8183076e016c226847796ae0912086c10d02f5113e1ff849d1ed50ede05e80b71b5a422c65f4227844e35a211eca0d0b1e3492113c227047a35ac0fb81f903ea30bc1db8d78844f089c6bb442596ae05da1efc4211de90eb61ef8c070f910e9603585bf0759089e1138d67074a24dc6b682151e2a08f46b590351c4216d21d2c2271ace30bc11e8d6b017a02dc6b885f1196d0aae0218c36844f089c6bc82ab1af60e946168d70874b08f46b58fe9055635ec11e8d6b170e2e0c05d8cb7007e0be61ed8ede8557089c6bc823d1ad63d0c6b682ab1ae2194c21b82f91ade0f1c6b482230b5216ac575842485f308f46b58b81170a35a4116c3b5081210dc329803d06fe0224111871f0be616a45ae822d0fbe1e1c3ee85ad0afa207441d887d2036119431b84770a0614ac36f84ec8557089c6bc823d1ad63d1465b80b716c630ba113c22707660be4617823d1ad62e1c5c1803f074a35c421182ab095a32dc6bd82250c9a17b42278d6d13c621cc7b7915f105e35f45008d74889f0be46178529082e113a294c2f9185e089c1d98a0d0aee0e946b884ad1af608f46b58ee110e63c2438f8d68874b00fc1d985ff047a35ac5c38b8308b6103432c80bb08be32dc0b8805b19323b7c6b680771ade35ec6928a0d21060e042f6857708ae184c6ba89b3099621cc6b98a7307e1089e11383a51ad912b61ec8c8a874b08f46b5857b082600f42564227844e35ec50282271af60be4617823d1ad60f4c0258b8717063b7c212422785f230bc214907f0aee0f4c6928a5f1ade0e04025823d1ad62e1c5c1864d087a089c65b82ab00b635c403b9083081a355c51484b908ae21cc47c8ed9164e35d441d852908c9089e2f682f9185e10a483f857714be35bc1c0823d1ad6021411280bb1ae2228c6b984171dc221cc3cf8825105e2f341f89055074a26842708d7502c2128438c822694bf0be4617823d1ad6319463c85b59ae2109605d8cb685f308f46b584250b6a35ec32685ed05f244741e98d6c8b6b08f46b585b5084a297c1898d6c94bf106c01a823d1ad615ec256cefb10422f2c6b44425847a35ac5c38b8307660be46bd90091ade10946b6857b076a35c422590171ae620fc690910f095910961d982f91af61094502c3131ae1109611e80bd1ad50be611e8d6b05f235b421285b5817a35c2212c23d1ad62e1c5c18425095b02dc65b42f9883600d411e8d6b170e2e0c4f188790f3a02f404b80b71ae232dc8878a05111508f611e8d71000232dc7fb84ad20720be47d78d6885f335dc1ed8d77047a35c42568d67207235e42da8d6d03ce00fc2a38d6f076a15e46bd8001196e22a440c88251c6e16ac5c38b8300f201f42f3805d05f206a4052892d86e60a022dac1d10b69170e0308c588b6b30bc0008cb7047a02e46b844ad800232dc11e8d71095a3fda2a2c061078a2422256cd7710f610b46b98f7b1ada3acc0a0820b03b2010c1ed80d51f123b8c03e8d210aee067c08880e78522039a227c8a31ae50ede78a8d66847b0f5c11e8d6d076e2e1c6bb836b03ce12b4463423d847a359c52f8d79089e30bc103857b1aee079c2a591630a89113e1079034876f0edc22745459ae620fc690444f9ada297c6bc823d1ace15ec22383c100c22d9c772841f185e35cc103883f1006348211ecd77089e35ec2259085185e297c6bc8b871706076c3238d6d009a0ecc484807d1da2017402f812507de08f2227d085185e297c6bc8b870c5235dc0ed86471ada01341d9844f121212b603e846f00be24b2227cd77089e3dbc6be444f9aee297c6bc9085185e076c3238d6d009a0ecc22390171ae640142dd85b50c523f546ba85c3095a41942ae801f07da15141048f8b06c2113a802c3b30bce32343678d751faa35f252fcd77200a111c81583d903ce297a1f1c41107c5401684383d91aed3fde05c8c2e9fd302f46174f55a07602ba78ec1710691272e8a989ca95a73c746674ac5810a44d2561cac304da09a45694ac3958a09bc56147638ec63fb263dc2f30da92e3e1aa86e896eb0d748714ad98d220a5a243c47501b6121a176c69f05da0a92366c8670fe5045e07f847501b6129c366811694c71b9c7a78622942b05747aa4737876611aa33fc0890be610f44194677876601fa147c5ed088a20ca00bc1db002d03b60768ba2849b06845a940ed97620a3c5cb80ed0c520afc33b83d903ce0934237908700fa111c496428f972e03b431482bf0cee318c0ec828f07b203344ed424d849a19c45cb83d903ce033489140ed81da2e8c33ec3d7229503b60768bae851f09345cb8a6303b2010c63d40ed81da0b045cb8001057a05ec126828b051e2e8c5b48b9f173628540308c6307822cfc5c7912b172610540fd813f10062e0c77b8b7481db0b045cb8001057a05ec1268ba3175e2ef45cd80ed1c9e2cfa076cb9300022da421f8ba307020afc15e82b305820a2c1478037082a)) (q (ReplayFast.packedGroup 6 0x2c4e3938e9309821df2586c427072d2c265af85c5071200ba579c5f50c7d2bc60828f1895b73a1c7428e2495a700f47e44acf816e371a562c0b71b79297e6c98da71b8e34bc5eb8226940b08841128e4293c736ec05b8cc2911b07cc81a81cf93a6073c637888d18c1274e0e78b1e8c0b01144e9400589d6001217ec0c505f913a630284e89397100474a49c3836a2dd2227c715194e113c567495b89e6149244fcb2916561d4c58945bd878a16f48474711808a0f4c854470590fa2802380c41f22a10ea635d86b907511b7e15c82b502f51aae06e8f508c2304141b08ebe826b0ad415c813502ed18163028af30e762bc2302c7470e822c22274cb0d15ea1d4c58544478e2a2b3a08dc11b01e11006278840107ea245a1d6c44707822dfa0cac38307d6330c0ca8ccf08260eb427485770c2233043028c11006e0edc05e8393198e208447c8ee119a23e6466646058c2233042748577075a0e0c6618195199e104c3028215197a32fc01e88b91df518163088cc109d20654667838319860fac00c838701423ec40ab8cc91956120465f81f90c0a25aa308c3eb0032184230cc5551a8513a61f5801909d23304308c9cb0d263042274c3831986065466783ad0c2232f477d8821007a13a420989e28c23034c388831d0d5513a60ca8ccf01a60e0c661802d003215ec65e84e903460c740d244e9832a333c1c18cc30af61c0465e43ad870a33141c183ad198506561c18cc3070a33140ca83ad87660ed44ad8cc6832b0654119c3eb07e6270a0cac383198606546088cc716b60d220cac21b1451034e65f82330c2213a41c18cc3113e32f406980190e0a18641d68cc10dbe0e0c66180d3113e32f42748611003208cc3828619075a33041098194875b060401e826b04b63f241d6845c832b00640ca8ec7198d24f61fe83eb04361c0a382c1fb12e2304230cc2330706330c00c8619082a10446088bb91991186644f8cbd030208cc30884e90706330c22e81c312f6084410d893d198115e62f781fd0c2508ce65f8383198613a444f8cbd199e3bec41087cd0826184401e8bcb00621c1466081c3043e272c13d820f1821065630884e90706330c44f8cbd007a034c2048393104223e43e68a05197e065466780310bde07f438282db15b6184c2bc8341035a08cc30c90c0832b28146608019032a3e0c6084195913e32f465f8181140a330430884e90706330c01e84090726208c3ce8b6b16d207ec04b819502820a4410885b50675281605e8c11003228144b88cce940b184427483831986227c65e803d08120e4c41089e3979632fa308c89f197a0e0c661857b199e15dc1fe83eb16d62da42da861c89d3184466080d3070a33141c18cc3199a0ed4663889f197a0fcc4068ccf197e096413484e892b70fac1f9846a917f00640108078913f256c44f819b117e330410a893d9822006401080bd127a331a45fc20b1396304244fc95b01a628a4608889f117e278c4e58cc0917f15dc1c18cc3082a00dc1c988230f3a00ac0ce81d919820edc4b48963012e01cc0a088bf2092035c65549e3876e09a449f489f92b628a4608838319860e1466283eb07e60ed43088cc7199a330444f8595076e334c667865712f5256e06989e3182228144ad4a2987d6006404e4a05805a082c53649e39396256e4ad8ccc93970e0c661861100fd256e66081e112b609bc4aa495b84d23302388c02d0032068c380c1e119991aae4e58ccc8b97242c303891081a70ff41f58389070e0fcc5b58b690b9633343558c1101a632ac388870113960a843408ad312ce0ca447d8953121f050c11347018e22034c65586ab182233342e5838319860fec1f58389070e2dac5b48597121e1a0423f848119922b4c380851f0ac2259c663820906911c460698cab0d5630442e58ccf0706330c1c28cc507f60fac1c48cbd0af6081c503883f0b4e332435386a90d42147c4fd89b101b623242b09119198e0ed44fb40d38d5630442e58ccf0706330c1c480d30e22056c66489e3197a15ec1038a0712ce169c194832f0d3626c450b8a130de20b644ad49e3999a008486549cb805a00647cb4711999a00b400c802b0e220a7c07b847f1f2e243e1c18cc30d56304401b85cb199e104c2bb8395104223e465f8ad30bde259c30982090336272c66047118b96333c1c18cc3071200640158cbd0af6281c2d386a70d5203da355c5cb199e0e0c6618389003200ac3558cbd0af6281c2d386a70d521c4487f8caa8e23172c667838319861aac65e857b140e0e242d386a913621a9c4fd80dd090223ec0ae8cc88d5733341c18cc307d600b400c83871a9a427410a8cc902ae32ac24089fb093e165c35545cb8b960ff41f58b6b16d21c0e2da86228b970e0c66185cb1982184438845cb849e243c1fe83eb07120e1c1f98b6b16d2085c2da8a17199a187450785910d02172c1c480190042334c32d874f0eaa331c5098a031f7e241479046f98df21c0c37a49cb84da251a2e5c7210eee172c31f490f997e3304668824704462632428c4d313ed1f2639e8a0e8e23084c36fc07f182118461c18cc3070a331400c8021076a331c75b8ccc8b7f0ff41f586228b6b1bfc38886f48b5b1a1c4e7458f89020dfc288884f10a21ffc40e85eb1d7a29d22bec4e315890e3e1bf840b071d14ae205854f09c63f3a294c4fb0275) (q (ReplayFast.packedGroup 6 0x127a252c9c9139a1d0c4ea42a9805a006446b41cd913612945a8825a838f073415481c68ef71dec0c5818d1381250650b8233070a35bc50787b30eaa282c45eca03074212f44ff489b9c860e0c6dd486593ee175c6b748319ade175c51644a58706390c2528dba8ea302f462146218c422aec3a68a7e8c431d643a08a848b7f0d6c59a44a584d2096e721823307060fcc75e825b0ea220c425286b50b7e13242668feb15fa16d22dfc8650d6a18842df89490bba174c5258a1f148e1d841d08a41097a28f2432c6b5051216d22dfc6b50b7e06d41c185b5057a2bf47a282428c430e0c1c28bf10b6916fe35a80190056250c310894d09ae22f407a80db0b7d18863b089548b7f0e0c5bc85b4894b20c43a8825b1d7a17fc11983fd07d60e241c2889b0b7e3aec1af86210bbe3fb41958527094a0b7c3af875d14ee3b0429e893514c20404519857f898e292a252c52715222aa454f89cd0ec215ac34a8a7b0afe3b0429e88651272299478f84c7094a293a2dfc8310b7e35e4119489b906216fc1198d790ea23af412d8383070e1adc1af86e31fda25043c848318ea216fc75e8e4304660ff41f58383070e251c4188fc912ce226c35b86e30c4216543c88bc517ca07d45e848318b7e251c75e823307060fcc1c28a0f106235c450d85dd0ba61d244fb8af31416280c31584bd1cf60e844ff48318b7e1d4419589b10c36281c34a825b1d7a17fc1c48383070a1adc75d835f0dc6282c7f6856b0afe20c44498d7f14261a6437a89419e822bf23a8c5bf1d7a08cc3a88c371add1d462df82331282251a12dc5bf04661d444a3825b128325743ab895484b708cc72185bf0ea2251c51b86b512820e0c34c89550e96096c4af8be51ea128de4a389590eba255244dcd71141d1d462df8ebd04661d444c68a37186e226a51bc23316de26b435b83fd07e616d415e8a371346190c3ae85d3134d2dbe3a589a28ea316fc75e8e4304660ff41c183f30ea22dbc67586b50b6a19145f28bd104462fda5b7ce43070600841f986b716e216d405a8be517a208845b74ceb9ae235e45074b7187fa0e0c1f986b719d616d432182bf16e22bf2675c361146d1d462df8ebd1c8608cc1c1802107e62bdc61b8a05016a1d446758ab50ebe1d1c53f905f157533ae1198f970ea61d0482f8ab88ea308cc50b8a130e761d4450d905f140530de1fe83eb0bb21872502cc3719d628141178e3899d733841118cea97cf263413789a296e30e241f983850b9217547de8ec11fd52bde1fe83eb07e6190c2e7861c8b7f2bdc75e8f891fbe16fc18582ef1c860ff41fd83eb070e0dec15e83550dda355a57bcfdf0b7e086c721838307e61ae416382cb0d6e2f9c5798245169e2bdc05b8b709fbf3e2475e8e4304660c947e483fd07d60e0c1f986210b2a176c7ef85b508d62bf27efc3830d6e2f9c5e38bd303ea35da7e4c3fd07d617643104f899f92257c7ef8e43070600841f989551f120d441a98fbd128202d43178c369f933f24721838300321adc2da832517ca2f448b28bc503ea24fa7efcfc905760acc2da4fc99c8608cc4ae89550e9e1cf44ac895f1f7f0bcc7d44f7b9f5e3dec4ae4faf92aa0bbc5074f978ea61d6453d4f8b912635fa7c4ce4306f52bde0108af69f030d7c7a44f7b8e9e2562617c3fd07120fcc1c28c2e9ed71adc7a8c6e30de92b661698ad89137226c4c64f278d36169278cc4d900e93b9601680190b8e3b1e482819e9c832a7c3a18aa499ff3a34720822f19fd3afe4d189a70e9e26a2721ce431d7b0e0c6ea4eb387fa0fac31182731add3a4e15986710da939de1d08e769d0f173403c4e858dc635c270bc3fb07d6134470b4e4383ce388600c80211e4d385e26b851e9adf35bc5568aa90ea6283a6c8cd9114f629fc3a78a769c2b2464488874f122936466c88aad0eb62ad26c8c7550ea22aa26beca23146a1d545164d7b8dc635e66b88ab10e8e2aa26bbc98712f61d0c4bf4d719ae21d2c3ae8ab89aeb1d0c4d64d739ae61d2c3ab8aba9ae72ac43a08aac9ae3286c3a18a129adf35bc50b874f142535be3ae8757156935b63ae8a7a9ad7417c0574d699b9602dc6694b8185de2e0264bc93d192d359e00c802100ed355e3c8861c8d27135446c423384661a4a4abc0190042255a690c1b90b911a4e349893d1be9317e35281a4927b24f466980011b9602f4629493d8172314a349c6931bea38341f98c5e8d2724f46e583eb00321a4a681c3eb00320274191809a927b340c0d08bc31279340e127845b0706376c0b88cb781760652645c3db13ed1c0e1fe83eb04221c0a637c2e313011ee607f82e50f713196244851e98b310d489c4473921e11cc6aa4c379cba28146814c2f858617144ca4c2583ce179a603c5a5041a16825e6c27700f9270e02283d11c5922d617a89c2869b0d3412e88b497730b647614b6781b62ca23f7c7ef0d552ace16f8ec315662d9a008c0111b8d2e866d681ff1be1226e4d48753134d0abe3428ff10d820abc44d4981930207325c3c5cd21192e161a98c2497030d445c042518d22062c14b8fdf04a11b3614b86cd0b012e0e3ab826b06d12e0613a837a96eb09645b3c34106d12d7e16f836f15663b0a040c62d01023854330425184a2436a595c89b0d852ca616b90d29217239c479818f12152c9e698890f18852c7e31f81bf0c89) (ReplayFast.packedGroup 6 0x174c26990171135160e1c48383070e146c501874914361adc2f2815d065e2fd45a6896685430cc401680190542160c196832f034d160e05a82a1140e285c346818904be14041988233141e35bc3aa8607140612f428c89ff13f611d42c1886b1082120a2dfca1b0e92283a150c18904be140419880b505420cbc19483170412066c50b89b113b2251c34886dd05aa0a5c3c788ab0dee02d40e6823307060e145078c1f0cae21944a08e5485430cc412f8155016a0734119838907060e144b38855142e16fc15085a110ca283c4a0860b1cf116fe50b8233005a0064199819f120a284c39d85bf143521560ae83890706418c1968bd3148d097e19880b5039a08cc016801904be21dc50b832d065e21540cf81a70d42241438b8e85141d215605a8877142e0734197885512cd21de05a81cd04660e0c43b88cb0b46281c56d86f11d15232e1c18233039a21dc47988cb016a2f142438a070ba622f64a3818f031a28a22e9c5d30bba283c50589f70eaa22f25e2c2330dde1b2a514c967065226c243bc2330dde02d46b78233039a232c37780b50042283c3aa8a03097a27fc51488770b8d28a605a8a0f039a0e0c01680191452307c1048ee5034d28a6119802d003228a443289f70bba0692514c02d003225041d081a50ba6282a12fc25f11f708cc0e683831ff923ce71486f11c49232e1c183851cf21bc4739487789ae3a9212fc331016a0734119802d0032097c43b832d065e232c0d386a11af61c5a465c1cd065e08cc1c188f309ba232a479c32f1451232e4bf875d12f521de12f8876917735bc119487784661b2e05a8d6e8a930e241c1818b031a274454a84c58d52169a12fc3310a92097c194826504660e0c00c802b070a274443b84c51196174c2ee8aad154228d43b08a7f09ae132425e88e10236294c53480db0742354a262c383003200ac34e8a53098a238408d80db0d963562262c38907060e1436584d9098a040c51a8a691cee2a8243bc9d1039a121c54a895d031e0e0c6ca448787120e0c43b4265839a08cc1c483830032008413289050d3616842eb8aad0ec23c8453f426583122a5419489d10d2a099453f84c914a6135c470829b0fea210425e848714d1099613282328ea729fc132c7611559097e2a481cd070600b400c89830ea6097c54a81a70346171c0ed8aad04ca182472d425f8312260c1198389070e0e1448287b30d3625745508d73155a0b6c12f81af0d623cec3b081c513e229fc3e88287067e135c25e8f3911c203fc53448778d36169a3a9c5491306073442a45498662073411985490e960cb4197802d00321a643a981a712f621561f583830032027426e454986620734196832f005a006434c8753034e1c5c3718383130e27542a48a990c122f123a9c389070616842d385d92001152634c81cd0e2e1b8c5584331816a073411988fb0ea6317c48a83310eb21d3448c891d0d321b8c38b4331816a23ec119833112321d5c4884331866223cc62f8915120e1a7c3a980b511f607341199007123a1d2c4884331920e317c48a8753016a23ec0e6823307fa0fac1c18019070e0fcc015829105a631cc45d80ef19d6246434c849f0e2e401c48089530dca247434b80db0fee0cc447b874b1ab6355469187ed03e6105c272878d0a26152442a85ef10ed33ae1488c5f122a1d4c05a88fb039a08cc1c48383070e1bbc3a0891d066a375c79d86f10d3a355406d890098e7317c26b891498bf02d447d8c5f0465034e05380d28ea702d447d82330ea6245462fc75d12211d4e05a88fb04661d4c483876112211d4e05a88fb0ea61ad41c48383070e158457e85e48ea708cc1fd83eb0a46246429287530992245261bcaa915621cec5564c218e8a2aa25fcc755120d2fde5bc85e497e313240784be5805a00643508c5e97a7076c8004bd18032008403a4bc787fa0fcc115c35104552f160c88e2896a3181c4b940b59c8602d20efc3eb0032026a05ac23307f60e0c00c802b03be0c8c18e830b064a04f405a837b05e60bc470a80ef1a062c9a05ac3fd070600841f9835106aa0d4c32280b5140a268c4d6873d1351077e0e6823307fa0e241c1802107e60e140ef837b05860d441aa83530c8a02d450285c9134626b44cf862b1cba195c74841df9d7a0734119802d00320aec15982f305e20b9c0ef8b511a062f125a8c3eb00320c9c05081cf16a12f160e78b7193062dbe4bf874f12f52d461c4838300320e1c01583270bca23ac0778f94966b04a41134a4798e6375a51fc54111e128f61c18b26946f006401580ef099603da26ec4dd1bad287e1f583f3223e134c235495f89ae134c03b489b9d16195473f4591951a1834556447387120e0c01680190b461684150819e855311cc61041cd870607346ea425b85e201ea0e6c1cd1c860aa41798a3707fa0fac12d861d0b220aa40e682f30d6a188c72183fb0dea0c2c7d486ec85530ff41f5825b0c3a16440e6889b1c8608cc1c382a9147a257c50f8790947b07347218a37857a0dea50fc3fd07060fcc16382cb17a6412c5fc824504463afa4afc3fd07d6188c18583fb147e1bb2154c3fd07d6188c0e68233070600641f9802b05760acc17882e70dea0c8c10d895301de2c9c70a425b84b6070c4af82a9039a0c8444d825b070609b44bd89c903162f145e385b492bf0c940e648d78d46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8cc28d819709920a8411987570142073606c81cc854308cc3ab836507120e1c1c289050d361ecc26b8d731496255446c8a9b097a3cec34782db0d6206bc53089eb08ea03fc143833f1e720ac43f688490fee129c4e483a11062171a12fca3915320e3452b41cd89a628b20cbc23306ca35ba0bcc38d14dd0376050890501b32a341c68a4a816b292c06e89c8814308cc1c181cd016a065c0a080d902f2028412f82a10d960cb46eb833115761bc46aa84c905d50cc611982a106620e0c0cb825f01421d044e884dd0ba6238226ec0d9046605e415080b509ae0cb2198c19702820364150825f0d96028405a81cd04660e0c50b89b11bae1bc46aa80d701ba232426889fa865b188450d8a170e7e280a154c2650b7d0a8615080d90d6a210a150c0d90d32097c0cb8141039a0ff41f5838300320fcc38b89530541097e05080d9032e050400c802b0a19028606c8197028202d40e6823307f60fac1c180190056097c18a813d065a0cac05082a906620a7c26e851912ce1d344b74519803200ac26b8bf0865b097c06c82890f1d097e11981791ae6036435a82890d3e1bd40bc8197028202d411983fd07d60fcc50d8a170e7e280c4a9851882f303640cb8141016a08cc1fd8389070e00ac0bc832d142e097c34f8f3b027a14645018755141d097e06c819702820064015825f0a1b387407b425f816a05e419689b1142e03640cb814107120e0c1c386cb066a3cec34e89fb0a1a097a0bcc0d9032e05040e6823307f60fac1c180190d321b8c7b5871705120af45fa876302f215640768b790a42195c26886f6865b03640cb8141039a0fec1f583830d2a134429286ab032e050400c85830056036434a84d101ee0fac1fd85250706274452980dd1aaa142453f814306591a5634a81970282036436588fa8d571aac6eb46f79392035c46c46cb87f60fac29184c90a491aae11986f10706374234ac1970282160c00c802b01de0e0c47089d10ba7035c698458381b2065c0a0823307f60e241c3802b0d3e3cec09e85190a371d4c3ab875914ed146606c819702820fac00c802b09ae132407882ed213a28f224aca5902e9036611980d90d95050e1fd802b027a28fc09d40d9832e05041fd8383005603640a18315027a1254593814103bd12560e68197016a08cc0a083eb0706006424a832b053e259c05084dc892b05043a3833185121a947b583eb07060064195829f014213744c34143832e050400c802b028603dc24a81970282006401580f70d4602d40e682330e2e28dc371886b0ba6280a0a1c197016a0e0c1c3814313620b6434583311afe224c7a686ab11ae27ea198c233039a02d40cb851907060cc450d87451406145c4fd80dd1a6114661c18bf5141e195c07643318d6e1bda0a1c23307060e1c3af87470eba050c351849f0a2e29da0a1c143032e05041f5838300320a841c1819702820fec1f58019005604f418c80a11f290cb61c1814107d600641504143832e0fec1f581410a420e241c1838700561c4c0a182eb0d6e3b0479d85e502762e2449a812913d50bae52b80dd13a9050e1c48383070e050a06cc197028202d41198389070600641c3802b1426120c1968517149e03644e680f701ba050e5bd8bf681b308cc0cb80b51426120c28b8a4f028207341fd838907060e1c0158289062a04f4198814311ba03645bd85e482871a94144814107d60e241c1838705d60a942f2909d17162dec0a18b4e866305041f5838300320cc2196c233032e02d45098483028207341f5838300320e1c19686a3093e28dc198c32b053e028444d432d839a08cc0cb80b51426120c0a083fb07d60e0c00c802b155235c48038ec10d4a04ec07b832d05520c64050432d8282006401580f7070605041fd83eb003200ac09e82a181360aa212fc0dd1aa9065e05a82330662097c15081971ade146c196848390ee29ea196c233016a0cc412f82a1032e35bc28d875f05bb1d7453b426590ca1d843a58a84832f120c1508233066221541968583115609943ab818904be00b400c8385032e1ecc70b88d91392255454d82dd0d223f92241c905054208cc1988855065a160c45582650eb21d5c0c4825f0a02272453b8a8d0d2a2b6428c84bd0fea292c530884108ea120a455c02d00323b1c0d3458390aa097c19680210b8e385c752432d84be0cc42c1832d02b60bb2196c583066202d4119832d1add226e26e897e8b0702d411985831ade160c150825f066208cc28d88771ada29da43bc7610ebe2aa2435c86b150a1d1c53d486b8ebe1d3455c458390aa160a432cab10e9a29da42ac6b504be210e1c48383070e0fcc2f28afd0a7e3a4a3c7c6b50def0e241c385e48b07160c37b89d10d2a0a84169825f0a020cc442a851914a612f453484750906210c3c78e170fee238242ac75304651cee0e188be8def160c34682a104661d643ab825f0a020cc44e48a77097a14645308a4b08ea120c421878f1ffe135c46c46dd89ae359a2c1c2a104be0cc405a81cd0466160c6b78487152a1d5c546458387120e0c28d8583103629bc3af8a908b07121c537876115190a8605a81cd04660e241c182a10b06169c24386a11add160e05a8583140d174e3a28a1a8b070a8412f8331016a07341198383070a283c2c18a171ade181c73c8e29117a02d41198a0f0eaa280c0e6838307e6) (ReplayFast.packedGroup 6 0x63c4c189d105121a7c2e386810652083c59e895308f2246212dc025005a00640d1c209034509561c1802107e60e1410f862d1e1a3a3412d807f1949009600d8ab507fa0fac1c483830d36009460381dd8c461682012c02500362ad401085d711c5009600d8ab50d360e241c18019004216942eb80788037009400d83790501006e012895d05c61af41278389070a077413987771d762a840d78d49003625720eed169004b00944ae82e30d7a093c1c4838700420e141198197022e03b450b8abb0d6e07741398ebb1b223acc4c18aa1035e09541ac87d10fb21e3444e828720021aa418f86811e7624640a186d713e20c0449d8541092a417a143c3fd07123ecc34186c284ab06242a441dd9352045c55d81dd0dd627c41a38287032e285c1aa873512ba06b411982e30d5a1af46c8905f0a7a24ec534810104aa1ff2012c95d049e2a5401289a9035a16b2012c95d152a1af41278389070a16f439c80251132221c2df81ab035e2a842e48ebb0c522ab43bb865f04e618244c145bf952a257435e85bd0e72009444c87d705c6093c0e545bd952a25741c4802d00320e140cb8117142e2aec1398ebb0bc2260c0d18f86890f13c424342a98a9a0aa22d8c2f50c21160e10890b08aff0e0433f455b967603b2292c4171df114863a58b208a3b11442de41b7882606da28dc0472201146620e8e348a1b0f3430243a588a20e92283c35518ed01ee377807a8017105c00545058da2185a26ec4170a0913062088d5e895300cc80f44a789e23fe2251c08916b9121e33d84a8890b00cc5ec432d88263eda179c3d117690bae8b689da85c31ae45fd425f8832308a12dc4a31d51095e20988e484a3104c3e541dd80f6093c1f983eb03ba11ac4ae83fd1352190c0d682510ba2173455a85ad1529094603d8197142e02841f983eb03ba11ac1d9802114b201fc6818c4c83bb01ec08b8abb049e03b435b870300f602841288257004229644ab8a3500fe077212bc07b032e340c50b425180f6008452c8197142e028455682330caa118403f8d03189d035e1c483851c9501ee119807b01ae36420e4c1710485038e0c78a9881af01ec17081170466008412f80d70e9e0bcc07189c906120c7c4f58e1502862cd449a905f0a82296474740e381ae038c119874f0d26035c07182330e9e07247a68f8a83932d9c2bf40d7846601ec06b8ebf04a2093c076823300f6045c12f86b70e060b8468180e30766028401080d707e63c3403f807b155208cc08b825f05c20ff41c181c90de21924303860b0caa2a445b882570c86173410485a284af19a464a855b193d035e03d8aa90466045c12f80e307660b8405083eb003200841f980d704e63acc5b7809d0c16072452c8d6a839301fc62740d780f60b84119811704be0d541bd82e7139a1a441c283891d762a7c0cb82ef1ef606bc17888dd05a22aa40e4818b16e20c8c48a80d716521fcc3eb826d0395038e03d82e1022e08cc00c802104be0d54071837b05de096a128c07b05c208cc08b825f06aa0dec17389cd05e223740cb82ef1ef60b445548257035a09440e58b710fa60c8c7a682eb1229038e03d80e3155228c417080a104660ff41f583f3070a1cec4ac827708d62dbc311860b03ce41b2071c019004201e4170823300f61d3c51682f301420fac1f9838504ee11ac6818b6f03b2079c07142f384661d3c170811700f6097c1aa819706f60bc41738faf11b2272428e8d7f16e2224c1918f4d1c2a0bae06b8b2884bf2ae43a78ab082f3134c12f407b80f6134c0bc41df8ef625444a18191127d05e636e807b85c20bcc08b823305d63ea40bc869d18f6079c196817909a20064010807a82f308cc1968d7d05c20bcc08b82eb1f521ad412780ed0e060fec1f5802d0a3e05e42438209120a18e4455869b07f60e241c3802b1e760c7c09e81df186a2fe44884179814208cc06c875502f22902196c4d905c21334119802d003200ac19684850b8e0c7c18e85dd0bae03c40d182ec890b26f43aa89c8865b0a4417082f30466045c1758fa90d6a093c076870307f60fac00c802b0a3e03d42428a4111a229dc06d84a7100a1bc44838323065a22ac2438d4b032229ba253cd630c0e29bc2eb8d60890b1a443aa8a4b11b2141c5b380db0fea2104260848514c111d60d681af133d0cc60b1822685c322ec0cb80a104660e1450787551406132425e84d709a627ec4ff88c913ee0e3423a80ff140e24143d98941128e282c25382e1035e211c3fc87d70b6219440e5432d92de1d544bd42eb95621d54542426b8252029c607890f1951045e1198719022e09ac61b42b1898e006401082a1899601da12ac7d704a909ae3a1873d1569045e38c823304d60ac426482eb05420cb44e880a1070a12f426984d714d228d4470838d05ae2a543d9811715410a8614482a0865b08cc39e82b109920bac0508385139212f426984d714c228b446c80d905ae1ecc08b8a9a85d7294c39e8a4a85630ac439e873f14ed0ac6556874914fd045e1d0811685431ad41fe83fb0d3e1bd418486ec84d7065c11987c9142d065e11981970e3235ca0cbc3651176065c55d823307120e1c1c282a1120a1a6c3d9895d1e762a8428d8aad05b609ac0d789f10d6212f426b8287067e29a447080ff1eb50a860cb80a104662a5428d84d3146a0e342648a52832f)) (q (ReplayFast.packedGroup 6 0x9430e83f301a61914164801b032a09640dc8ab1154a26b41be8a988373034c1f983fd0c8a0b2407f8025032a09641f5861d022e1ce400d86d90372096c54d8a8d036218c42d6856b0b5e22ca12dc01b07e60ff40698645059203fc01283eb0c3a065412c81b9022e18bc738860704b60634734425b88c234a42ee8a268373268c4cf899b0c560d6a0cac3fd07d6187408b83f30c8a0084786801b0ee6447c0ca81b91346265c4cf899b0c56118c12d41b9a23e0fcc0108f0d0036181454d86310c2106561f983fd0c8a2ac454285d1135903fe069811707e60ff432282c900360fac3bb80ff0c3a06e40ca8ab1154a26b454c825d06fb18b41ad41958e7206544d1899f133618ac3038e0e832b1b640ca8a9b15120974317835b8c0e39c20cac1b10c6216b4459886f032a20f454641b987e60ff43228aad13522a8455d819584ba18ac6e440ff87e60ff406986450592006c0ca8aad135203fc550419581a6006c39c83f307fa19141648195134626b44d3899f0c561b646818dc904ce258418e819b13122ce43d2419587e60ff432282c9032a2a6c5548ab10d0a1b6431885ad1162213468186f30bfe372412988cd12f5065616480ff04ba2a943178dc881ff09742eb40258bb20092069c0d306aa065c07f87690a9a1cac394873906b600ac1fd8361027e0cf41f980211e1a006c12c8195037226344d189a9134e185c4c58b5f102a266c2ed8d2883730e1440482c900560fec09f838306fa281420481b9014e33c467b8cdf19da32e404485f3076a13ac7e7862d0c962a845058a9f102a279a0dcc2c9032e1ce44928935126224e4230862d124e2acc73785db125d065612c83f300423c340c68d871cd233bc73181630ba6247a07fc6b701a60af41c4838706aa065c3928b6d0d01034e35b801b07fa0e241f9838501fe01ec39c80d30eda1dac88f81950c52190c3908727037217142ea85cf15ee199c25884df04ba269c4cd86070c4e413c32e44df80f61ce41c4838701da19847338681110a181c34188950d7e2a42258c1b907120e142e285d50cce173c88f83f300423c344d18a8d0cf6029c49a84b1014e24d40dc8389070a17142ea8667223e19dc2d884de8cf70e0c67d8d0d0af6078466c467796e603b2333c66714ee117c516466788c2118c5114617934611844c7419581fe01ec069876d032a185c4d18463132d185e164911f07e60084786801b0c0a29dc308845f145a185c333822f1b4d199e1ed8cf28c2f0fcc0108f0d196d065688f861707e600847868d03032a188605b8c468c2f006c6df45d38ba633bc1118ce28ba708942e946119be6065405d8dc88c0b0fcc0108f0d003609742e88a710baf18b46e445d184ba118c73485d319dd0b261c483851a41034e164825901fe01ec1f980211e1a006c069818d0ba1174e1178e3a8ba30e0c07686b707e6008478683fd071200641c281951b7a36ec6df83b51b4e08bc6e48643037217142ea90a9124d16960dc83418baa1712164c25900360e146de898d04b203fc00d83831b76268c03d818d1b7e0ed4231898f132e01cc3b485a5134d09665f3825904ba283a0edc1db153503fe1f980211e1a26a42e98a170682065c39c8aad04ba006c1c280d3127606346df846108c628d453f84bb0ed215040398a69156a05ec47080ff16be0b242e88a95145e2a822e9c9a9155a097400d85d30eda447c53f84631b7d174e177801b06f5174617286b1036209645ba8b31101e199c44a85d081b7036c3dc44b1870e0e1408784b08ba30b9436045c78d221a144e645bf9eaa3c322decc55116916b6318900c8b4b01ec39c82df0d0a1b0444e8aab16ea0abc46045a180320fac04e838300421f9c60b88e313a625a44b98975130e25844b7857b0c62117c718447788ee091a2a4cf0d16ae3d222a1ce570af6399a29ec197070e0e1408784b10abe150a12ac4771e19077654a8a0715222d644e04197832e01ec50b411780f6045c55d402587fa0fac1c48383004a1a6c0cd81dc83b7118c538401b8036079c1fe83eb03b618742d08255041e152212ac01b0b42076c12a8a8d04e2268c1c2838902060fcc1fe864300423c341c18cff03b23a6212ac3f307fa0e141c4801b02061684138864300423c340ed853d0e720fac1c185a51512266c3168e8d041e0954652867708d516961c283890036040c12783eb0706181c55089a9010218b422d8e8d04aa21ec74c45a183b60ff41f5861d003202742a485918b22260c5a8897a8b2316443058609152915266518001070a3a741c18e8b07d60fcc543807f0e6e3a9a29ec3850712040c1fe83eb0c3a0fcc0cb807b155a285c54a8aa104ee09d44c189a90c8618243168eb083b7006c1fe83eb07120e0c1f983850a7a1ce40cb807b022e285c55d827704ea0d5431181db02061684321866d0e61076e1fe838307e6076c2e786791f8914f6119801b03ce006c1fe83eb070614f43118cd68a7b063400d8383003200841f9819b04e2168c7868f831e1d136600c80211e3201e224ac01906b300847ab8bd0868f18b45524301831217fc2d3428781fe1eda139c2db067e2e0a12dc6071d55006e00d807b0032008403c807509b213541bc877e831b159c88f402587120e0c793401b84b638846cf8e21004a2a5400d8ab50d6a25741fe83fb07d60e241c383f3031a) (ReplayFast.packedGroup 6 0x9a4507408184da09bc4a3407389b2009600d83fd07e602040da80d300f6036c07f8073031203ec1a88025033605cc06b876b0c7e09120b9c07b0e7206643038a9102e62702012c073031203fc06d80d300f61ce401240fb80e6062407f80db01a601ec39c80fb004b164401281950c1606664e481731551065603d873912c605cc4bf40fb80e6036c0698081036a006c1fe83f3033603ec06b81350c7e0204069807b036a006c09a872101a6036c03980fb032a01ec1be85ff04b60e241c386c90ab61a020cac07307d6427a09ac02107e611da039c0db0bfe096c09a8d030ab604d404081b500360bbc0f5835101b617fc1c483830032008403985a70bb619ac3e3407381a601ec09a8d03010203fc06d85ff04b606d400d83fd07f60fac1c1801907e600ac2c8825d064604f42e58195037201cc0778b27186a05c4291824b0eda18fa0cac081036a006c09a835104b6340c62a8248826b034c03d8081036a006c09a82f70d9e07aa09ac0db0bfe034c03d8081036a006c1c48383070a1ddc75d8135056619c40f585a7032904d609a82b9033203fc199808101a601ec3bb835f0efe036c2ff81b5003600841f98243015e1504156419985720204069807b0eee0d7c1be80db0bfe006c1c1825d0b2227a42d14135810206d400d82e503d503fe06d8081036a006c01082e901fe06640f5813513da0a9209ac0d301b603fc2ff8199026a006c03d831d010206d417481eb07120e1436387771d7606561ed85de826b0e241c184c481ff0ff41c48591033a1aa47d940db8102034c03d81c907fa0fac09a861d004a1ddc1af83890efe188c1be819504b61ce40da801b070e00847948f490a7a1c8415782d10b8e0cd41458f3b0f22077435380ff01b609bc6e242d187120e1c14488fc855f15041c38317055e07ac5d18790855f0ca42e3807b0e720e241c382b905660b4417a81770d02049c35380db05f227bc15788c485f30cfc46a40db919226c450989ff01b627ea09ac1c9032a034c03d8081036a006c1f5801900420be415c82b505ee0ba43bb877f1e521504156809d026a0cea156c01b04ba08748788334826b034c03d81c905f20bdc3bb877f05d2096c00d802107e60ccc156854102690be604081b5003606540f5825b180a0724069807b0d9e0b96069807b06fa02040da801b00321ddc1af824305f23d2212ec3eb00320c5c123c09b043907260ca825b003607246818340839302040da801b05de07ac069807b07fa0fac00c80210c3a188c2e785db00ee0d440da83fb00420fcc015830b06463ca47a4813d15e61c9c578419587d60ff40ca819b0c46006404e825b00360d020cac0d305ca07241fe83eb0c3a062412d8081036a006c1f9824706b606640ca80d7132a0974121419580f60e241c287771d7606521bec6b50d6e1dda123c25d048d0d6e1f58019013a0d0612e8c1685cb0ff41f5861d04b6020400d884504bb0e0c0b88dd68393096c1fe83eb0c3a020400d802107e60724681825d055b02bc60b425d9a0630142de41dd836a0ff401083f31e523d2482588b48393034c03d81c90d9e0fcc010825b07fa0fac30e8c050102072435a88b5015e06d400d8243185e091a0e4c25b07fa0fac30e8c0501a601ec04081b5003600843bb86b706be22d4794419583ba1a3403d8739032a282c50989b10b02419c5dc41958d1a28740ca8a9f0d9a27320cac68d00f61ce43608b5911322714433858081f706242c8819901f6181c0ee40ff9552298446c89c901b6292a07dca0f15522d644e440d381022ab407f826f142e0724069911f0eda0652069caad0102072400d80d301fe09bc50b825d1f7e0ff41f580fb1a06156c30e81a10bb6300207dcab500e62384172838906a20bbc1f983fd209606d41c382cf032a03ec39086810d062caa12ec081155a03fc1378a1706a20fcc1fe80d3209606d41f5846b1746092600c80210f8d07260408aad01fe09bc50b835107e60ff4069904b036a006c1f5838907060e1431f85c50372173c2358a350c3a11840e48bf30706006476f8d030fcd07260da81c881ff034c5568081036a006c1fe83eb07120e0c01083f3070a096c07f863f0b8a06e42e78a350c3a2a54230854311c6387a07fc25b00360e0c07683f307fa034c8258081003200841c2835f01fe28d47ce824881ff0e141c480811d762a8412d801b07060ff40698629155a0fac12e85db0bba187454a8ab50d0e065439c82ad142e1db453f84631cce150c59b85911c3e0b6407f42ad85be3b0c448886d107a0ab45af425d8102096c00d83f307fa034c8258aad032a0e0c076862907120e1c39c87210d021a0c3648ab50d7e396444c88870cbe17fc7b6425b810206340ca41b987120e141a041959702065a069c01b01020e241c28a1915422ab4069862b1f022aea069caad00360fac1f980d3032a39bc2ed846b146a1184734419581a62ab404081b500360fec1f5801900420fcc015826704de260c50b877903360bbc12581eb015e176c191846b146a01dc09e846115e2302c6048f6881a72ab404081b50036034c1378c57142d03fe0cc89d081a72a541fe83eb0c3a006c1c18e5d1ce239bc2bd81e11c45020600d83fd07e6034c32282c9022e1ce407f8025032a2ab44d48aa1152a2aec12e862f010239bc23085dd146906561fe83eb01fe))) (q (q (ReplayFast.packedGroup 6 0x36c26484d7120203d461a40db922a28dc61a40d78e861c641f5801901360ff41f986b90d6a412c72089151aee18ac0498b64816b006c0088383070e008452585170d46127c2638802804b0454787401b80220c8400c847f005601ec07b80251e0a006c48880b514ee142469b407b864e0042012c019004a070c1ac40739392062c4bd401b804a070c26c801a8047036c14d401b804a004400d826d01da008c039807b01ae2732071c0f70bca30d206bc2d504da035c06dc7f30fae071a06bc697052d01ee190801080e70044012801b0ee208cc171874300f60c843b889d506aa3fb476087bb0a4e01ca03dc0110036009413680ed0636008e3b8823307120e0c0c4832100f6008c35085a71ed6186c252818b1aed01ee0c48389070627340c7818b152225fc3508a4480470c843b8823305c61d0c01183551fda3b043dd852700e6063c497878b14b901ce490878b1371008e07184a480370094136801101da01cc03d82e30d12035c06d898100220094136838301da01cc03d80d70046009c06d8689071206241908f9104da006c544818f1389008e012807b0d120044136838301da01cc06b80db00462264443838901f6118c33185ff01fe062440d80730022009403d826d01da035c06d868901f6118c0e182e3166e18a41c483850bc217240d589ce81ff09b43448c6e81f7009403d8689002209b41c180ed00e6035c06d80231132221c3eb8891115a0b8c0e18389150a03ec07f8103020e29c40d7862b038a0c0432f410787120e1c1c286b9170e28643408667132e1b5c1a6410387fa0fcc314863f0cc2173433340ff87120e1c1c28fd30bc21a0436b86e51ee627844cb834b00aa286207dc02500f61a24008826d01da01cc06b80db05c61a843528a6f137a063c4c040db8e861d6c54240d78d12070c3b385071ed608cc35086a517ca1d6c53789bd031e367c31e80fe80f701cc012826d223e03b40e1801114f6118c03d85071ed61a843528be5152227340c78d9f1c3e18f4192827c80f701cc53d8463004a09b488f80ed038600441c4838715721d24119807b0d72009c06b80d30fc617a2013c389070a009c2e040d7804a09b488f80ed00e629ec55c8749046600440e1846300f61ae41c483870b9a2a4406986810d4a2f944e6818f1b31034e1c483850dae1b941a689ef134e0d2c2b9407b95720e0c076801107fa0fac1c483f30c7e2a7c3158e6918163aa474186f90bce178475583b30d4201342d3887b192901ce01281c309b100961fe838907e60e14012873900e601ec06982750c86079c08140d3978e0bbc1bd407b8e7211fc0088507059201ec06b80db01a603ec23f873900f6035c35e80110a0e041c1928d76820f094c6e440d78592004428383eb0032093c13b827501da027418780d301f62efc06b40d39aea268a03dc2c90022141c23f83eb0032034c13b8275013a01ec18781070d6a2a7c55c89a713de18c40f68be2820f09dc13a824f01da0b2428380d681f703ec1a38ab081f718bc3188a9a80f702844bf82990bba176403d40d787f60e2400c838700560c8419385e501ee04f461a88ef122223dc486891d01ae23aa069c0d301b70d447a440d380220c9418782c90a0e034c5548a9f1572269c4f7897f01af18ac0d8823081a70fcc0108f0d059200442838019053217742ec8fc9143e237c2d0407b92e60e344b44073804a12544a689550eb613644ac4025804a388400882330ee2447c1c4838700e61ae43858d030ab61bea039c01104661d9c1f983fd0c7e079c039832500221dc488f83eb071200641c3809d18aa2d2437d407380420fcc2a4402584660de411980110ee2447c1c18f671baa1c2c0b8401b85c606bc7e681ca802300440cb80250032008403c807509b2035a008c07300360b9c008911f00f60d543b6837a80f700440c6811680230ff4039831d06120fec68180db0036004437683eb07fa188c1c180fb18aa0b442c8401186aa01cc18483fd063a0fac311802b07f60c7c09e8d0305ce006c1bd876d0a46004448c8983186a0a7c0e7401180e60c7c1fd83eb05ce0d5400d837b0eda148c39c8fbf004a340c18e8309005604f41fe807b0d6e188c06d838300320084008893f12fe23ac07d868508f2034c2c840118c16004203dc3eb07fa188c1fd802d155a24444bd807b039e1db431c8523186903fe53d8c71132d03ee62e8e5a81b701cc012808101b62554133831d127d036e039802501020984136831d12f501ce03980251c41034e03a802311321f5c171801b01da009400c802107e60bc40e581ab059e041c74381af03560b8c23a81db15362cdc314824a80e7009400d83fd07d600b400c80d30c3a06946cf81df048e034c012801b070601cc06d8e59005a00640d28d9f07fa0fac30e8e6d0af625445488a95151a31b444e8aab03be03ec5038273062e279207dc02501a600b400c81a51b3e0c8c0ef40db804a034c0168019034a367c0ef80810646009400c80db00f60204069802d034a367c0ef83eb07f600ac04d890b061604f459e847881b700944ae826d1559034e06980fb004a020419180da81f7009400c802101a601d403c83fb07d6026c88c81211686239c136891081b70ff41f5862308e5035e26a877e81a7006c6e2402787fa0064013802107e600ac1c28b1f161218fa040c08112aa) (ReplayFast.packedGroup 6 0xe3442840118036015400c89b1050a01d45038023004e0284119802b00220ff41f98d7114261b8c76086ad05b201cc49289fb071a27dc25d89ff020228cc2938d7f1e9e1ccc448833d06be30bc4ca8f39131a17540d68946803301d40118055004e0284119802b00221d7413780ed00f61b8c7608f6b00e61a0c34c8a4f139a2a4449c838d050a0b4c1a18a31097629943598101010202d454f80d7134e0d7c00c80d3032225fc3f7832f122900660da802d0032069c13880211e51034e0088027014203b47b5869915220e341f9802100563b040578d9300fe034a06bc1b10c5a1fa2069ca9100221b8c01383eb00320d7c1388731013a25fc77a860918c102d61c483850b490206011802704661d74008802b00aa01d403d8ec104de03b47b5869912722a444e683f3004202bc00d8389070a2f944ac818f1b3e178475d89a70502029c66a407b804e08cc3a580a10056006c6b884c902f101d60118027046600ac00d801100320084350807b01da3dac6b884d7120a01d203dc0110d42006c1c48383010209bc13380b512cd008e0138233003600441c48383141e008c5548747156201ec3508f6b01da020406d80b58336291203dc01b141e004401580270466008c554874715623b0449a83430dc601544e482d3014201cc52580d9145a12ec5308101146635fc293889d0e662aac1af825906cd01ce013802b00220ff41f58383070e1a8c28b849f20c226ec51b4023804e028401584c9039a004401584d711b2009c2648a4b0d321ad402a89c900360e241c18387120a02044aa80ed00461a040c480730c3619e202ac027014208cc015801b00220e1414486a51ed601545078ab10e8e2aa426484d7097a134c46c8a61145a036406e87b312aa2a6c0d78081050d015600886a505123dac01382330056006c00c802112be35c2013c02701ae01ec16f873900a9009e01380d701fe004202ac0551fb603dc03d40558022009c06b802b0eca0c5405a402780f6035c01580110eca1ce40138ab113aa09bc82880551139009e008802b01a6006c040824f07e60ff43b280270b5618fc07a825881a7035c1a280d300f6035c1a282df0e7203aa069c0d700f60b7c01580110eca1ce406980e30cca3f72069c2df217901ee01380d7005600443b2876f0e722aa455c826f0c560d1403d89cd01a627bc37090bf10d1034e06b802b00221dbc03d87651572009c554862b04de0fcc1fe85ab0c7e0c64372828b139a0b4c1a2873907fa0fac1c48383070e25fc1b4880f10161fc445681e50e3a2a4433286a1052e1a040c48bef0b06169a03dc02b00221d943b78ab9004e2aa431580d704de1ce403d831513dd01ee1a286e10e3a22dc02acaab054d009e06b802b00221d943b7873907120e1402a8aa915722a7c1378345004e03ec36b86e501a627bc2308a310baa256416d807b06dd03ee01580110ede015454f86b907120e1c07d89cd05121a9434040fb805600443b78055153e1ae406b8aa904de1d9455c873907120e1c07d89ef05161bea07dc34507120e1443486e100f7202c45690c90e3a391c4d3405581ae00ac00887650e720e241c280fb15362ac41a281031392414444888ad00f60a2c15f89eb0b921b8402a407b80221ae403d4103802200ac3b280d715620d1435c82df0e72006c1c48387070a0a2435286810dae1b14448889d115a2aac38e836f0c52286412c40fb81f6040c35c801107120e1c07686fa820709bc06b40ff8656036a07bc0d705be03da07dc0d705be00ac00887650e722a94137834502260dba07bc7390d8903ae7ed905081af0044015876500361ce45078a1b0ede284c07b807b05120a2c4d889d905b21a2c06b80eb1165035e370834b07120e147b9871d01ae263207bc01b005600443b28a1b141e0ff41f983850d761ae482589ff141618ac5fe8c0d0742322a015c01100320fac015809d065e026a071c0e3139103d60da813481c727541c483851ee61c744c486290c5628644e240b5868a0cfc4f9402b816a00ac00d8011223e2e8c7b582a904ca280a015c01b00220e241c3802b0465036e131826f12f5035e314862b1432282a05ac0110d3202d406b801b0466036c16e8a0281b708cc00d875b0ebe283a06bc01b0466120c50940b58e0e004203dc389070e1bea015c70b00561b4437d402ba23e156a00dc0d706a60d3c01083f316ae0af416380b507d6006403d809b003600441c48383070e00ac19083250bca038c351849f024203ba06bc0b507d6006403d809b00220fec1c4838700560c3c192813d01ea0dec15d82b301b6035c2f28c3511d503d605a83eb003201ec04d801107120e1c3b8870b223e315437d8fe31691038e01583fb027a0064480892901ee27744b5826b0252024c4c98c33108a09844a440db803200ac4fe40d7864a0c8415d82ef0b6a40040e740b586f202d411980e301ae036c3a4874314f5036e6108a7681af035c00c802101b5038e05a824f01da004406b86a31ed608cc00c8021150a2ac43ad8ab901b71344266807681af02d412780ed0466006c0088a4114961d243ad8a57149e1a647b540b5849e03b41f5801900f6026c00d801107120e1c01580b50562295c48086b702860c8407140b5849e03b411983eb003201ec04d801b00220fec1c48387005602d43a18321061e0c9409e80d70bca)) (q (ReplayFast.packedGroup 6 0x117462985770e16055c02d89ed027a45aa0abc03d13da1f3c60e83e31895050e02d8b4103420f6c4f68f71028601f409ec13d1869050e02d83db13da3dc456a815f00fa04f60f489f880e3310c6208c51001e01c42158715187e194c01e840908660e0438f84a30fbe1e1c270881d1076406c46d846480e3016c6208c510ca631346248071183a3c1c40e88391a4e312c81483db10e2057c56a412d91da371208bd105001d044e61d8c4c820f0764000820d0b2a3f4413e81831db5040e05c8cce81eb0ed45ad40eb801202fa06bc0010cdd02fe08a8c4c816b371405e8c4c813b310c05e8dba801f0d2462080bb1821002606b81d1001e035c81c8de5081a002421c80851b9a0dfc1078d8f114e3e8c6ef8d3302a2089c2728dab0bde13041f3845f1dfe3592007c0d703a2002406b820f1f460544113803f013a0fb40a090391b1e03ac45383810872021400780b5017e37446d48d3109ca17bc7d080c50ffe20cc3d08827109e1f1473a888f014e374c07a845f0206144c4408ffd1bb503d61c080f51836157c6ed40bf83b20fb41c08439010a0ed405f84e5020e130408b87bd0a1e17b42f7855502c236c40898db6820f0e0469685ef01ea45a46a040f58872021432a85551f9d02fe69b80c5017d037e0eb827d014a08ec11b805d11a502fe01d83b503b237e41ed8f79151e3b8c2bb8111033e0e4c14880df103d02d61c08439010a375c6fd8d3d1b6a0ed426081170f7a17cc2aa854f02c2383c708847b1c05003e02c8085001e02d46e88d951b522f5c69840b580b20e0421c8085076a02d408380f5017e130408b87bd0a1e17bc2aa81611b62044e23d8db8817f34b405f8d2a820f139421c80850c9617b4260838f0af634aa07acd3f1b4636dc01c80f4816b36bc69b8d9b03fa00e405a400f8702375c6fd8d3d1b6a36841da8f070076031400740bf807a07f405a400981ae093c0048091198a02fc3d4881303a2363c66183b52072333c01f84330702093c664820f114e3e8c04e8cab028205441f68f07044e206404381070982045c261850f0e720de4301854d19a2332c1538b1315d9035e004812d01ae044c4d980bb15463c44214845b1e5a086c84f894f02a2297a09acdc71e863712089c12d01ae00244d98cc1026a333c32c840d154610a4219838108b63cb40a88cbf044e044c27287ea826b330422d8f431ec904b60048dbd0176331206bc00901ae04b488880d7017636ec1da8059010a10cc1c0803f08b63cb409a8d2f1e0e20644128e370b56369c78388210f0e02142f784c1044e054404c809b03e608541f483ef1b262a746c18fbb1b9104d61da840908660e042ce81571b26026401e88a903e6208440c8da70f0e17bc05a81810c82089c80c8dc305f61fea096c0bb007e25c46e340d7a222330c5b18ccf1982116c7968cbf0cb20ed42198381011217bc88e8cbd042a167406b8fa2825308841284117876a350a089c57720fe3332083ccc31956334c1da861882070ed46ea41018902144207fc1210a3503662bb907e8013000407f89b301b2404410f8f2302c211647cf805b01fe2a8c0a084291e2207cc058804b1f6a25c484f815101d6089c080810309ca041c0048d331b2e39d44ef8d8280130e042198008820f06845dd8794820706845d587111bf1040602d80b103422e543ca40ffa2220364808821f1e46058401f81a108b625c40b880eb1bae37346dd8b9d1b52374432c81f90bde0e042198edf01120ecc2958dd32016089c27280090ffe3f3c439850b0c29036e0088f23085e3a5409b8f4681b303fc06c90d7020236f46f38dab1e22196420682151b2e1c7c784887301b62292080c9b307022a8c78881011b9237040818151044d040e0f984290c0215dc83f8dc482032a8c788810102a20e040f9804b0852089c10a81030c0215dc75a4103870210340d08bab1b5e366c6fc84a307a613ac84184571bed040632c83811546050478881f3009610346db8dfd011217bc080822720163814271854f0a5619041d9839a820310a427287eb0aee41fc70540ff88b603642ff817121ae37346dd82ff1bb236a46ea91111ba207e4044805b0bda0e0407f82270206402c6ca8dd311c60ecc29540ff881a139425191091b29036686b8101020e37947078081070236d46e38aa31bf603ac07f80d8820f0404082c04b12e1040622d8b630201040e38f87870be602241c08227201604141da8102820b37447628dd282071c7c3c3883b0ca6088c2d486b1081208b42328ba70a9e2eb2080cae71bad03fe49b8e0881b33684251815101b1035e0a880d7195503ee35c817c81ef083c7d840f583fa022405a8227041e054477e40ef89ce3122075c40b081a37ea071c0110bea1164046842b13961bf206ec16102d639d411340db8aee28341e78de281b3139411340d78982089a069c8af212228942868a110972386a05ac4130bde060477d882110321e1c3ff812d0f0102860648047032604ec644817b020a0c44077408182ba2a8a03dc07b017a02dc6e78171198d01ee6df8f1d1b7501d66238c43188202ec5738c1080e700443748c6b0e650156019890f012d00b602f81c08057018422883c50755009e3918790804705444c8402189c60fc455e401b882614ba00ccd851e26095a008c027014200ac00d80750032281c00884c913f6) (ReplayFast.packedGroup 6 0x79658e8b25163614843a78b2283a707d45694197894214d205acf8d00d23d640e986d3053902c605890091bde065c05a81df807e0a3400441dd884a02ba0e4c0011b8902d60cb80092012000405a4143a012050a0dec1dd198d05de2088176832f02c40cb903920123d9a0d5c1bd0761065e058818fa0123c3a011c03f004502c6058818d801237720bbca7510a604020a1c3bb1d2e29ac1d28ee6816307940588dee81b701141e8848b161902c605881df073e43bc0f440b183ca02c4000817681630e7c0c68dbf0286023c0f580b10bea1164825805b16ae02bc0b2818f1e86036c6e7418f80b601040cb40db828607ac0c7845900b62d5c05785f5209602c406d83b7174637ac69a90dd07663dc40d5418f885613d40a3414396c6077c1cf814303d223b40c6845900b602bc0b08c551e86063c70f8d871cae38ec63a8e611a9e031c0fd884a831f3d0c6e78227186a057c063845900b602bc0b08b570162063c0b783db03922d4c7b489e9158607b6178807c839307246f5884b1a69063e0638c47039237b452a8d3482ef077c663414383d6023422c818f00b60b0415e80af028605da0f5c1df073e07a60048cc683bf077c0f2c39f0011077e0ef821103ce0a0c13e8373046e093c0768ba51ee23dda0efcb6303bb18846df41db883214b20ebc035006635120cbc135032d073e10d8ca6839b0fd45c7864481b7036c62341cb8dde230a0e4c20103ee38620e3c643132a090a07ac08f1efe03d20e2c5f9150507062158a9683731c540ad8217053e0ce419d834f060d06ce204840b190106a62fc81a88363109c25a41af88fe2c320d6cd1b0c9e34620d5c16521ed069e22a81a6835313e407a41a789f217f407a41a582a23cc20c7c459085617d40a3904b119e063a0d1c563034d009e21581a5004e068a0d3c7091826217a0d2c70f0925068e2438f3c804f156438490710d9e304c3ba8489004e217a0cec5fb092d06660a88aa2832f27a41144195841e05447d1419380b616fa0c8c31704f5021e00a8fc28043021c7e3400980120084622818d000202e4662418f8e2a18720c6c0090042311405e8dbc80430024038845b1eea0082077c30507ed01c60108071034203bc0f383d302fb45b40bcc9c302e708ec49640ef804201c400480011e8603bc05c8ccf19a2192c2f68f430172333c1e98eed03ce05ac65e820708b626cc08a8cc91f72052424288a1111224f20b5c1e7008a05aa077c00900e20084628800118222d04463805303ce0f4c5ef8eed1e8601140d089b3022a38b4077816b8b32068a077cc1d187a3124627840d0bda10cc1c08c3f009208bc0c08789154e389c11384e102c20c0c09f40d7827e089a010c0d70692008422c8071034203bc5cc804500b60f442df40ef817a035a010c0d70692035c03883810012116c0778c55017a37242f6805b008a103c04181a108b626cc1e888031b8216fc69783e908ae05241cb8dc31ebe11fc01040118022397a036c01100d9055e00881b2828f004474a414380220e7209ec011122d04d60088902822f00446ae40f580221012017c011005d03be06b8071017a04d206fc147044d035e004800f01ae0024038805b189a0f4c47140d78012003c0048c4d0012035c6208c3d040619642ff8071008a016c1e9807903aa01dc5a081a113663dc45ab83e908ae0e5c07784cb043a2bfa06bc009189e0024038809d9e863132038c071013a116c06f8e9b01ad037e2ff845b00f50276038800908b63d2c04e80f5022e31340ec820900862d040d080de825b06a44694117989a027407a888118a2027407a81d90412116c62185ff15ce30442198c53187e08bc2f6864b081a0f6c06a8f79183a15dc01d83931042207447c885d1072183c89f863681eb3134621809d0bfe30f445488210f0e23e42bd81e7009203d462983790502087c6c18c3e81eb103432a86130bde30fa075c3db2241027622d85ff00e901c6075809d01ea01c2084c4fb216614a207ac45b01ad03ae04e80f500e1030e8668dfe813b01c422d807b002201c420780090342116c62a800f013a02f4046805b01d610ac38a80c30bea11641ce8e951b4e02bc5ab8dc309e213cc27a816102ee089c084811714aa0a4c697411783e607ec312858d1b25030e0048071013a03ac05e800f08b631546e2805b0186044e8848d92818700446e487150856016c0d089ed07b634bc061864f1b96217c367856308023cac28f877f09120c8c30f40c39b921c542158037076a103c2198381018607cc4ce8da71b8617cc2548227074e25dc2a6847f11d1030e38a842b0342030c2b1861f21ca3192061cdc9081e372c6d385f303f626746e1871b09522bec061822681d7003c05e8dc101d604b469740eb876a016c7838eeb1032370c767900b1f5a2df411340e3842e41da038c009189e01c407181130012116c7a5807101c6084421587151fde314461e80eb189a079c86f88370746314c7a9864f07b62c3c57c818b15c5038e03880091886116c7a58009189a31240718c511682068410881e71eee0e8c13e811d0149038e62681e7106e314c7f38115183901c6004845b1e9601c408b8c3c80e331046218b41034201c42fa800f189a04f4215871501c6161430e413d8812016c61f8c4d03ea060422c80af16ae02c45a081a11892050c13684630cb6)))) (q (q (q (ReplayFast.packedGroup 6 0x338c21d81578af600f4209837f0209050e3bf83550ee901d60368143017a01d20a1c06d028601ec63f414382e206f2036c143001201b20a1c0d100da00240368c79001d01b60368df081d30fa423340ad8df61412036c18b00da02b458c8c0318020f447198f64815b062c05680d18852119c5218f1114d6050c71540ad831601b408c83d1136628342bb80ad01a2110c0c68f2d0702138c20b81d481a3034468540ad87a228344da8f111546012c045805b130a30a40cd8ee7207a055c07480ac8317062c63c82528287066c0a1418b84a60f440228e2f039e016c71781ad07a20114036811910c2062c51d81b187d2065a0c5c9b3093237cc58c83d1008a15dc6f584e3082e062c0d880791922066c0418979185506b612983d1008a0e5c1f48e2f032f31540c9418b831632440a48d348317062c77088790f3a32440eb90aa820b02242f78bcb1001001e7708c2b000e21d2036c1ad085204140d6811900da193449b820f032e331c0c68443082e138c1c08d991b5a080c2f7818104422a9a0cbce2f00b630a408e819708b206640ee41979d5e302c0cb406d835a04641e9820f00da105c2718a0d0aee0344221818d070207563f58dac81a3105c2718a0d0aee34141c0843b0fd6338a036c3d3156e349450689370116016c5518985185207542ec811d09960544068857100d9083e4518dea832f10a402285870d9e0f4c692805b130a30a40ea8f7109963e3c0cb41c787de071a0e7cc551dbd06c610281f918d106b602283d304a6156c62a805b032601dc03c83e9023a41fc2c383971e0617642658f8f1bea065e392877c8317080c1028c5a82333cfc0b881191ba504f601f83c71931046608c8dec820b41fc8048e2b08cd036e06d858b0361027e04f8023020a06f408ccc790011027e2a980230e7202c409e8119032e062c596871b013d062e01180b10315065e29985688317193c04f413d8aa602c409e81970e36062c0118739136615a20cbc0230162027e778809e827b1ce4058864f207204f20c5c739165a19a47a78259041d04f665280b9000206b208cc6e71e9e275a04fcc51017200046684023813e008c6f641078aee05da011c175027a027c0588e05086e193c0838739018615a4539809f1bee1ce40618dd302ea10bc1fc821b1a72008c08c8227028213941284175813e37b409e809f189602f46e1413da072027c6258ded0172000466541078e2a24ac0e786b50e720aec16386b706f6079204fc1750e7202c46f98dcf0e36110404f81071b7e19442158ba5174602c46f981cf1b5a311c11181f704c2099410b8d98820f05d46e7809f1bde0dfc5d28ba3016237cc38a8211216a073c0718dad049632ec20185eb188e366469a813d082a07ec2548226813f0dfc0588df31bd61044271809f1b7e09a46d6409f9bd6138c39c8569018602c46f984410e36041c217821314c62a04109842f1f06027c023814104a234d2083c0b11be61c6c1088def0e7215a406184ed0422311c05886691602024c08381e715ae3664572831f03162c420bac2730e36065c0ba865b0aa61ce40588275142a15a213ac42f0e722cb410d8a6284e7065c0ba81df045109c601f828c845302c405d8cd0832f05d4058865b034200241388be900ce114c3a88409017a31440cb8c5907663c5c5ab8aeb189a06fc7b8910d045109c6127800e82eb09c41398175142a31020bac001207209dc13982710e7202c4628871b085606840588211216a298c2fc85f718222d0454181c102ea0cc457041cf839e057410d8fd9088d09ce1388739016215a413b827304f6000420480b104e909ee0008dba84e7154c39c82730e362cb439a86691e9e43141b0820f15be096452d8c411982008c198427384e6372213bc2710162193c6e4864f04e740e462842718162103c1388273000209d66e481a100122e640338453032e31641d98dc520d22bac4a58b57021e16ec87c419788a6019c38d84350aa620d40cb8539105a087c2d58a4d0a760ec2139c2710162193c13a413d88561c5486f8155094e04f2138c27704e209cc048800f0e361ce4004842b012202c4108826501723e142a281fb197909c6048800f04e2193c0588dd884ef154c39c80b10ad209dc38d864f165a1cd43348f4f218a0d84107825904f62934004427b8122296c0074277816209cc13ac0011b9109ce058835684e3118403f426d84460982134c0890ca211042f9822304d109ae32885f30446326c38242699ec628020cbc45300ce193c2a984410e3620ec41a853910ba20b42d58a0107620f940cb426789c6098a132ca63160d098e0a48a791e020402130c5f30e3e424c31b425d96061d1c577425b878607d411441b389c605da063c91b018e06cc63f42598e6a1cbc15a866d0da904062088100839b0ffc0e6425384a6331a125ca2b0495094e05d862080e30e7c03842518822163a125c15b089d00160fc800484930214147424795ba3752122c4451ca1032e24680ca84631cb41b1422d88861e9a061c0c3045a08c46f642438662331a11bc353112d08ce22883a5075208a2061c0c31be908c62a88dea845b43342a98df684533d647d382ce841f227c1078b2f0eba2c5a107c7570eaa1d3c58a41fd86c201ca079c49b01e507d635d8faa837b003c0de41eb86c20d7432241e9935604ea0d9c40f0365) (ReplayFast.packedGroup 6 0x3fe0048e6481df00246f740e9801238ea068c0091c7d03060048dac817b00246cc40b9801231d204fc00916a901d60048d0e80e30024663404d8012311a00cc3dd025d003e6df8009801e02f4004810d08b6003c00482290031003e004804d003217fc22d80ef0002083a004c10307b6003c02d804d00e200241ef814a801f003c048845b037a03fc04f810303ce01d4007804d001203a40b38cbf197a332465581fb0a9e099a04fc45b00ea149c00c809f0206006402680090172334a03ac04d031e332a007c14300ea0304081800f001204f400c8437009a03446618cc9197e0dfc20484e309460532060c0c1001d053678a8cbc828700247c98103001e04f40268cca80eb040c007804d003240e40aa400f82060f6c0a1824f0012018403a800f0297114c57590690b7612bc08183db03422d5c87c414382860134608414380023102086c45b003202c4004827118a1040e08680bd0392040a086c10303be3132081c04d199903fe086804d01fd03be22d801901623722074c1e1003216541068ecb14da061400c8595135e060c021845b01620f6c43140bb816e371205cc7090ac602ec1e28c130342079c36780eb0efe050c2dd8f711799013605c804c817700640d080678856019a026c04d017600fc051801908b603ba060ca15003102ee02680a3001d01360c780090032116c05880d12072310c6288c4b06fe10241e2804d189231340f3816702ea307462990270aee29d440c8575187d013600c903908b602c40688c4d02ea0534629401988b600640268ae7093a013422d8ae70176006408140bb817603a400c8c4e817700646e3404d81a2375c00cc01908b6034403d801902960024030845b15ce02ec666804d221232f2026c00900c201346668f8d19a2192c2f681e702ce32ac7c98ccb07660dfc20682070af62abc25488a11992089c0a080c082970064068845b0296065e000807a8297034405d8cc281ff03446dd8001198502ee05c80188133158c42c4019803209840ee4019831e052c121809903ba02ec0cb825301a20024804813d1986332465e8cd106fe15ec10185ed00321804557847f044e03fc65542538176052c04c81dd02ab002409e8cc08177052c0ee8155032e02140049009078e02ec0048061081a03446dd8dc91b2637041bf85ed0af60fc440c880314ea34ba0cbd111013105560c7814b01463cca0a5c09901d3052c0ee409988b603a45738099037902860e282828133077400482ab03ba00248048c510bda116c0748ae718220214030818f1896079c1bf840d187a15ec7978c1d014231241f88098814303a40c7845b15ce065c0ee8c4b001240246288c11078e0dfc206814d04a6314c050822702aa03060f38f7717be04740608fd6814313ac05041dd831e09640ee826508b63db2132c45b15ce38046c78265114e34ea132cdf9199a153c7be8195044d077612c845b15ce0772086c0d1021909861558008829700fc0a5800884b303446ea42338cd619d42d38fd2831f3e4c00440e99886034607480d082fb02dc6e040e982fa024422d800101d2063c00441dd88b63c3a0bec1d107a2116c5d180e9189a079c0be40d181a20022077c9710379036e06d82f30dfe03ba074c0e9001107161bb916e81d30eec0228e97038a2dfc71580e8838b01841dd8c3881a331e4068800e8357138c134414d8e1a0de4367856302863b72050c0850bda3c2c36d4099903229d2023c047029a3e9404c83ed0141019e38488110ac6188c8728c130a3e15bc0e2401180ce114c4a581dd021e06ac00841f18be608ca0b1c0c502c604bc0f886da80eb1aec03a42539896154c629424b88ae26da121c45b0caa001a119c22f140103d6213859b1e7a03d2109c3b91a4a2834214808b191a069c2b6420f999e02c466842019daa1e4c85641d789ba36120eaced714f1073e38d826c835b1bfc3114197887210d460a418b882641ec53a417182921bc453c84850f320f9479b41579daa21cc31a413189ca031473a81310a2a0384072836d05ae201c3da900e815300f405440f3854603ca08cc4eb0945044e01a8201012d02b60f98250800f001c6e38157015a062c0688008815b0464003818b015a044c6df840d1b7637041bf8171085a33040ac8d2f02a63d1c113814109d6031444787c5049237148048dc8822700246df40ad8316065c1388119000e062c0cb8dbf09c6372c0768b991b7633041bf8085007e01842e18d2f090202b46e48ed910323d9c6c28112815b01841e28077024a1144015851d04663b3425583750159066e8048dc4832f00240ab418b800e31040ab800701da01ec02281bd0012114c1dd819682af001c6df40758d720eba003c007222201d2086c0bb198502a62bd88b91b0900662f6801880db3224086400780da001c6eb8171000e12746f88007800e02a40368075007e02ec004828d198502a6003815702e202a4004415782ae05c47964157800e19640b8800900c23db480480bb13da32f46558cd1040615ec2f68aae800f01b46e780071bd502a61558f64800f001c0b88075023200fc6fa8def03c208542ce80991a6a054412182270152323a003c11909c6104c0b8837f00ea00fc0c5815719b2080c01e857b1ece40242a38d0f03861104003418b8232138c0b8818b02af138c2218d9902ae36b20c5cd0519b2)) (q (ReplayFast.packedGroup 6 0x371c6dd854d001a1bc4756822721ce081c6c9400d801a412c064800d09fe053c01e87330c7e2c7c2d9812301e607a434086df1fea1234067403d860607ac09c4015817e0a14001c003002900c61eb806c8007000c22a803101621084236403180060284065863301fe05d40098ead001e02f42bd803d01aa070c01880c08197000c050827b229a3132050c0a1189a02fe08a801280bf30b405840478846253a016c37f082229f2006c14f14ce0ffc0958c8902f63064166810f01e6032c4be400380560034001901d095a050470480a30026011c4538dc51c02089c20980051b65000e012802d06fe313c6208c4b1892104c22184e300be0cc4001405f8026310402f8c4e8007000c61f405f8192104c090804121fa053c61e80f108fe02a461f402d801a093c076801300be3132006c02d014205d405f826706fe104c0078155044e110c27580c1000717bc0fc8221001a2a9c3d08002817f004c05180468143229c009402d8026028c05f81bc804b00b400980a302b200940de4013802600ae81580b0803b081414340158322310a009c0151bae004c00a8143003a02440a1802d07ae19f483c846f1ba234c46ed8dd30a9a3ff427181a104bd0076727844b0e0231f464081b71f2a0e0421f83d70cfa41e46418c8709c614944278ed518cd00560158015003a0994051807f07663b441f7846f0896028469d401d802a00ac00e8acf0cfa007405183d7005a02dc64e8dc30292120427184cf09b6364c0f0825908de135c2a681070bd10076051807f07660074014ced107de11bc22580a11c110076237854d1da2107c1f7844b0cfa02847008df91b66138c0ff8262802b00ac528802b0026005403d848f014601fc1d9824f01da105401b837f010a06340c78103087e052424080ef099e02f406080090bde42b441f87930aee3b54320812d09ca055411d822702da093c07684fb01f6079c084801d0052021c5248f7106060dcc1184015805601ec0158b910056028c03f83b3002a026406b4015849e03b4277855903ce45b47bb8eed024a04740528281002a08dc7b840d7814601fc1d9824f01da10540aa81e722da028c7bb8eed17be049408e80a504fa0a0400a81f3039a0dc47b88ef7069e035a015c02b0026393c6278c4d08260f5c085802d06fe31046248c45087e453483c8c4b18a6138c32b86f102ae30fa096c1e10086178c2f485b90da604b2085ce4f08960f5c768846f07de3134050c24f01da079c7bb8061824a047426b8d81037500b62258700805700ac13d802d02ea04f4209801300c2003c05e8103090202a40604061831a10fc0818ba3001e063c10a80c100c217bc07781e107b613dc0868f790de2195c2bb818a80c30554271822d08260dfc060815704061bc4086402f842a0692016d11104f500ae015804d007e03bc12780ed03ce0f6c1c882331c5a08ec0e282808057013412780ed10f60fa41f780ef03b2442482580a0802b16e401640138056004c017826d115e1284228806103ea0f04804824f1da203b4895846f07de15347c984af20f23b3425f801500fa078c4b680a503d61914478813f038d00be015819b002600bc567819b002600ac017826520123a6405189451b3e081c41f8c9c805f1054228806103ea402445783c103de093c0768ed108de44ac1f7841f005e3e4c25790791d9a12fc00a807d03c625b4052822b03d6191413f88f103e604fc3ea80970f2e20746fd8add14ea34f2017c3c11da2107c1f7912b08de093c076845100c207d480485a3115e024474c8f93095e41e476684bf002a01f40f1896d014a07ac32288f1027e222c0af8abe8057004c8048b9080270a240cd9009029640242d18013078a0e94030827b007e3ba2009d009030a402474c83c5074a14740c3804d002600ac030803f005e065408542878cae05c20cdc2870a8a02dc0cd4287850e0a26804847d18990a1e2a2900901ff3d8407f424188360152116c657000d080e39c8006838f3a246ac822d1b1500c61018181006221fc7cd406b83fe369a02bc44b0b6e015c25b806b038d068647a8c428323050c2568dd482e702dc6e4406d829e0104895806d025504ee10281f90341028610480a0823f0f64612405f8276076422583d911c62a3c7cc805f00ba047c1f781ba82770f640f3824102e614da084c13b027e04240c84285812209ea06cc00f018205d420b864d017a43ec38f81431e1210a443980ef01b215e2094c0c102ea19347da81430252167405e427b814606f20d6c211035908a663181d900860f6475b8229151d083e23e83d9041d09de32881f084b30f645474131828a04c2008c08d0021075e20981d6819f13f4067414784b2051a138ced30161075e1bf8445010a17b4138403586fe00d42f682070af6075a13ac035040e3f54850427389c608d6117823484e320ac6c241d583f6075479a426d816e36ea133c33102a9099605b8d2e84c302dc6c94259884202c2129c44b0161083e237803f03ce3adc107807c84870f2c0f388c700fa08a6237820f80be135c175400980122e820efc0090aad07760048c92839300246f941a1801231a20c7c009174906160048ea6830700247264175801237c20b3c0091ccd05560048dec829b0024740414b801239fa0a1c0091b9d04f60048d34825f0024751410d801237d2081c0091bd5) (ReplayFast.packedGroup 6 0x105c0178059044e03140a284e500421114042837f0076120412487ff03ae1ebc40c80bd01ca29d410582910aee005c077402f805e04f202cc195004100be4538021805e17fc0078021025200d2010c021005f2d8c0ba4021804206242ff80d90069008601080bd005e089a010c0350bda105c0078445010a049c272813d017a051406282151e22050c010837f0076120443e83e713421eb43e08eff01c2039473a888f0202145407e82d70e7e077a01ac005039100a60ba8b63005100860a1822706fe1044010402980060132004cc4d0007002409080031eee00a407740098052002452840298a9600a400280091a7e00a40018005022a382a014c0290006002469b81151bf100a6014867d0006002401a8d39022a380201ac0031cfa0014004803500d6045411489a51a8234c469580a504ea084469e4035806a002469d85c31bc500d62718419088a000c00483811a7615946cf82351b6500a60018005001201140278a25075a090c69d4003806a024405181bd00be016401484150716000c1bf85c301763d04562843f016e364c2a5817d1b8637241398da680bf00d405b8059053e12cc6e24059816e2b3c05d828500b245346e14059806a0164756826080b300a414280590a963dbc0be82751b950166014838b000605ca01ac0b7001234ba014c009050a02dc697804f1b750056215815b03721c544ad4009800a002400a80d300b200540048029016e01ac6e4402980b20054004806b0052016403680091ede02dc02f8445002a0ef40518c9d04da00d46e5406d802a0024567806b877e22bc25f8f7680bf00244a2801480b300a400a8e0b1c1202ec02c8dd500be3e4c700405f8012005402f89451bf1017e051807f001200541de8fd520f2383202cc00901a60052014c0091516005200dc0051bcd005600480b7002a2b1400283d7070210fc6e4802904da105402c8dc70bda37147b78dcb0c9200d46e0841f0ac22ddc6e18ec9044e444c377806b003621cc41781f11b4d00d632485ed082a120401a86f102e2364c0c581f303c245144714059816e2b14014826d087e00241eb8085084241946e180590a9a15846e0814909c602b41314059814600244d284da805300146e48009136614646e08dc30052371c0998d9303aa369a014c4e3029200cc0148da6802b002400a83d720f201b42a6855d0ac201646ff8e0d1c0e090c05284e300be376a02cc00907ae41e403685610aba153405b80ed00b2111400a80850132192405381f30126025405280a1176638046fc8e0907ca02aa053c5610aba02fc121800d014a15dc1088dfb107e375a04cc00907ae01b42b0855d00b2026405f80090aba0f5c00a80a303ce3ddc052912b17be135c08f82eb058606fc60c8281061a0c8c4878ad1014e2b0205fcde31c0237e41c0841914f21e4c2ba8db2813300241eb907900da15842ae854d016e03b402c8445002a02140f98093012a02640528bb31c0237e470484e301571084531816304a2089c06d8dd4814b079c7bb827d0506047409284d706a20b8408f40a19bc638046fc8e090c82421c65d884f039502662228009002a021405185ed040e02846f183810131028612182291b3636546ce809b9faa01fa04cce011bf2138c78d852480db11bc00440598012005402c8dd90486382a02cc0590aee382c2a5914d134a37f4702854d029206ca02cce0b001b0f5c0f38f771eba2692004c0b7000a0724076800f001201640c680c11f2605540068143082a0dfc04880a3045e17cc76482270a8a02f40ea8f3502061f7443e8f0f1eee0264036810d02ea023e3248a0080db0e9c26581c0801303bc1ed81e7001a050c20a80330182002405e81d51e6a07ec0c081030f0e09145ef879b02c2025c04d8054801303042f9822f01de0f6c0f3800d02860dfc22280330412023c2bb859500da05d40048819104613743cf879d020602ac856824117be058404dc1411441023e0f38f7880db010c10483db03ce00340a1818f0aee16542c4859714ea05d4081809913ea04345ef8e2d0c920dcc5048279028205fc487400d800a07245c8800d0122028c0de83cf0122028c7c28eed03aa05ac05e405f83e6098a02ec57701ce067a01ed003017900c627280970f3a15fa015c71f1dae044a012c4410945002e2f78ed51fc1001600180050a32002c00280030a3200ac0268003031e00145d18213031a016421f8381011610a40d380b102ea0f440128d47047a089c09e80bd0f120302015c0050006146400680028053106c1c0843f040100961e88045011e045c1cb81a703390016002801586d6000a009c151203900364d98102800b0014005c003031e024405181bd174600345c84005801602c40018045009a10a4009801501360504060800f02aa05d41138103082e001200ac1990005004e0e88002801b079c0bc400b9366000e00185c30025000e0158003001602dc076400b8006002c00680ba8017000c006800b0cfa2e42005c01302420104012800d0006028c5c8844b07ae15940188ed120f2458c4018c2707de078c02e904b014a071413f811b08fe00a46e68015087e089c6e98dd71bb637446ca8da91ffa002c0ed402987ae02446cf8479099e00a2006c05f0019005606f8dd0801b00548a680bf002a0f548a4844b0006004c05180b708de41e45cb8dcb1b82))) (q (q (ReplayFast.packedGroup 6 0x254014880d005a11240554027806a451c04a401f803e01744d74021806a042c01380350c6640740a0810903e603fc01080d682173dbc04a4027806a009c00b4109a06a00d2083c41106fe06aa07fc0ab0a4a035a00ec01d0902039200ec01b01ca007406b40fd87de0fa4729406b81fa01ac0b340fd840a07dc0c14015806a005457384910285000e0018cda81f7000c60840f780063402078c00319e903ae0018cce81d3000c65a40e7800632c2072c003195503860018d0881b7000c67040d98006335206bc00319a503560018cc2819f000c68840cb800632b2064c003195d031e0018cb2817f000c67440bb8006334205cc0031a2501d60018074816f000c67240ad800632fa055c0031995029e0018d148147000c67e40a1800633e204fc0031a0d02760018cc48133000c68e409580063332049c00319b9023e0018cbc8117000c68f407b8006339a038c0031a2d01b60018b6a807f000c5b44015807e00d40368014806300dc20a83b7012d005606080350002003c00a810d006a00fc0a18ae7004600c401a803f02862b9c02d845702de3eb45ab89be802b022c01f8035000201ec018801509ea3f2a00ac08b006200fc0389071002a050c0e480bd044e05541bf84150882046200ac03f011601c40fb803102860724113815506fe10542f984a9002a04f2038c197006901a62208651039d00c6038804d006200fc03880c7005e00f4034802b039101a606f910300bd00f601a8001001d00c601a8001001e00bc038803f018e0724018808b00d2050c01b803d0f263a7c0aa403d83ee025c01e805e811701c4026403180e201340e4803f00e200bc06381f701be00c40a18155006e021674f90248063037c0fb8071007e031c7c98143044e063401b803080e300d40388b6315cd01c601f814280db02c4573814280d707fc0744069a01600d2033c0b90276077202fc149027900fe01a8239008a00044da83d103620e5a01dc04d121e04f201ac00300e100be00b812e8053000c6668f431985006e0018cc0802f0014009cdc100020022002c103001200146fc8f451bf5001600181031bf233241ec80130c9a17b42ff908b0be2001410f8bdd18922ea45d58dd11b36443c12b857b1a6e21cc4508f6f105e243c6ff9045005e37da009c08b007e002402d844d026a2eac0c9400980063322002cbab1909000e00280170012040c00180090c6637da001c003000b152c00d40038052001400d8003002600240338dc11bfe17b432682251402220c23e87a31bbe407482a8151066100a600d80091ede37e2002c01b00060014004820f1bf1006e00481030026006c0018005039200fc6a680f7017a003c87d80c0803726cc0a140038006006c026402782ba4072009c03500be009c0148013001240d481c863303e637046d78df700ce2a743ee8df910fa3dbc01d4067801200146fe405f801237ec01ac02907ae2f540144027803600a2009c035002605d40138f1504f5009e78a80030012312404f8005049a08340338c97189a01442158ea1004e008a01ac01300363c5401a403b84ee37fa01ac035003611f46f240358036421401a815902a640740a080050c6600ec7388e3d1b12354414a8e6a8077380c7078d3d05fa089a01ac0091bf5006e2a580178012000c6244013817a00246cd8561134a367a004c0050012005c81a801b0076006c00b800908fa017c6f280350026382201ac01b00be005c0278d3d001218cc70184e3203a05047048f6f1c2215440b1803480bf002400b821b206900ee10d8e0e802700ec20880170012006c3198005041e3dbc0098b63044e380c6e38e111b6a1394135403b8036005c00490350436375a00dc01707ae002423e803b0aee283400d837f0702373200dc009002e0f5c01d8577141a18cc21180850036017c6e9857b213e367202fc3d70aee283483c903503e617b420b83f110e61f6c2118ddb0af6427c6d2401b8012005c20b863308fa001400d8e05087e138c705820f1ede37247098db70cae1bc40ab403b8012005c1eb863308fa001483c8009002e40740a0903503e6017c01d83811bc237a4324850280bf40740a0903503e6381470985031c16195c1078dc88077105c00b8009206a07cc04284450bda00ec27183f1186221cc6c68dcb041e383201dc445082e002400b903503e602147008e07041e1bc46e18e4909ca00d600982268013002400b8035000a000c6278c511886313451286470aee30f401d8c531b1a21cc7848999187d002600b800300be00248a68c4a80bf138c221841106fe005c01a8005000602146278c51189a17b42be882910e621f402f8c41044a0cb4549802f187a16ac62981e101d5017e73e800d18a615dc3df405985720b14034825a80773dbc00b4035800a000c01a8c4b002e0f5c7928016806b00ec01a8003013a310a01ac03500b2000c620405988220dfc00184e3002e30fc1348e7d18a500ee0018c50806b00d4001800518a100d600b8b8d006a000c650803b002e18a44d28211014900d601d80350c52005c0018c4500b2310c1218c4c80b3005c0018e7d18a6154438d84e30be608bc22284111d3e326c40c885b10fa14d431d8c4d074204547838c1c80772a2c00b4035800630fa00bc003002e0132017c5ed011d008648987da802f008400b81d10285005e01a80290bda) (ReplayFast.packedGroup 6 0x1be03780ec8133026401e403b801600ea04fc029210d01de01b807680f300dc03c409d801604f204dc2ef008d013e0a4804e810f00a48a84035a0ba431401a40038052021c0014099876e0132039c0710299002e03980ee8013002c004408580160212001c00b04aa000a02ec16900050016002805d0005019e00580668023004400140078016001a04ac0dd0005024e5998002811f2e14001408d9de6000a045c6af0005021e0a380028107002c6e5407f847e000a03dcb57000501d67d6800280e723b4001407195ce000a036c9f900050196845800280c73c3400140618016370a02dc00b179d01660058b4a80af002c5f6404f801634ba023c00b06f500de02d8002806b02cc0014031815e000a016c471000500a6226800280370f3400d4027800601940da84708043001400181fd00e602ca00fc00b043900760058c408037000c022805b083a14341509032802f000c0318165015d00367a280028003000c00080030aba115c3d886330006003428c914d048e168c00b8817186a223410e8ac8802f005c319815e802f4114001400d8006157401f805b1266422c8af804307ae248c81d400b8002000a004c24b0005001604680038016001400e80090de21bbc0018121008200d404a8115002e03ec20c83d5009e035400d80eb0062108407f8f4101c61e6c3cc80ab011e1f3477f84e30a2211fc00686230c3a046c2bb80ad010e070c0e9400d806a0254002801d00121bc40758f410156000c02780d50016005c07d8115003600c43c9837f0832020c2f585f507e202ea005c005003a002437886ef000604840208035002e03ec04a803f0282037c07980eb00da13fc7228421091a3cf46ab4009800604840208095022a001400b80fb0832002c006800901be006c07590fd1c8a02b4047847f0151002601a80090156453404a4009801a005c07d800b006e000c04a8115003a001420c88c310ae1e7475680970012007a006c00b006a02547a0800d0006025408a801d000a006c05d80ab020e02b2005c0350006025408a8017001603ea00fcbc901e1007600b80fb012a000c08a8d69021600d200bc003008e00d2005c04f13c50026102820701b10016013800880070254001914d0069000e03a80050146002c00b80030126028421d838109c6032c20c80330292003401480f6801b40ac01a4005800600d41eb827101d6001407d80170016104405580e5006a0f5c83c801d029200d41eb84e301061044237854d020205dc131884f0aee180c0068641013d001600580170006001405384ad00690016002803508463e640644005813a138c01a8423000a10441bf843b07ae4074256808b0282040442780711daa02da005c01f012a00d41de8003074a112c1d4800b0b6e016405a82b501fa3b4200fc003006a015c298847d0069005e0138003001600d406783d508de033c01a84ad01f60f542258c9d1da2079c7bb83ef00c1000e0138017015601d4016802101aa138c00180fb003e00d4210814901060f5c843808b08620844128401f800603ec0a4803509c601fc1d98e7d00f6010c0ec890900fa044400f81f304c6154406b407b8292120404784cf01d5000e01a84e3000a108c80e820f210a050400183d7011605da010c02d015601d406580c700f603ec002802101cd01ee01a8e7d01d20f5c063807b151611bc10880a5019101ee04d80e6805b02ac03a80bf01ca035401a83d709c600b407d842308fa407404581410202213c03d802101b501ee208837f09c60264070843b00f500b6240814901d600b405d40bf815601d405f80e480a3106402840bf800a03ec4f1803507ae001407d81490832108427184810116144442b879d0062006a03ac0ab00ea00d405f80d3013901d603a80bf86d600d2049c0350896271c07d4075821e002c03a408b8a9a003c2344075806a022c07d800500ea191c08480ba80eb01d405d407b9daa02fa03ac0050042024c08980f100ea01ea089c005006a00841cf824300e101d601a806900ea01c2045c08b08760e04013800901ca03ac27184190066052410080ac811700d420e83c9008a0e6421d8381004e167c2c980171b3e1064271848b006a01b405d8eb90b16022c00d84a30159043e28680348017002c01a4109804201c2035c1ff00d503fe2a6800f1fd5036e74f807a8173105c05c402d89c611042f6841b01060dfc01b802d17d644cc3ce8819012e18341ca408595de2ba41a882b718ad01460fb80848047014401140b9890202a200bc017017101ae2f788fe80cf01ac033408b884206b201fc67d00172ec401f808b0f06112c29f83d501da09c47b783131da2101c2118b9b176e2ea459f837f040a2ebc5e08b93173e138c37886570876002a045c965007e3fec5d7808b0ace2f02045c56101da2ea45de8b9b020e2e4a03acf6f011500a610080da801f003c22680751cfa035a007c035004a003c03a8001000d003e0078b630099003e012815508320094014803508a606341c0825309c6003c02d910901dd01d6012855100ea11340554075804a1ce428080c2804b115c2248034801f072400780bd018200940aa407386be01ca02ec4570351001600280bb000a017412989c680bb02c403a4005a0720012014c00100690016084801b004e001401a847d0432023c056809d011217cc38f843d0fca)) (q (ReplayFast.packedGroup 5 0xc004803f00521ce400b800107ae007400f801100861ad40f2401f808e00e40f640118012000c00883d7013e007a00ec011007e00a435b80210086108400f40178e72002400c8421002e000c008803f0086007a00cc00907ae023200bc0050cd619cc38b4001800a0004004401184360042001c00900521ce40118005001200a401b80310e72000c35b803b005a00fc1eb8013000223c401a90bb002e057c19b401780fe04947e08332800700640018acd0076002457a800507ae004c013801c800700140048003000200fc014855d01260f5c4918062800700241eb80030027048402080768007001439c8009007600a401b803102be005c09b802f00260b2c335867300061c5a009c0090e7200640098b0107ae2bd4014803700f600fc0258b0b0eba2c1a025c4d700fa27a414c402f807e13a47f986b500860bb2009c005005e004c2a88060807740d4004402f95ea009e1378b068033006400480290e72008e02382f10072408a00cc00907ae008c00c80cd0011008e00280190d6a002401f8029004e0bdc01b803100da0f5c02e806302be30d4565874b158d00665ed825c801300645b180990046002c00c8b63006e013404e805f14f20024015c79300ea3b3c04a4023800a0064058802e803300140818175013a00f432b801100160134019805f00d6030200acb6300210026002873900120554026809d020629e420c84e30f32097c1318eff0de2050c2888175008a0f440d74009818600162a580150856021c015810d013a030405881c9007a2d8c058804d03ee19441118005017a01a438f81550fc21e1c00480370f821e6c01d822700ea015406281610031001601580b10e2a10ac10b8023010a2ba4002836517fe2c12015c71501622d8c02785770182013404e81c90066012c0a1802b017a038c077402b882a00f45b1871f00561f7c01d881d21720702027cba30345012e2c980ee808f023c0234039811e026a008c04f00e2050c0278059018210a40258057154602040a0810302a2105c11384e5007206340458010807302f407780390aee3bba01cc381013a031401c8181011200f45e581050f861e1421d83e100a605540b0807480b310a484f405782ea013e1eb805c809301240f9804f00e2015c788807280af00f40f981f91e220342027d0370093019c024804f007e016402b81f717c2010a02bc0670092013c02c803f00ae010a02cc03f040a07fc02d8042809f019c0278b6100de0192027c04f03f20164076806700cb010c024404f80ce01245a28b47008700a401b806507ae010c03c8030803b0074027801280c700dc020803100c601e603c88b500ed) (q (ReplayFast.packedGroup 3 0x4e0008db8802300046d2400f80022f0a005c03f000d002600d8007801e0014003800b012200dc081809d0132106402f80330056025a003c0070162002c5b18013007a2e8c04e818f0392013402f8099006629e420c879b0f261e5c3cc87871d9e1eac77f80110286109c02283d107322c3407c800908fe122c05e80f50e3e04c411340118016001c5b180b1009a004c04e803d039200cc02f8010800f00040034013800a040a008c15500a20302007c015009900260028103013a29e43cc8eff083200941f4800f02aa138c1318511028611fc022839680030024000804908420062000c0090002000e1eb80128003) (ReplayFast.packedGroup 2 0x801d00350006000800f001500060018009000200140088017002602e400c800d0029000e00180068017002c0218006803b0f5c003400d801a001a00dd079000d00060008082803300047084005800200146ff4009801200046ed40178002350200ac0011c19)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31319 : (runProg 6 (evenMask 217) (s31319,get4 s31319 0) p31319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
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
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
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
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h52 h68 h80 h85 h94 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31319 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1107,Z4526,Z1107,Z1107⟩,⟨(R u101 Z1902 101),(R Z6614 u52 52),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2755,(R (R (R Z7479 u16 16) u52 52) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z194,Z3824,Z194,Z194⟩,⟨(R (R Z1252 u72 72) u120 120),Z4669,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2135,Z6995,Z2135,Z2135⟩,⟨(R u121 Z2945 121),Z7745,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4156,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1470 u30 30),Z5493,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2329,Z7134,Z2329,Z2329⟩,(R u94 Z3194 94)⟩,⟨⟨(R u1 Z836 1),Z4362,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6233 u16 16) u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2563 u52 52),(R Z7323 u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1151,Z4562,Z1151,Z1151⟩,⟨(R u101 Z1934 101),Z6907,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2802 u120 120),Z7509,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨(R u94 Z1351 94),Z4704,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2170,(R Z7027 u52 52),Z2170,Z2170⟩,⟨(R u121 Z2977 121),(R Z7804 u52 52),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4204,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u94 Z1539 94),Z5750,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2377,(R (R Z7173 u16 16) u80 80),Z2377,Z2377⟩,Z3239⟩,⟨⟨Z931,(R Z4406 u120 120),Z931,Z931⟩,⟨Z1773,(R (R Z6316 u16 16) u80 80),Z1773,Z1773⟩,⟨Z2588,(R (R Z7408 u16 16) u80 80),Z2588,Z2588⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3713,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1194,Z4596,Z1194,Z1194⟩,⟨(R u37 Z1972 37),(R (R Z6934 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2854 u120 120),(R (R Z7593 u52 52) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z4068,(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨(R u91 Z1385 91),(R Z5069 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2257 108),(R (R Z7070 u16 16) u80 80),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z671,Z4260,Z671,Z671⟩,⟨(R u27 Z1558 27),(R (R Z6044 u16 16) u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2418,(R (R Z7201 u16 16) u80 80),Z2418,Z2418⟩,Z3268⟩,⟨⟨Z985,Z4448,Z985,Z985⟩,⟨(R u68 Z1851 68),(R (R Z6346 u16 16) u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2641,(R (R Z7428 u16 16) u80 80),Z2641,Z2641⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u8 Z1213 8),(R Z4636 u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2030 8),Z6956,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R Z2884 u52 52),Z7661,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z481,Z4116,Z481,Z481⟩,⟨(R u27 Z1402 27),(R Z5309 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,(R Z7097 u85 85),Z2276,Z2276⟩,(R u57 Z3118 57)⟩,⟨⟨Z724,Z4316,Z724,Z724⟩,⟨(R u91 Z1598 91),Z6092,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2472 108),(R Z7279 u52 52),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3284⟩,⟨⟨(R u68 Z1031 68),Z4488,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1879 37),(R Z6440 u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2695 u120 120),(R (R Z7456 u16 16) u80 80),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 Z1132 94),Z4534,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1906 37),Z6622,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2766,(R (R (R Z7483 u16 16) u52 52) u80 80),Z2766,Z2766⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3830,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4676,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2144 108),(R Z7005 u52 52),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2949 57),(R Z7759 u52 52),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4166,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1527 94),Z5506,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2342,Z7143,Z2342,Z2342⟩,Z3198⟩,⟨⟨Z883,Z4372,Z883,Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6254,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2571,Z7340,Z2571,Z2571⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,(R Z4573 u120 120),Z1161,Z1161⟩,⟨(R u101 Z1938 101),(R Z6913 u52 52),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2806,Z7528,Z2806,Z2806⟩⟩,⟨⟨(R u8 Z310 8),Z3876,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u27 Z1364 27),(R Z4712 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2197 108),Z7037,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2981 121),(R Z7813 u52 52),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z621,Z4220,Z621,Z621⟩,⟨(R u94 Z1543 94),(R Z5847 u120 120),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2383,Z7186,Z2383,Z2383⟩,Z3246⟩,⟨⟨Z935,Z4416,Z935,Z935⟩,⟨Z1812,(R (R Z6326 u16 16) u80 80),Z1812,Z1812⟩,⟨Z2593,(R (R (R Z7413 u16 16) u80 80) u85 85),Z2593,Z2593⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1198 u85 85),(R Z4606 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1986 101),(R (R Z6940 u16 16) u80 80),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2861,(R Z7607 u85 85),Z2861,Z2861⟩⟩,⟨⟨(R u65 Z437 65),Z4080,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1390 91),Z5096,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2261 108),(R (R Z7076 u16 16) u80 80),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z689,Z4280,Z689,Z689⟩,⟨(R u27 Z1565 27),Z6054,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,(R Z7211 u52 52),Z2432,Z2432⟩,Z3272⟩,⟨⟨(R (R Z1013 u4 4) u52 52),(R Z4456 u120 120),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u108 Z1855 108),Z6366,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2646,(R (R Z7432 u16 16) u80 80),Z2646,Z2646⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3780,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1218 8),Z4644,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2059 u72 72),(R Z6963 u85 85),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u57 Z2929 57),Z7665,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z492,Z4130,Z492,Z492⟩,⟨(R u91 Z1422 91),(R Z5427 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2290 37),(R Z7105 u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z764,Z4332,Z764,Z764⟩,⟨(R Z1628 u30 30),(R (R Z6110 u16 16) u80 80),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2485 u80 80),(R (R (R Z7294 u16 16) u80 80) u85 85),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3296⟩,⟨⟨(R u68 Z1035 68),(R Z4498 u120 120),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1889 101),Z6462,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2699 u120 120),(R (R Z7460 u16 16) u80 80),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1136 94),Z4542,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1910 37),(R (R Z6886 u16 16) u80 80),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2775,(R (R Z7487 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1307,Z4684,Z1307,Z1307⟩,⟨(R u108 Z2154 108),(R Z7012 u52 52),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2953 57),Z7766,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z565,(R Z4176 u120 120),Z565,Z565⟩,⟨(R u94 Z1531 94),Z5637,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2351,(R Z7159 u52 52),Z2351,Z2351⟩,(R u94 Z3202 94)⟩,⟨⟨Z901,Z4386,Z901,Z901⟩,⟨Z1734,(R (R Z6296 u16 16) u80 80),Z1734,Z1734⟩,⟨Z2578,(R (R (R Z7398 u16 16) u80 80) u85 85),Z2578,Z2578⟩,Z3341⟩⟩,⟨⟨⟨Z35,Z3668,Z35,Z35⟩,⟨Z1170,Z4580,Z1170,Z1170⟩,⟨Z1958,(R Z6919 u85 85),Z1958,Z1958⟩,⟨Z2824,Z7544,Z2824,Z2824⟩⟩,⟨⟨(R Z349 u72 72),Z3882,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1377 27),(R Z4720 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2222,Z7050,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7849 u52 52),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z643,Z4236,Z643,Z643⟩,⟨(R u94 Z1547 94),Z5851,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2395,(R (R Z7192 u16 16) u80 80),Z2395,Z2395⟩,Z3259⟩,⟨⟨(R u27 Z954 27),Z4428,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,(R (R (R Z6334 u16 16) u52 52) u80 80),Z1817,Z1817⟩,⟨(R Z2619 u52 52),(R (R (R Z7418 u16 16) u80 80) u85 85),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3745,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1202,Z4614,Z1202,Z1202⟩,⟨(R u101 Z1996 101),(R (R Z6944 u16 16) u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2868,(R (R Z7628 u52 52) u85 85),Z2868,Z2868⟩⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,⟨Z1394,(R Z5111 u120 120),Z1394,Z1394⟩,⟨(R u108 Z2265 108),(R (R Z7080 u16 16) u80 80),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u94 Z705 94),Z4292,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1584 91),Z6066,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2438,Z7235,Z2438,Z2438⟩,Z3276⟩,⟨⟨(R u68 Z1021 68),Z4464,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z6410 u85 85),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2681,(R (R Z7447 u16 16) u80 80),Z2681,Z2681⟩,Z3508⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3789,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1228,Z4656,Z1228,Z1228⟩,⟨(R (R Z2063 u72 72) u120 120),(R Z6970 u85 85),(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨(R u121 Z2934 121),Z7685,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z507,Z4138,Z507,Z507⟩,⟨(R u91 Z1426 91),Z5461,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),Z7113,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3172⟩,⟨⟨Z770,Z4346,Z770,Z770⟩,⟨(R (R Z1632 u16 16) u30 30),Z6132,(R (R Z1632 u16 16) u30 30),(R (R Z1632 u16 16) u30 30)⟩,⟨(R u121 Z2523 121),(R (R Z7299 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3306⟩,⟨⟨Z1067,Z4508,Z1067,Z1067⟩,⟨(R u101 Z1893 101),Z6534,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2714 37),(R (R Z7465 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,Z4550,Z1140,Z1140⟩,⟨(R u37 Z1914 37),Z6900,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2779,(R Z7493 u85 85),Z2779,Z2779⟩⟩,⟨⟨(R Z294 u72 72),Z3862,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1330 u30 30),Z4692,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2158 108),Z7022,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2973 121),(R Z7787 u52 52),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4184,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨(R u94 Z1535 94),Z5737,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2368,(R Z7168 u52 52),Z2368,Z2368⟩,Z3211⟩,⟨⟨Z920,Z4398,Z920,Z920⟩,⟨Z1761,(R (R Z6304 u16 16) u80 80),Z1761,Z1761⟩,⟨Z2583,(R (R Z7403 u16 16) u80 80),Z2583,Z2583⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,Z4588,Z1182,Z1182⟩,⟨(R u37 Z1962 37),Z6930,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2831,(R Z7568 u85 85),Z2831,Z2831⟩⟩,⟨⟨(R u8 Z357 8),Z3951,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u91 Z1381 91),Z4728,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2253 108),Z7056,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z665,Z4244,Z665,Z665⟩,⟨(R u94 Z1551 94),Z5872,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2406,(R (R Z7197 u16 16) u80 80),Z2406,Z2406⟩,Z3264⟩,⟨⟨(R u91 Z971 91),Z4440,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1846 108),(R (R Z6339 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2627,(R (R (R Z7422 u16 16) u80 80) u85 85),Z2627,Z2627⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3750,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1209 8),Z4622,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2000 101),Z6949,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2875,(R Z7648 u52 52),Z2875,Z2875⟩⟩,⟨⟨Z472,(R Z4108 u120 120),Z472,Z472⟩,⟨(R u27 Z1398 27),Z5230,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2269 108),Z7087,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z715,Z4304,Z715,Z715⟩,⟨(R u91 Z1591 91),Z6080,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2462 108),(R Z7253 u52 52),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3280⟩,⟨⟨(R u68 Z1027 68),Z4472,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1863 68),(R Z6420 u85 85),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2688,(R (R Z7451 u16 16) u80 80),Z2688,Z2688⟩,Z3515⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3817,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1248 u72 72),Z4662,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2100 121),Z6979,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),Z7738,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z511,Z4146,Z511,Z511⟩,⟨(R u91 Z1430 91),(R Z5469 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2316 101),Z7128,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3186⟩,⟨⟨(R Z774 u80 80),(R Z4355 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u94 Z1647 94),Z6194,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2551,(R (R Z7304 u16 16) u80 80),Z2551,Z2551⟩,Z3313⟩,⟨⟨Z1099,Z4518,Z1099,Z1099⟩,⟨(R u101 Z1897 101),Z6564,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),(R (R (R Z7475 u16 16) u52 52) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1108,Z4528,Z1108,Z1108⟩,⟨(R u101 Z1903 101),(R Z6616 u52 52),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2760,(R (R Z7480 u16 16) u80 80),Z2760,Z2760⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3825,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4670,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2138 u44 44),Z6996,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2946,Z7746,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z541 91),Z4158,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1476 94),(R Z5503 u120 120),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2330,Z7135,Z2330,Z2330⟩,Z3195⟩,⟨⟨(R u65 Z859 65),Z4364,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6234 u16 16) u80 80),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2567 u52 52),(R Z7324 u85 85),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1152,Z4564,Z1152,Z1152⟩,⟨(R u101 Z1935 101),Z6909,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R Z2803 u120 120),Z7510,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R u94 Z1352 94),Z4706,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2188,(R Z7031 u52 52),Z2188,Z2188⟩,⟨(R u121 Z2978 121),Z7806,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4210,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1540 94),Z5751,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2379,Z7178,Z2379,Z2379⟩,Z3240⟩,⟨⟨Z932,(R Z4408 u120 120),Z932,Z932⟩,⟨Z1786,(R (R Z6318 u16 16) u80 80),Z1786,Z1786⟩,⟨Z2590,(R (R Z7409 u16 16) u80 80),Z2590,Z2590⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3715,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1195 u85 85),Z4598,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1973 37),(R (R Z6936 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2855 u120 120),(R Z7595 u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z406,Z4070,Z406,Z406⟩,⟨(R u91 Z1387 91),Z5077,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2258 108),(R (R Z7072 u16 16) u80 80),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z676,Z4264,Z676,Z676⟩,⟨(R u27 Z1559 27),Z6046,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,Z7205,Z2427,Z2427⟩,Z3269⟩,⟨⟨Z989,Z4450,Z989,Z989⟩,⟨(R u108 Z1852 108),(R (R Z6348 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2642,(R (R Z7429 u16 16) u80 80),Z2642,Z2642⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1215 8),Z4638,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2031 8),Z6958,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R Z2885 u52 52),Z7662,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z483,Z4118,Z483,Z483⟩,⟨(R u27 Z1403 27),(R Z5378 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),(R Z7099 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z739,Z4320,Z739,Z739⟩,⟨Z1603,Z6094,Z1603,Z1603⟩,⟨(R u108 Z2473 108),Z7280,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3291⟩,⟨⟨(R u68 Z1032 68),Z4490,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1881 37),(R Z6444 u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2696 u120 120),(R (R (R Z7457 u16 16) u52 52) u80 80),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1133,Z4536,Z1133,Z1133⟩,⟨(R u37 Z1907 37),Z6624,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2768,(R (R (R Z7484 u16 16) u52 52) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3835,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4678 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),Z7006,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2950 57),(R Z7763 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4168,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1528 94),Z5507,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2345,Z7146,Z2345,Z2345⟩,(R u94 Z3199 94)⟩,⟨⟨Z894,Z4376,Z894,Z894⟩,⟨Z1712,Z6256,Z1712,Z1712⟩,⟨Z2573,(R Z7358 u52 52),Z2573,Z2573⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1162,(R Z4574 u120 120),Z1162,Z1162⟩,⟨(R u101 Z1939 101),Z6915,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2811,(R Z7535 u52 52),Z2811,Z2811⟩⟩,⟨⟨Z326,Z3879,Z326,Z326⟩,⟨(R u27 Z1365 27),(R Z4714 u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2198 108),(R (R Z7038 u16 16) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2982 121),Z7815,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z628,Z4226,Z628,Z628⟩,⟨(R u94 Z1544 94),(R Z5848 u120 120),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2385,(R (R Z7188 u16 16) u80 80),Z2385,Z2385⟩,Z3247⟩,⟨⟨Z936,Z4418,Z936,Z936⟩,⟨Z1813,(R (R Z6328 u16 16) u80 80),Z1813,Z1813⟩,⟨Z2594,(R (R (R Z7414 u16 16) u80 80) u85 85),Z2594,Z2594⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1199,(R Z4608 u120 120),Z1199,Z1199⟩,⟨(R u101 Z1987 101),(R (R Z6941 u16 16) u80 80),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2862,(R (R Z7608 u52 52) u85 85),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z441 65),Z4082,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1391 91),(R Z5098 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2262 108),(R (R Z7077 u16 16) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u108 Z3092 108)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4286,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u27 Z1566 27),Z6056,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2434,Z7212,Z2434,Z2434⟩,Z3273⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z4458,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1856,Z6370,Z1856,Z1856⟩,⟨Z2675,(R (R Z7433 u16 16) u80 80),Z2675,Z2675⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3782,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1219,Z4646,Z1219,Z1219⟩,⟨(R (R Z2060 u72 72) u120 120),(R Z6966 u85 85),(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨(R u121 Z2930 121),Z7679,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z497,Z4132,Z497,Z497⟩,⟨(R u91 Z1423 91),Z5433,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),Z7108,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z765,Z4336,Z765,Z765⟩,⟨(R (R Z1629 u16 16) u30 30),(R (R Z6112 u16 16) u80 80),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R u57 Z2490 57),(R (R Z7295 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3297⟩,⟨⟨Z1037,(R Z4500 u120 120),Z1037,Z1037⟩,⟨(R u101 Z1890 101),Z6464,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2700,(R (R Z7462 u16 16) u80 80),Z2700,Z2700⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,Z4544,Z1137,Z1137⟩,⟨(R u37 Z1911 37),Z6891,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2776,(R (R Z7488 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z261 8),Z3859,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1321,Z4686,Z1321,Z1321⟩,⟨(R u108 Z2155 108),Z7013,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2954 57),Z7771,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z4178,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R u94 Z1532 94),(R Z5734 u120 120),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2353,Z7161,Z2353,Z2353⟩,(R u94 Z3203 94)⟩,⟨⟨Z906,Z4388,Z906,Z906⟩,⟨Z1735,(R (R (R Z6298 u16 16) u80 80) u85 85),Z1735,Z1735⟩,⟨Z2579,(R (R Z7399 u16 16) u80 80),Z2579,Z2579⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1173,Z4582,Z1173,Z1173⟩,⟨(R u37 Z1959 37),Z6920,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2827,(R Z7553 u52 52),Z2827,Z2827⟩⟩,⟨⟨(R Z350 u72 72),Z3883,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1378 91),Z4722,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2250 108),Z7051,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z645,(R Z4238 u120 120),Z645,Z645⟩,⟨(R u94 Z1548 94),(R Z5869 u120 120),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2401,(R (R Z7193 u16 16) u80 80),Z2401,Z2401⟩,Z3260⟩,⟨⟨(R u91 Z964 91),Z4430,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1818,(R (R (R Z6336 u16 16) u52 52) u80 80),Z1818,Z1818⟩,⟨Z2621,(R (R (R (R Z7419 u16 16) u52 52) u80 80) u85 85),Z2621,Z2621⟩,Z3433⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨(R u8 Z1204 8),Z4616,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1997 101),(R (R Z6945 u16 16) u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2869,(R Z7631 u85 85),Z2869,Z2869⟩⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,⟨(R u27 Z1395 27),(R Z5144 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2266 108),(R (R Z7081 u16 16) u80 80),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u108 Z3098 108)⟩,⟨⟨Z706,(R Z4298 u120 120),Z706,Z706⟩,⟨(R u91 Z1585 91),Z6070,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2443,Z7248,Z2443,Z2443⟩,Z3277⟩,⟨⟨Z1022,Z4466,Z1022,Z1022⟩,⟨(R u68 Z1860 68),(R Z6412 u85 85),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2682,(R (R Z7448 u16 16) u80 80),Z2682,Z2682⟩,Z3509⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3810,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1229,(R Z4657 u120 120),Z1229,Z1229⟩,⟨Z2064,Z6972,Z2064,Z2064⟩,⟨(R u121 Z2935 121),Z7735,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z508,Z4140,Z508,Z508⟩,⟨(R u91 Z1427 91),Z5462,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),(R Z7114 u52 52),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3180 u30 30)⟩,⟨⟨(R Z771 u80 80),Z4348,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u94 Z1634 94),Z6138,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2529 121),(R (R Z7301 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3309⟩,⟨⟨Z1095,Z4512,Z1095,Z1095⟩,⟨(R u101 Z1894 101),Z6538,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2716 37),(R (R Z7466 u16 16) u80 80),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 Z1141 94),Z4552,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1915 37),Z6901,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2797,(R Z7498 u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z295 u72 72),Z3863,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1331,(R Z4696 u120 120),Z1331,Z1331⟩,⟨(R u108 Z2159 108),(R Z7023 u52 52),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2974 121),Z7789,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z593 68),Z4186,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u94 Z1536 94),(R Z5747 u120 120),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2371,(R Z7169 u52 52),Z2371,Z2371⟩,Z3219⟩,⟨⟨Z922,Z4400,Z922,Z922⟩,⟨Z1762,(R (R Z6310 u16 16) u80 80),Z1762,Z1762⟩,⟨Z2584,(R (R Z7405 u16 16) u80 80),Z2584,Z2584⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1183,Z4590,Z1183,Z1183⟩,⟨(R u37 Z1969 37),Z6931,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2832,(R Z7570 u85 85),Z2832,Z2832⟩⟩,⟨⟨(R u8 Z363 8),Z4052,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1382 91),Z4732,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2254 108),Z7067,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z666,Z4248,Z666,Z666⟩,⟨(R u94 Z1552 94),Z6030,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2407,(R (R (R Z7198 u16 16) u52 52) u80 80),Z2407,Z2407⟩,Z3265⟩,⟨⟨(R u91 Z973 91),Z4442,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u68 Z1848 68),(R (R Z6340 u16 16) u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2630,(R (R Z7424 u16 16) u80 80),Z2630,Z2630⟩,Z3439⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3752,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1210,Z4626,Z1210,Z1210⟩,⟨Z2011,Z6951,Z2011,Z2011⟩,⟨Z2879,Z7649,Z2879,Z2879⟩⟩,⟨⟨Z475,Z4110,Z475,Z475⟩,⟨(R u27 Z1399 27),(R Z5231 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2270 108),(R Z7091 u52 52),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u94 Z716 94),Z4306,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1592 91),(R Z6086 u52 52),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2463,Z7254,Z2463,Z2463⟩,Z3281⟩,⟨⟨Z1028,Z4478,Z1028,Z1028⟩,⟨(R u108 (R u68 Z1864 68) 108),(R (R Z6434 u52 52) u85 85),(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨Z2689,(R (R Z7452 u16 16) u80 80),Z2689,Z2689⟩,Z3517⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3818,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R Z1249 u120 120),Z4664,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2106 121),Z6980,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),Z7739,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,⟨Z1447,Z5472,Z1447,Z1447⟩,⟨(R u101 Z2317 101),Z7129,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u94 Z3188 94)⟩,⟨⟨(R Z775 u80 80),(R Z4356 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1657 u80 80),Z6196,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2560,(R (R Z7305 u16 16) u80 80),Z2560,Z2560⟩,(R Z3314 u120 120)⟩,⟨⟨Z1101,Z4520,Z1101,Z1101⟩,⟨(R u101 Z1898 101),Z6578,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),(R (R Z7476 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1111,Z4530,Z1111,Z1111⟩,⟨(R u101 Z1904 101),Z6618,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2762,(R (R Z7481 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3828,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4672,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2140 u44 44),(R Z6997 u52 52),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2947 57),(R Z7755 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4162,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1483 94),(R Z5504 u120 120),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2339,Z7137,Z2339,Z2339⟩,Z3196⟩,⟨⟨(R u65 Z866 65),Z4366,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6235 u16 16) u80 80),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2568,(R Z7331 u85 85),Z2568,Z2568⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1158,Z4566,Z1158,Z1158⟩,⟨(R u101 Z1936 101),Z6911,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,Z7525,Z2804,Z2804⟩⟩,⟨⟨(R u8 Z306 8),Z3874,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1357,Z4708,Z1357,Z1357⟩,⟨(R Z2193 u44 44),(R Z7032 u52 52),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2979 121),Z7810,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4212,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u94 Z1541 94),Z5752,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2380,Z7182,Z2380,Z2380⟩,Z3241⟩,⟨⟨Z933,Z4410,Z933,Z933⟩,⟨Z1787,(R (R Z6320 u16 16) u80 80),Z1787,Z1787⟩,⟨Z2591,(R (R Z7410 u16 16) u80 80),Z2591,Z2591⟩,Z3393⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3716,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1196 u85 85),Z4602,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1974 37),(R (R Z6937 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2856 u120 120),(R Z7600 u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4076,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1388 91),(R Z5084 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2259 108),(R (R Z7073 u16 16) u80 80),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z678,Z4270,Z678,Z678⟩,⟨(R u27 Z1560 27),(R Z6050 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2429,Z7207,Z2429,Z2429⟩,Z3270⟩,⟨⟨(R Z1011 u52 52),Z4452,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z6362,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2644,(R (R (R Z7430 u16 16) u52 52) u80 80),Z2644,Z2644⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3775,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1216,Z4640,Z1216,Z1216⟩,⟨Z2032,(R Z6959 u85 85),Z2032,Z2032⟩,⟨(R u57 Z2915 57),(R Z7663 u52 52),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z484,Z4122,Z484,Z484⟩,⟨(R u27 Z1404 27),Z5402,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2285 37),(R (R Z7103 u52 52) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z761,Z4326,Z761,Z761⟩,⟨Z1606,Z6096,Z1606,Z1606⟩,⟨Z2475,Z7285,Z2475,Z2475⟩,Z3293⟩,⟨⟨Z1033,Z4492,Z1033,Z1033⟩,⟨(R u37 Z1885 37),Z6454,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2697,(R (R Z7458 u16 16) u80 80),Z2697,Z2697⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1134,(R Z4538 u120 120),Z1134,Z1134⟩,⟨(R u37 Z1908 37),(R Z6696 u52 52),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2771,(R (R (R Z7485 u16 16) u52 52) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3840,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4680 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2147 108),Z7007,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2951 57),(R Z7764 u52 52),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4172,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1529 94),Z5508,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2348,Z7149,Z2348,Z2348⟩,(R u94 Z3200 94)⟩,⟨⟨Z896,Z4380,Z896,Z896⟩,⟨Z1726,Z6291,Z1726,Z1726⟩,⟨Z2574,Z7368,Z2574,Z2574⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1163,(R Z4576 u120 120),Z1163,Z1163⟩,⟨(R u101 Z1940 101),Z6916,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2813,(R Z7542 u52 52),Z2813,Z2813⟩⟩,⟨⟨(R Z347 u72 72),Z3880,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1371 27),(R Z4716 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2201 108),Z7043,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7816,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z637,Z4230,Z637,Z637⟩,⟨(R u94 Z1545 94),(R Z5849 u120 120),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2388,(R (R (R Z7189 u16 16) u80 80) u85 85),Z2388,Z2388⟩,Z3257⟩,⟨⟨(R u27 Z941 27),Z4420,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1814,(R (R Z6329 u16 16) u80 80),Z1814,Z1814⟩,⟨Z2606,(R (R (R Z7415 u16 16) u80 80) u85 85),Z2606,Z2606⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1200 u85 85),Z4610,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1988 101),(R (R (R Z6942 u16 16) u52 52) u80 80),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2863,(R Z7609 u85 85),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1392 91),Z5101,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2263 108),(R (R (R Z7078 u16 16) u52 52) u80 80),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z702,Z4288,Z702,Z702⟩,⟨(R u27 Z1571 27),Z6062,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,(R Z7226 u85 85),Z2435,Z2435⟩,Z3274⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z4460,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u68 Z1857 68),Z6372,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2676,(R (R Z7444 u16 16) u80 80),Z2676,Z2676⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3784,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u8 Z1220 8),Z4650,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R Z2061 u72 72) u120 120),(R (R Z6967 u52 52) u85 85),(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨(R u121 Z2931 121),(R Z7682 u52 52),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z504,Z4134,Z504,Z504⟩,⟨(R u91 Z1424 91),Z5454,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2299,Z7109,Z2299,Z2299⟩,Z3155⟩,⟨⟨Z766,Z4342,Z766,Z766⟩,⟨(R (R Z1630 u16 16) u30 30),Z6122,(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,⟨(R u121 Z2516 121),(R (R Z7297 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3300⟩,⟨⟨Z1044,Z4502,Z1044,Z1044⟩,⟨(R u101 Z1891 101),Z6484,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2703 37),(R (R Z7463 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 Z1138 94),Z4546,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z1912 37),Z6896,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2777,(R Z7489 u85 85),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z263 8),Z3860,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1327,Z4688,Z1327,Z1327⟩,⟨(R u108 Z2156 108),Z7014,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2955 57),Z7773,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4180,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u94 Z1533 94),Z5735,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2354,(R Z7163 u52 52),Z2354,Z2354⟩,(R u94 Z3204 94)⟩,⟨⟨Z908,Z4394,Z908,Z908⟩,⟨Z1737,(R (R (R Z6300 u16 16) u80 80) u85 85),Z1737,Z1737⟩,⟨Z2580,(R (R Z7401 u16 16) u80 80),Z2580,Z2580⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,Z4584,Z1180,Z1180⟩,⟨(R u37 Z1960 37),Z6922,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2829,Z7554,Z2829,Z2829⟩⟩,⟨⟨Z352,Z3884,Z352,Z352⟩,⟨(R u91 Z1379 91),Z4724,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2251 108),Z7052,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z647,(R Z4240 u120 120),Z647,Z647⟩,⟨(R u94 Z1549 94),(R Z5870 u120 120),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2403,(R (R Z7194 u16 16) u80 80),Z2403,Z2403⟩,Z3262⟩,⟨⟨(R u91 Z967 91),Z4434,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1819,(R (R Z6337 u16 16) u80 80),Z1819,Z1819⟩,⟨Z2623,(R (R (R Z7420 u16 16) u80 80) u85 85),Z2623,Z2623⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3747,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u8 Z1207 8),Z4618,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1998 101),(R Z6946 u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2873,Z7643,Z2873,Z2873⟩⟩,⟨⟨Z465,Z4102,Z465,Z465⟩,⟨(R u27 Z1396 27),(R Z5153 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2267 108),Z7083,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3100⟩,⟨⟨(R u94 Z707 94),(R Z4300 u120 120),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1586 91),Z6072,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2449,Z7251,Z2449,Z2449⟩,Z3278⟩,⟨⟨(R u68 Z1025 68),Z4468,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u108 Z1861 108),(R Z6414 u85 85),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2683,(R (R (R Z7449 u16 16) u52 52) u80 80),Z2683,Z2683⟩,Z3510⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3813,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨Z1232,(R Z4658 u120 120),Z1232,Z1232⟩,⟨(R u57 Z2067 57),Z6974,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2936 121),Z7736,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z509,Z4142,Z509,Z509⟩,⟨(R u91 Z1428 91),Z5463,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2311 101),Z7115,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3181 u30 30)⟩,⟨⟨(R Z772 u80 80),Z4352,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u94 Z1636 94),(R (R Z6174 u16 16) u80 80),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2537,(R (R Z7302 u16 16) u80 80),Z2537,Z2537⟩,(R Z3311 u120 120)⟩,⟨⟨Z1096,Z4514,Z1096,Z1096⟩,⟨(R u101 Z1895 101),Z6558,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),(R (R Z7467 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u85 85),Z4554,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1932 101),(R (R Z6902 u16 16) u80 80),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2800 u120 120),(R Z7500 u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3864,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u94 Z1344 94),Z4698,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2162,Z7024,Z2162,Z2162⟩,⟨(R u121 Z2975 121),(R Z7791 u52 52),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4188,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u94 Z1537 94),(R Z5748 u120 120),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2374,Z7170,Z2374,Z2374⟩,Z3233⟩,⟨⟨Z924,Z4402,Z924,Z924⟩,⟨Z1763,(R (R Z6312 u16 16) u80 80),Z1763,Z1763⟩,⟨Z2585,(R (R Z7406 u16 16) u80 80),Z2585,Z2585⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,Z4592,Z1184,Z1184⟩,⟨(R u37 Z1970 37),(R (R Z6932 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2850,(R Z7575 u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z369 8),Z4060,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1383 91),Z4988,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2255 108),(R (R Z7068 u16 16) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3052⟩,⟨⟨Z669,Z4250,Z669,Z669⟩,⟨Z1553,Z6034,Z1553,Z1553⟩,⟨Z2414,(R (R Z7199 u16 16) u80 80),Z2414,Z2414⟩,Z3266⟩,⟨⟨(R u91 Z977 91),Z4444,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1849 108),(R (R Z6342 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2632,(R (R Z7425 u16 16) u80 80),Z2632,Z2632⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u8 Z1211 8),Z4628,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2028,Z6953,Z2028,Z2028⟩,⟨(R Z2880 u52 52),Z7650,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z478,Z4112,Z478,Z478⟩,⟨(R u27 Z1400 27),Z5234,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2272 108),Z7092,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u94 Z717 94),Z4308,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1596 91),(R Z6088 u52 52),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2466 108),Z7255,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3282⟩,⟨⟨(R u68 Z1029 68),Z4480,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1875 37),(R (R Z6436 u52 52) u85 85),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2693,(R (R Z7453 u16 16) u80 80),Z2693,Z2693⟩,Z3519⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3820,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4666,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2112,Z6992,Z2112,Z2112⟩,⟨(R u121 Z2941 121),Z7742,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4150,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1467,Z5474,Z1467,Z1467⟩,⟨(R u101 Z2320 101),Z7132,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3192⟩,⟨⟨Z776,Z4358,Z776,Z776⟩,⟨Z1659,Z6198,Z1659,Z1659⟩,⟨Z2561,(R (R Z7306 u16 16) u80 80),Z2561,Z2561⟩,(R Z3315 u120 120)⟩,⟨⟨Z1102,Z4522,Z1102,Z1102⟩,⟨(R u101 Z1899 101),Z6596,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),(R (R Z7477 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,Z4532,Z1114,Z1114⟩,⟨Z1905,Z6620,Z1905,Z1905⟩,⟨Z2764,(R (R Z7482 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3829,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4674,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2141 u44 44),Z7000,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2948 57),Z7756,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4164,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1499 u85 85),(R Z5505 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2341,(R Z7141 u52 52),Z2341,Z2341⟩,(R u94 Z3197 94)⟩,⟨⟨(R Z878 u85 85),Z4368,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6236 u16 16) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2570,Z7335,Z2570,Z2570⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1160,Z4568,Z1160,Z1160⟩,⟨(R u101 Z1937 101),Z6912,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2805 u120 120),(R Z7527 u52 52),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u8 Z308 8),Z3875,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u27 Z1363 27),(R Z4710 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2194 u44 44),Z7035,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2980 121),(R Z7812 u52 52),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z618,Z4216,Z618,Z618⟩,⟨(R u94 Z1542 94),(R Z5764 u120 120),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2382,(R Z7184 u52 52),Z2382,Z2382⟩,Z3245⟩,⟨⟨Z934,Z4412,Z934,Z934⟩,⟨Z1788,(R (R Z6325 u16 16) u80 80),Z1788,Z1788⟩,⟨Z2592,(R (R (R Z7411 u16 16) u80 80) u85 85),Z2592,Z2592⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1197 u85 85),Z4604,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1985 101),(R (R Z6938 u16 16) u80 80),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2857 u120 120),(R (R Z7601 u52 52) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1389 91),Z5091,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2260 108),(R (R Z7074 u16 16) u80 80),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3089⟩,⟨⟨Z680,Z4272,Z680,Z680⟩,⟨(R u27 Z1564 27),(R Z6052 u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2430,Z7209,Z2430,Z2430⟩,Z3271⟩,⟨⟨(R (R Z1012 u4 4) u52 52),(R Z4454 u120 120),(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u68 Z1854 68),Z6364,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2645,(R (R Z7431 u16 16) u80 80),Z2645,Z2645⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3776,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1217 8),Z4642,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2058 u120 120),(R Z6961 u85 85),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u57 Z2918 57),Z7664,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z485,Z4128,Z485,Z485⟩,⟨(R u91 Z1421 91),Z5421,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2287 37),(R Z7104 u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z763,Z4328,Z763,Z763⟩,⟨(R (R Z1627 u16 16) u30 30),Z6099,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u108 Z2478 108),(R (R Z7293 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3294⟩,⟨⟨(R u68 Z1034 68),Z4496,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z1888 37),Z6456,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R Z2698 u120 120),(R (R Z7459 u16 16) u80 80),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z1135 94),(R Z4540 u120 120),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1909 37),Z6885,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2774,(R (R Z7486 u16 16) u80 80),Z2774,Z2774⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3854,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4682,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2150,Z7010,Z2150,Z2150⟩,⟨(R u57 Z2952 57),(R Z7765 u52 52),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4174 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1530 94),(R Z5613 u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2350,Z7150,Z2350,Z2350⟩,Z3201⟩,⟨⟨Z898,Z4384,Z898,Z898⟩,⟨Z1733,(R (R Z6294 u16 16) u80 80),Z1733,Z1733⟩,⟨Z2577,Z7396,Z2577,Z2577⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1164,Z4578,Z1164,Z1164⟩,⟨(R u101 Z1941 101),(R (R Z6917 u16 16) u80 80),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2815,Z7543,Z2815,Z2815⟩⟩,⟨⟨(R Z348 u72 72),Z3881,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1372 27),(R Z4718 u120 120),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2205 108),(R Z7049 u52 52),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7817,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z640,Z4232,Z640,Z640⟩,⟨(R u94 Z1546 94),Z5850,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2392,(R (R Z7190 u16 16) u80 80),Z2392,Z2392⟩,Z3258⟩,⟨⟨(R u27 Z945 27),Z4426,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1815,(R (R Z6330 u16 16) u80 80),Z1815,Z1815⟩,⟨(R Z2616 u52 52),(R (R (R Z7417 u16 16) u80 80) u85 85),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,Z4612,Z1201,Z1201⟩,⟨(R u101 Z1995 101),(R (R Z6943 u16 16) u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2867,(R Z7610 u85 85),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z450 65),Z4094,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),Z5109,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2264 108),(R (R Z7079 u16 16) u80 80),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u108 Z3095 108)⟩,⟨⟨(R u94 Z703 94),Z4290,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1580 91),Z6064,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,Z7230,Z2437,Z2437⟩,Z3275⟩,⟨⟨(R u68 Z1018 68),Z4462,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u108 Z1858 108),(R Z6404 u85 85),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2677,(R (R Z7445 u16 16) u80 80),Z2677,Z2677⟩,Z3496⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3787,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u8 Z1221 8),Z4652,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2062 u72 72) u120 120),(R Z6968 u85 85),(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨(R u121 Z2932 121),(R Z7683 u52 52),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z506,Z4136,Z506,Z506⟩,⟨(R u91 Z1425 91),(R Z5460 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2304 101),Z7110,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3158⟩,⟨⟨Z768,Z4344,Z768,Z768⟩,⟨(R Z1631 u16 16),Z6130,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u121 Z2519 121),(R (R Z7298 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3302⟩,⟨⟨Z1065,Z4504,Z1065,Z1065⟩,⟨(R u101 Z1892 101),Z6488,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2710 37),(R (R (R Z7464 u16 16) u52 52) u80 80),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 Z1139 94),Z4548,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1913 37),Z6898,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2778,(R Z7491 u85 85),Z2778,Z2778⟩⟩,⟨⟨Z272,Z3861,Z272,Z272⟩,⟨(R Z1329 u30 30),Z4690,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2157 108),Z7015,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2956 57),Z7774,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4182,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u94 Z1534 94),Z5736,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2367,(R Z7167 u52 52),Z2367,Z2367⟩,Z3205⟩,⟨⟨Z911,Z4396,Z911,Z911⟩,⟨Z1760,(R (R Z6302 u16 16) u80 80),Z1760,Z1760⟩,⟨Z2582,(R (R Z7402 u16 16) u80 80),Z2582,Z2582⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1181,Z4586,Z1181,Z1181⟩,⟨(R u37 Z1961 37),(R Z6928 u52 52),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2830,Z7565,Z2830,Z2830⟩⟩,⟨⟨(R u8 Z356 8),Z3886,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 Z1380 91),Z4726,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2252 108),(R (R Z7053 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z648,Z4242,Z648,Z648⟩,⟨(R u94 Z1550 94),(R Z5871 u120 120),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2404,(R (R Z7196 u16 16) u80 80),Z2404,Z2404⟩,Z3263⟩,⟨⟨(R u91 Z970 91),Z4438,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1845,(R (R Z6338 u16 16) u80 80),Z1845,Z1845⟩,⟨Z2626,(R (R (R Z7421 u16 16) u80 80) u85 85),Z2626,Z2626⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3749,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1208,Z4620,Z1208,Z1208⟩,⟨(R u101 Z1999 101),Z6947,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2874,Z7644,Z2874,Z2874⟩⟩,⟨⟨Z471,(R Z4106 u120 120),Z471,Z471⟩,⟨(R u27 Z1397 27),Z5177,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2268 108),Z7085,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3105⟩,⟨⟨(R u94 Z714 94),Z4302,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1590 91),Z6078,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2460 u16 16) u44 44),Z7252,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3279⟩,⟨⟨Z1026,Z4470,Z1026,Z1026⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z6418 u85 85),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2687,(R (R Z7450 u16 16) u80 80),Z2687,Z2687⟩,Z3512⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3816,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1238,(R Z4660 u120 120),Z1238,Z1238⟩,⟨(R u57 Z2070 57),(R Z6978 u52 52),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2938 121),(R Z7737 u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z510,Z4144,Z510,Z510⟩,⟨(R u91 Z1429 91),Z5466,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2313 101),Z7116,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3183 u30 30)⟩,⟨⟨(R Z773 u80 80),(R Z4354 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u94 Z1643 94),(R (R Z6176 u16 16) u80 80),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2541,(R (R (R Z7303 u16 16) u52 52) u80 80),Z2541,Z2541⟩,(R Z3312 u120 120)⟩,⟨⟨Z1098,Z4516,Z1098,Z1098⟩,⟨(R u101 Z1896 101),Z6562,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),(R (R Z7474 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z4556,Z1148,Z1148⟩,⟨(R u101 Z1933 101),(R Z6904 u85 85),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2801 u120 120),Z7504,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3866,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u94 Z1350 94),Z4700,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2168,Z7025,Z2168,Z2168⟩,⟨(R u121 Z2976 121),(R Z7792 u52 52),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z605 68),Z4200,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u94 Z1538 94),(R Z5749 u120 120),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2376,Z7171,Z2376,Z2376⟩,Z3234⟩,⟨⟨Z930,Z4404,Z930,Z930⟩,⟨Z1765,(R (R Z6314 u16 16) u80 80),Z1765,Z1765⟩,⟨Z2586,(R (R (R Z7407 u16 16) u52 52) u80 80),Z2586,Z2586⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3708,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1193,Z4594,Z1193,Z1193⟩,⟨(R u37 Z1971 37),(R (R (R Z6933 u16 16) u80 80) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2853 u120 120),(R Z7589 u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z4064,(R (R u8 (R Z374 u4 4) 8) u16 16),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨(R u91 Z1384 91),Z5067,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2256 108),(R (R (R Z7069 u16 16) u80 80) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z670,Z4256,Z670,Z670⟩,⟨(R u27 Z1554 27),(R (R Z6042 u16 16) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2415,(R (R Z7200 u16 16) u80 80),Z2415,Z2415⟩,Z3267⟩,⟨⟨(R u91 Z980 91),Z4446,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1850,(R (R Z6344 u16 16) u80 80),Z1850,Z1850⟩,⟨Z2639,(R (R Z7426 u16 16) u80 80),Z2639,Z2639⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3757,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1212,(R Z4634 u120 120),Z1212,Z1212⟩,⟨(R u8 Z2029 8),(R Z6955 u52 52),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2881 u52 52),(R Z7656 u52 52),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z480,Z4114,Z480,Z480⟩,⟨(R u27 Z1401 27),(R Z5294 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2274 108),(R Z7095 u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z719 u80 80),Z4312,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1597 91),Z6090,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2467 108),Z7263,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3283⟩,⟨⟨Z1030,Z4486,Z1030,Z1030⟩,⟨(R u37 Z1876 37),(R Z6438 u85 85),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2694 u120 120),(R (R Z7455 u16 16) u80 80),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3521⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3823,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4668,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2117,Z6993,Z2117,Z2117⟩,⟨(R u121 Z2943 121),(R Z7744 u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4154,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1469 u30 30),(R Z5490 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u101 Z2322 101),(R Z7133 u52 52),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u94 Z3193 94)⟩,⟨⟨Z830,Z4360,Z830,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6202,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2562 u52 52),Z7319,(R Z2562 u52 52),(R Z2562 u52 52)⟩,(R Z3316 u120 120)⟩,⟨⟨Z1105,Z4524,Z1105,Z1105⟩,⟨(R u101 Z1901 101),Z6606,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,(R (R Z7478 u16 16) u80 80),Z2753,Z2753⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31319 ok31319)
