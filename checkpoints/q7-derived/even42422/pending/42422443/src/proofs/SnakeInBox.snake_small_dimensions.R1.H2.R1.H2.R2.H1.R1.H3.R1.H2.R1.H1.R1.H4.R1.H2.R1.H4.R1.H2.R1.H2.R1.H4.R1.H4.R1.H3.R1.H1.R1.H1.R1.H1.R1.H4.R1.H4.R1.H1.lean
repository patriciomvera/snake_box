import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s23965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864783491928686632) (lf 57349) (lf 57349)) (node (lf 1017911383462019235) (lf 9298239994716249522262) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197744817) (lf 140746079174668) (lf 141300197744817) (lf 141300197744817)) (lf 140753663541424)) (node (node (lf 122891) (lf 1008900884732313624) (lf 122891) (lf 122891)) (node (lf 10994520702000933650442) (lf 806234503185203220) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916693) (lf 10335109146) (lf 14295916693) (lf 14295916693)) (lf 14020102025499227619388)) (node (node (lf 2080579607) (lf 9150620974244193681436) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 135802974240838) (lf 1466531) (lf 1466531)) (node (lf 70925010214945) (lf 999907975236206634) (lf 70925010214945) (lf 70925010214945)) (lf 9482770506747171700928)) (node (node (lf 103364831715476) (lf 963865989312331822) (lf 103364831715476) (lf 103364831715476)) (node (lf 1126004373065261234) (lf 1044909887320621064) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 128108608659625) (lf 14898937936) (lf 128108608659625) (lf 128108608659625)) (lf 3309885))) (node (node (node (lf 1335431) (lf 783713206245113886) (lf 1335431) (lf 1335431)) (node (lf 125905424130181) (lf 806222407751811080) (lf 125905424130181) (lf 125905424130181)) (node (lf 581699) (lf 8560136005003482988558) (lf 581699) (lf 581699)) (lf 1859763)) (node (node (lf 86871083442310) (lf 9150548914451132366872) (lf 86871083442310) (lf 86871083442310)) (node (lf 61026049810447) (lf 12013748250) (lf 61026049810447) (lf 61026049810447)) (node (lf 794711) (lf 1153006175592775706) (lf 794711) (lf 794711)) (lf 141304358887647)) (node (node (lf 84626873552489231146975240) (lf 783720904437121064) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9002857885867424759972) (lf 2023504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13134604255219359170596) (lf 140746079174698) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3260685)) (node (node (lf 105014166282383) (lf 1080981569856733270) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187757) (lf 1153002877057400844) (lf 106115557187757) (lf 106115557187757)) (node (lf 7449960491) (lf 14899052638) (lf 7449960491) (lf 7449960491)) (lf 3293521))) (node (node (node (lf 1105927) (lf 864786795630952494) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 98415820259340) (lf 15503515811) (lf 15503515811)) (node (lf 5436399625) (lf 8781650056275731136526) (lf 5436399625) (lf 5436399625)) (lf 16980549813)) (node (node (lf 10403094675) (lf 8412471988117571960860) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 98417297195044) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900407449786155032) (lf 8560181050895361425440) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 70927023808625)) (node (node (lf 50029859676187) (lf 8264952085320225423400) (lf 50029859676187) (lf 50029859676187)) (node (lf 2023591) (lf 15973376110) (lf 2023591) (lf 2023591)) (node (lf 131407277777095) (lf 8781650074967428808752) (lf 131407277777095) (lf 131407277777095)) (lf 3490079)) (node (node (lf 53330676293661) (lf 8264979113515059462196) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298010295745849426076) (lf 7248101388) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 132507192058031) (lf 3260781))) (node (node (node (lf 22541666164743) (lf 1135039057157390448) (lf 22541666164743) (lf 22541666164743)) (node (lf 128104447402121) (lf 12013371404) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449747535) (lf 103364025614356) (lf 7449747535) (lf 7449747535)) (lf 141303956185273)) (node (node (lf 117108257235091) (lf 8264952078723155656732) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833321) (lf 130853897093162) (lf 132503030833321) (lf 132503030833321)) (node (lf 140202699579551) (lf 891802891542118436) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002361)) (node (node (lf 33537319477275) (lf 8265105207707556298792) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 738665111048454152) (lf 16711622837) (lf 16711622837)) (node (lf 7584161895) (lf 999907975236288582) (lf 7584161895) (lf 7584161895)) (lf 3211569)) (node (node (lf 106113677893777) (lf 9298185939426093072448) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325087) (lf 655372) (lf 12819325087) (lf 12819325087)) (lf 62129856716849) (lf 3187075)))) (node (node (node (node (lf 90119) (lf 756688309945958424) (lf 90119) (lf 90119)) (node (lf 10773348921001831055364) (lf 9298276029010826690656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115557105825) (lf 666610817424326670) (lf 106115557105825) (lf 106115557105825)) (lf 2056437)) (node (node (lf 147335430619140) (lf 8855220865286147522584) (lf 147335430619140) (lf 147335430619140)) (node (lf 103915728511141) (lf 12013699092) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376054855) (lf 7305757414586021543962) (lf 6376054855) (lf 6376054855)) (lf 1153060609606975676)) (node (node (lf 14429659287) (lf 9298275991627431346204) (lf 14429659287) (lf 14429659287)) (node (lf 33538661720085) (lf 16577511494) (lf 33538661720085) (lf 33538661720085)) (node (lf 140752589668512) (lf 122052099571754) (lf 140752589668512) (lf 140752589668512)) (lf 9482761497348356702400)) (node (node (lf 18144022421519) (lf 864793394579767354) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 127552476479496) (lf 35738222026805) (lf 35738222026805)) (node (lf 136905372803301) (lf 17180917840) (lf 136905372803301) (lf 136905372803301)) (lf 3440961))) (node (node (node (lf 872488965) (lf 783718703803252776) (lf 872488965) (lf 872488965)) (node (lf 8412490009117514285188) (lf 806234502379896840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1876101) (lf 8560181040999756775438) (lf 1876101) (lf 1876101)) (lf 8389599349)) (node (node (lf 88520417992841) (lf 9371954879332323426328) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015240155279) (lf 891811143248035872) (lf 105015240155279) (lf 105015240155279)) (node (lf 712729) (lf 140747824168986) (lf 712729) (lf 712729)) (lf 140204578824383)) (node (node (lf 88520954912905) (lf 954857690277511208) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123072213014) (lf 7248412723) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443580645) (lf 108863462883376) (lf 16443580645) (lf 16443580645)) (lf 3211535)) (node (node (lf 105014032031887) (lf 1117015864433901664) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399599773) (lf 1044919782924828684) (lf 103916399599773) (lf 103916399599773)) (node (lf 1639378441399517284) (lf 130857453863016) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3211615))) (node (node (node (lf 2617368583) (lf 1135002773273673774) (lf 2617368583) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 16576233484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 860241) (lf 7305604288900155785236) (lf 860241) (lf 860241)) (lf 991351)) (node (node (lf 7748434236364146507923) (lf 9297915703657241051164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369155863667154990) (lf 1112516662316040228) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1826911) (lf 87968178634784) (lf 1826911) (lf 1826911)) (lf 70927023743041)) (node (node (lf 85232590831888008332066826) (lf 7084387486198430908456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 1071984266676387944) (lf 4362543157) (lf 4362543157)) (node (lf 131407143526567) (lf 108864268189756) (lf 131407143526567) (lf 131407143526567)) (lf 3227941)) (node (node (lf 10625756967207516225564) (lf 9298239976024551850036) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592287) (lf 11811553292) (lf 4362592287) (lf 4362592287)) (lf 131957436235950) (lf 3211631))) (node (node (node (lf 84122371432583) (lf 7084252369413516525592) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168319113) (lf 806225706689396750) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302181903) (lf 9932767252) (lf 5302181903) (lf 5302181903)) (lf 1121531563521933496)) (node (node (lf 99516339658901) (lf 9297996768450533867548) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751733905) (lf 12013928496) (lf 106114751733905) (lf 106114751733905)) (node (lf 1144037465621446814) (lf 999889283538616356) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304358969569)) (node (node (lf 18143888187405) (lf 9371954888128416448552) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416524441) (lf 792708306576998408) (lf 12416524441) (lf 12416524441)) (node (lf 7047274537) (lf 1153030364848586822) (lf 7047274537) (lf 7047274537)) (lf 3506485)) (node (node (lf 123708011454617) (lf 9372026958916594040896) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 130849266335756) (lf 17114325151) (lf 17114325151)) (lf 70926084186193) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 94568470151196) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 9150621013826612281444) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695649) (lf 9529802766) (lf 141300197695649) (lf 141300197695649)) (lf 2056439)) (node (node (lf 9961448981879698046982) (lf 9298023787849274884120) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12617883812) (lf 1071955127537877012) (lf 12617883812) (lf 12617883812)) (node (lf 1108007568553951382) (lf 8191246166121964421146) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089087)) (node (node (lf 14429708439) (lf 864785697058848798) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337364) (lf 1112516664597741638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15504023779) (lf 14898937898) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 86441664369572614550765582) (lf 1080969475228827712) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570860085) (lf 891790796242665484) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117024664621465828) (lf 1153043558988234832) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490121))) (node (node (node (lf 2483134469) (lf 105564660170816) (lf 2483134469) (lf 2483134469)) (node (lf 3154452519) (lf 891811141637423112) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 1071934784022380558) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7852564533)) (node (node (lf 792721505079378056) (lf 9372026936926361485336) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 131404458745999) (lf 98417028988960) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510256153) (lf 87966299275296) (lf 6510256153) (lf 6510256153)) (lf 9445881521099733975230)) (node (node (lf 6789122479188201341064) (lf 1116987276863143976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515671) (lf 135805658841168) (lf 1515671) (lf 1515671)) (node (lf 1099005867797004452) (lf 1044931877553176624) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408153)) (node (node (lf 7010483411371519295630) (lf 1117024660526923888) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472877) (lf 1044923081459761164) (lf 139101174472877) (lf 139101174472877)) (node (lf 69826572574799) (lf 140753461313646) (lf 69826572574799) (lf 69826572574799)) (lf 3391845))) (node (node (node (lf 11208302727) (lf 1035945571703898198) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 108863664209932) (lf 57728185999397) (lf 57728185999397)) (node (lf 1477237857751449608) (lf 738671708118220820) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 2089207)) (node (node (lf 46732801187861) (lf 954857689472204828) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 103366105989162) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451359) (lf 130852622024736) (lf 69825364451359) (lf 69825364451359)) (lf 70926889590849)) (node (node (lf 837756402579759250) (lf 7896071247040891846696) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543145) (lf 74772159496200) (lf 4362543145) (lf 4362543145)) (node (lf 9076870068535266394278) (lf 999902477678149692) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424553)) (node (node (lf 88521357631633) (lf 9298167921729048674362) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523341883) (lf 1044938474622779404) (lf 8523341883) (lf 8523341883)) (lf 1974385) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 9297861658262689251352) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521225897) (lf 891811142040076302) (lf 128105521225897) (lf 128105521225897)) (node (lf 6510223439) (lf 9932996628) (lf 6510223439) (lf 6510223439)) (lf 8389615675)) (node (node (lf 117110136316053) (lf 9298023790048298139676) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827497287824) (lf 891816092325429308) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8657838175) (lf 11006738468) (lf 8657838175) (lf 8657838175)) (lf 141304224751857)) (node (node (lf 10478020867438799962132) (lf 8855473075661373751336) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1531963) (lf 891787498379329544) (lf 1531963) (lf 1531963)) (node (lf 7047258153) (lf 130855172161606) (lf 7047258153) (lf 7047258153)) (lf 3473719)) (node (node (lf 8265006124671624773776) (lf 8265105231896812109908) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221944865) (lf 884748) (lf 35738221944865) (lf 35738221944865)) (lf 62129454063665) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 1080949682140479516) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 9372063014101892137072) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602264933595545760) (lf 96766553096206) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2056419)) (node (node (lf 81605370723245044522893318) (lf 8855392002071987912728) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26941189349391) (lf 891811142845382682) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510272597) (lf 999883785980477466) (lf 6510272597) (lf 6510272597)) (lf 115457138711704186634616894)) (node (node (lf 18143619751945) (lf 1144008873956327454) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 1153030368271532102) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876069) (lf 17180917802) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 105014166282395) (lf 963886880033259604) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311901) (lf 1152999578522468364) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117024664621465768) (lf 130849266565200) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342667))) (node (node (node (lf 1122437) (lf 131952939237488) (lf 1122437) (lf 1122437)) (node (lf 11745435815) (lf 1112516660436992008) (lf 11745435815) (lf 11745435815)) (node (lf 15436669062) (lf 9530343438) (lf 15436669062) (lf 15436669062)) (lf 16712114389)) (node (node (lf 1204243) (lf 6641584557038233780252) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 806241101328810020) (lf 1450033) (lf 1450033)) (node (lf 991329) (lf 103364830920736) (lf 991329) (lf 991329)) (lf 70927023841401)) (node (node (lf 828750302635278472) (lf 7084333443002902364200) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564839) (lf 15570722920) (lf 1564839) (lf 1564839)) (node (lf 108203214782563847118798886) (lf 11812044848) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277083)) (node (node (lf 35736342749213) (lf 1144050656337707128) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084401006900703232156) (lf 108856349114380) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 110621361578709332567638062) (lf 1153052355081388140) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3309929))) (node (node (node (lf 13355835527) (lf 1080987065535823968) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 1466380) (lf 92919941079177) (lf 92919941079177)) (node (lf 876635) (lf 9932455956) (lf 876635) (lf 876635)) (lf 8658034793)) (node (node (lf 83418980840614172431630340) (lf 1135001674567352348) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751783057) (lf 1466410) (lf 106114751783057) (lf 106114751783057)) (node (lf 105785658228184424664121374) (lf 7305703376888051138596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926621089889)) (node (node (lf 102265185853586) (lf 9371810772940340330536) (lf 102265185853586) (lf 102265185853586)) (node (lf 8120639529) (lf 8781289765007005958152) (lf 8120639529) (lf 8120639529)) (node (lf 1908841) (lf 130854501072956) (lf 1908841) (lf 1908841)) (lf 3309867)) (node (node (lf 106113677910161) (lf 8855446067257749012544) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575599) (lf 1044943972181000204) (lf 12953575599) (lf 12953575599)) (lf 62129856946225) (lf 3408249))) (node (node (node (lf 756688309476966532) (lf 837764098891923480) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8560118009301034123428) (lf 12013649934) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14295916691) (lf 7305631313796454940698) (lf 14295916691) (lf 14295916691)) (lf 17114816699)) (node (node (lf 7822230218758660702340) (lf 9298167905236374257692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 483379) (lf 1071960077420576828) (lf 483379) (lf 483379)) (node (lf 70925010329633) (lf 1044931877552914474) (lf 70925010329633) (lf 70925010329633)) (lf 141303956250817)) (node (node (lf 103914654638229) (lf 9298275998224501112872) (lf 103914654638229) (lf 103914654638229)) (node (lf 105016045559963) (lf 8781541966586139164680) (lf 105016045559963) (lf 105016045559963)) (node (lf 8121032745) (lf 8781650087062056714310) (lf 8121032745) (lf 8121032745)) (lf 3440955)) (node (node (lf 6644080675) (lf 9150666041026793046100) (lf 6644080675) (lf 6644080675)) (node (lf 96718788228421268288241712) (lf 127550597431308) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 141303419363505) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 1116985074618007563) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 9150666047623862812768) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 1153052355081388044) (lf 141300197744801) (lf 141300197744801)) (lf 140753663492272)) (node (node (lf 221195) (lf 1080958478770372632) (lf 221195) (lf 221195)) (node (lf 10994736874783047434250) (lf 98416223141908) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443416725) (lf 84669643440154) (lf 16443416725) (lf 16443416725)) (lf 141304224768189)) (node (node (lf 10268893331) (lf 9150666010240467468316) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 13288128563) (lf 1466515) (lf 1466515)) (node (lf 141302345490593) (lf 1044943972181000234) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506747171569856)) (node (node (lf 1302559) (lf 837768498280611892) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 74774039101448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136905372803303) (lf 15570108496) (lf 136905372803303) (lf 136905372803303)) (lf 3350935))) (node (node (node (lf 1335443) (lf 963857191340261406) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 806225706286743560) (lf 99517413499013) (lf 99517413499013)) (node (lf 811075) (lf 891790796914212878) (lf 811075) (lf 811075)) (lf 1728691)) (node (node (lf 95667176464518) (lf 8855446045267516456984) (lf 95667176464518) (lf 95667176464518)) (node (lf 91277957943849737030778894) (lf 16577151002) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8120967255) (lf 127553684439066) (lf 8120967255) (lf 8120967255)) (lf 141304358887615)) (node (node (lf 88520954929301) (lf 810742502201393192) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857885867424759956) (lf 135804584968272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15638241507) (lf 1153052355081388074) (lf 15638241507) (lf 15638241507)) (lf 3293453)) (node (node (lf 122606352326799) (lf 1117010366875762774) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187741) (lf 891797393312530444) (lf 106115557187741) (lf 106115557187741)) (node (lf 13429788193594314408036) (lf 130856782774366) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342673))) (node (node (node (lf 1006706695) (lf 1008901983707070510) (lf 1006706695) (lf 1006706695)) (node (lf 11745419399) (lf 98417028366348) (lf 11745419399) (lf 11745419399)) (node (lf 860231) (lf 1044913186124136462) (lf 860231) (lf 860231)) (lf 16443547861)) (node (node (lf 14161191059) (lf 8486258964412544385052) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430824) (lf 135800692539428) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6376087579) (lf 891800694397911072) (lf 6376087579) (lf 6376087579)) (lf 70927023808609)) (node (node (lf 50031738724379) (lf 9150395800859894513704) (lf 50031738724379) (lf 50031738724379)) (node (lf 2023575) (lf 15972884590) (lf 2023575) (lf 2023575)) (node (lf 131407277777063) (lf 1044931877821808688) (lf 131407277777063) (lf 131407277777063)) (lf 3522847)) (node (node (lf 53330676293657) (lf 8265006135112823734324) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808193998979228) (lf 140746078633996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 140203907735727) (lf 3309933))) (node (node (node (lf 2751537159) (lf 1144046256412147824) (lf 2751537159) (lf 2751537159)) (node (lf 101716705222821) (lf 16576774156) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436465167) (lf 891794095449096212) (lf 5436465167) (lf 5436465167)) (lf 1153058410315284712)) (node (node (lf 117108525670547) (lf 9297969746852769595420) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 140749501890602) (lf 106114751766673) (lf 106114751766673)) (node (lf 139653010940118) (lf 108862657576996) (lf 139653010940118) (lf 139653010940118)) (lf 141304359002353)) (node (node (lf 15944730714125) (lf 9150548923247225389096) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526441) (lf 90169080578056) (lf 12953526441) (lf 12953526441)) (node (lf 62129454243881) (lf 1044943972181082182) (lf 62129454243881) (lf 62129454243881)) (lf 3309873)) (node (node (lf 123705863938193) (lf 9298194946625347829824) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325179) (lf 122052099571724) (lf 17114325179) (lf 17114325179)) (lf 70926084186217) (lf 3219847)))) (node (node (node (node (lf 155655) (lf 94568201715736) (lf 155655) (lf 155655)) (node (lf 10773348927598900822020) (lf 9372063005305799114848) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728433) (lf 84671925010446) (lf 141300197728433) (lf 141300197728433)) (lf 2007267)) (node (node (lf 147336437276682) (lf 8855247886883911794712) (lf 147336437276682) (lf 147336437276682)) (node (lf 103365905588388) (lf 1044933529773604884) (lf 103365905588388) (lf 103365905588388)) (node (lf 122609976631495) (lf 103364428267546) (lf 122609976631495) (lf 122609976631495)) (lf 140754468946108)) (node (node (lf 10671546515) (lf 9372062967922403770396) (lf 10671546515) (lf 10671546515)) (node (lf 64324987297813) (lf 999907980940656710) (lf 64324987297813) (lf 64324987297813)) (node (lf 17181712544) (lf 127550328799274) (lf 17181712544) (lf 17181712544)) (lf 3162371)) (node (node (lf 52229017165839) (lf 1135009372222488634) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026781) (lf 9127690248) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789388457) (lf 1044957166320730192) (lf 132506789388457) (lf 132506789388457)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 1080956279210246184) (lf 1409359877) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 98415417835528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15302557828) (lf 9530114062) (lf 15302557828) (lf 15302557828)) (lf 8121131061)) (node (node (lf 97316511015049) (lf 8855464059666025971736) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458762415) (lf 1112497970349654048) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885273) (lf 738678305187987488) (lf 8120885273) (lf 8120885273)) (lf 140203773386943)) (node (node (lf 101715631349909) (lf 963864889532268584) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515699) (lf 7986839632) (lf 1515699) (lf 1515699)) (node (lf 134705812644005) (lf 891809490490933296) (lf 134705812644005) (lf 134705812644005)) (lf 3293455)) (node (node (lf 122606218076303) (lf 1135030262943416416) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021037) (lf 891800691847462924) (lf 139100906021037) (lf 139100906021037)) (node (lf 1639378441600868452) (lf 140753058660456) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 1144009972528431150) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 98418102239244) (lf 1384489) (lf 1384489)) (node (lf 663561) (lf 84672327663636) (lf 663561) (lf 663561)) (lf 1040503)) (node (node (lf 1220629) (lf 810742501396086812) (lf 1220629) (lf 1220629)) (node (lf 1369155863667154984) (lf 98417297424420) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 69825498701911) (lf 122056528871456) (lf 69825498701911) (lf 69825498701911)) (lf 70927023611969)) (node (node (lf 85232590957989897477251082) (lf 9150422822457658785832) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 1112519965414375528) (lf 3825639465) (lf 3825639465)) (node (lf 127008828350631) (lf 8191246184813662093372) (lf 127008828350631) (lf 127008828350631)) (lf 3309861)) (node (node (lf 10625756967207516225560) (lf 9298276004821570879540) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523358271) (lf 1044931877552914444) (lf 8523358271) (lf 8523358271)) (lf 139654084812974) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 8264843990133075312664) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160357) (lf 806232303759261710) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449862223) (lf 1044916484390387732) (lf 7449862223) (lf 7449862223)) (lf 1153058410315186360)) (node (node (lf 117108525703317) (lf 8265006121918684200988) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030800529) (lf 16577331248) (lf 132503030800529) (lf 132503030800529)) (node (lf 139652943757470) (lf 1044925280483409956) (lf 139652943757470) (lf 139652943757470)) (lf 141304358969537)) (node (node (lf 33537319477269) (lf 8486529186987256873000) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622825) (lf 96766150443016) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642341) (lf 122059079008326) (lf 66528037642341) (lf 66528037642341)) (lf 3522869)) (node (node (lf 123708011454609) (lf 9298276011418640646208) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751483038) (lf 140746078945292) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 70926084186161) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 783712106733486108) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 9150666049822886068324) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197630113) (lf 1044913185855193102) (lf 141300197630113) (lf 141300197630113)) (lf 2023651)) (node (node (lf 9961593097067773902854) (lf 9371810764144247308312) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103365905588388) (lf 806234503587856410) (lf 103365905588388) (lf 103365905588388)) (node (lf 1108003719927611542) (lf 8560181047596826542106) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70927023726687)) (node (node (lf 14429642887) (lf 963864888861179934) (lf 14429642887) (lf 14429642887)) (node (lf 103916265447589) (lf 108863664521286) (lf 103916265447589) (lf 103916265447589)) (node (lf 15369789603) (lf 15570108458) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 86441664369572064459407374) (lf 1116998272247857216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570860061) (lf 78070694395916) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150666052579048063144) (lf 127550597431376) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162443))) (node (node (node (lf 2483200005) (lf 117659288076374) (lf 2483200005) (lf 2483200005)) (node (lf 6912548903) (lf 98415418146824) (lf 6912548903) (lf 6912548903)) (node (lf 127008023044231) (lf 1152999578523009038) (lf 127008023044231) (lf 127008023044231)) (lf 7852433461)) (node (node (lf 87970662170760) (lf 9372080980121890029592) (lf 87970662170760) (lf 87970662170760)) (node (lf 855780697969049742) (lf 1071955128343183392) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 991317) (lf 10737762336) (lf 991317) (lf 991317)) (lf 9445881518900173848766)) (node (node (lf 720660063086346376) (lf 1144008874627416104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564851) (lf 140746078945331) (lf 1564851) (lf 1564851)) (node (lf 1892455) (lf 96764271657008) (lf 1892455) (lf 1892455)) (lf 3490073)) (node (node (lf 8191210140627843072142) (lf 1135039059036438640) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103915996946589) (lf 90165322481676) (lf 103915996946589) (lf 103915996946589)) (node (lf 69826438291503) (lf 1044957166589247582) (lf 69826438291503) (lf 69826438291503)) (lf 3408231))) (node (node (node (lf 13355786375) (lf 1080981567977685078) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 135802974158860) (lf 57727112224777) (lf 57727112224777)) (node (lf 745551) (lf 90169885884436) (lf 745551) (lf 745551)) (lf 2023655)) (node (node (lf 83417800140907063963435012) (lf 1008900885000749084) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783081) (lf 108863664209962) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825364418591) (lf 140748226822176) (lf 69825364418591) (lf 69825364418591)) (lf 70926889525345)) (node (node (lf 86871888846994) (lf 8265006128515753967656) (lf 86871888846994) (lf 86871888846994)) (node (lf 4362543129) (lf 9126903816) (lf 4362543129) (lf 4362543129)) (node (lf 9076843046387410583718) (lf 122058407919676) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162411)) (node (node (lf 106113677910173) (lf 9298276008120105762874) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341871) (lf 108857020432396) (lf 8523341871) (lf 8523341871)) (lf 62129856946281) (lf 3359091))) (node (node (node (lf 6198790635083801870468) (lf 9371648634557661675544) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 1112497969141694478) (lf 128104984289417) (lf 128104984289417)) (node (lf 7584096337) (lf 130851816718356) (lf 7584096337) (lf 7584096337)) (lf 8523833403)) (node (node (lf 6641530511650192507012) (lf 8265105201110486532124) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827363070096) (lf 12617932860) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510338081) (lf 130852890460196) (lf 6510338081) (lf 6510338081)) (lf 141304224686305)) (node (node (lf 88521223397525) (lf 9150620980841263448104) (lf 88521223397525) (lf 88521223397525)) (node (lf 33539064422427) (lf 108860778528776) (lf 33539064422427) (lf 33539064422427)) (node (lf 8121098345) (lf 140750776959046) (lf 8121098345) (lf 8121098345)) (lf 3522871)) (node (node (lf 8265006124671490523280) (lf 9150548947436481200212) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 70922862567473) (lf 15972810764) (lf 70922862567473) (lf 70922862567473)) (lf 70926083956785) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 1116978479159509020) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 9372081028500401651824) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445602264933595480224) (lf 8560081961807954444302) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2056403)) (node (node (lf 87420906365063) (lf 9150539907251877609496) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026184060971) (lf 1112497969947000858) (lf 61026184060971) (lf 61026184060971)) (node (lf 712789) (lf 1044919782925271066) (lf 712789) (lf 712789)) (lf 115457101795695841518534718)) (node (node (lf 2214797333) (lf 9298023791147809767454) (lf 2214797333) (lf 2214797333)) (node (lf 103915996881045) (lf 655411) (lf 103915996881045) (lf 103915996881045)) (node (lf 59930430971941) (lf 1044957166320730154) (lf 59930430971941) (lf 59930430971941)) (lf 3178765)) (node (node (lf 122606352326811) (lf 1008922876307046484) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 891794094777597964) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117024664621449384) (lf 140746079174736) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 136350985748600) (lf 11074183301) (lf 11074183301)) (node (lf 11342766215) (lf 98415418376200) (lf 11342766215) (lf 11342766215)) (node (lf 126458200121478) (lf 130851414065166) (lf 126458200121478) (lf 126458200121478)) (lf 16712114357)) (node (node (lf 1812111379) (lf 6862945485923151052828) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 846775147242684452) (lf 35737416622121) (lf 35737416622121)) (node (lf 794649) (lf 891800692518862880) (lf 794649) (lf 794649)) (lf 70927023841393)) (node (node (lf 828750302635262088) (lf 9297942731852075089960) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564823) (lf 1466476) (lf 1564823) (lf 1564823)) (node (lf 108203214755541699262988326) (lf 130853695766576) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293467)) (node (node (lf 53328528793629) (lf 1144052855360962684) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 5369053196) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 110621361578709332299202606) (lf 3178861))) (node (node (node (lf 13355901063) (lf 1117015862554853472) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402149) (lf 2023436) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175328519692063621130) (lf 1044916484390076436) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 113643749955258445950943288)) (node (node (lf 83418980840616371656237060) (lf 1144008873822109724) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132504104607919) (lf 127555362160682) (lf 132504104607919) (lf 132504104607919)) (node (lf 105785658228184424395685918) (lf 792723699739787300) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926621089857)) (node (node (lf 1286173) (lf 7896161319033439420456) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 81372987424776) (lf 12953526453) (lf 12953526453)) (node (lf 7047274597) (lf 140750105870396) (lf 7047274597) (lf 7047274597)) (lf 3326251)) (node (node (lf 123705863954577) (lf 9150593972437638709312) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575583) (lf 108858899480588) (lf 12953575583) (lf 12953575583)) (lf 62129856913489) (lf 3424633))) (node (node (node (lf 756688309946753158) (lf 864785696656195608) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8560081976655523119240) (lf 1044933529370951694) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430134419) (lf 87971265249306) (lf 14430134419) (lf 14430134419)) (lf 139654890217658)) (node (node (lf 7822230220957683957892) (lf 9371954881531346681884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417811) (lf 108857020432435) (lf 417811) (lf 417811)) (node (lf 8657838161) (lf 12616957994) (lf 8657838161) (lf 8657838161)) (lf 141303956119745)) (node (node (lf 87971467575444) (lf 9372062974519473537064) (lf 87971467575444) (lf 87971467575444)) (node (lf 138001394393243) (lf 9445624753240890982408) (lf 138001394393243) (lf 138001394393243)) (node (lf 108807751488355205487820840) (lf 8781695123058330501190) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506491)) (node (node (lf 11208532131) (lf 8855446079352376918102) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241696) (lf 1071984262045827084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 141303419314353) (lf 139647641436227))))) (node (node (node (node (node (lf 286725) (lf 1116985074618228776) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 9298240000213807661152) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171361) (lf 81373390077966) (lf 106115557171361) (lf 106115557171361)) (lf 111830139851395718072385586)) (node (node (lf 352267) (lf 1116987275789402136) (lf 352267) (lf 352267)) (node (lf 10994736881380318601226) (lf 891811142442729492) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 134154714497172) (lf 792718202181648410) (lf 134154714497172) (lf 134154714497172)) (lf 141304224719037)) (node (node (lf 10671562903) (lf 9298239962830412316700) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 13289021510) (lf 1482805) (lf 1482805)) (node (lf 17181712606) (lf 1153030364848504874) (lf 17181712606) (lf 17181712606)) (lf 9482770506746634698944)) (node (node (lf 18144022454287) (lf 864790096044884020) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126004372998078618) (lf 1152996279988125704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 132506789404841) (lf 884816) (lf 132506789404841) (lf 132506789404841)) (lf 3375425))) (node (node (node (lf 89070240841860) (lf 1008893187614048286) (lf 89070240841860) (lf 89070240841860)) (node (lf 6641602578041397330052) (lf 806229004821676040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1876181) (lf 108861181181966) (lf 1876181) (lf 1876181)) (lf 9224480056518695862450)) (node (node (lf 95668115996815) (lf 9150593950447406153752) (lf 95668115996815) (lf 95668115996815)) (node (lf 97318524477583) (lf 806234503990509600) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510272537) (lf 10335649818) (lf 6510272537) (lf 6510272537)) (lf 141304358756543)) (node (node (lf 84122774184073) (lf 837764099965665320) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002839869819446395028) (lf 127555362160720) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 128108474425509) (lf 103365904662576) (lf 128108474425509) (lf 128108474425509)) (lf 3326221)) (node (node (lf 122608365609119) (lf 1144031964640034902) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665325) (lf 84667764260876) (lf 103916399665325) (lf 103916399665325)) (node (lf 1639371844329750628) (lf 140752387571806) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3227993))) (node (node (node (lf 4764803079) (lf 1080959577745129518) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 98417296834572) (lf 15503581351) (lf 15503581351)) (node (lf 581641) (lf 1071934784022609934) (lf 581641) (lf 581641)) (lf 16443547829)) (node (node (lf 10403111059) (lf 8855193845887406506012) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678120) (lf 12013830180) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6107586587) (lf 10738073632) (lf 6107586587) (lf 6107586587)) (lf 70927023808577)) (node (node (lf 50029859659795) (lf 9297969753449839362088) (lf 50029859659795) (lf 50029859659795)) (node (lf 9076653869361316282518) (lf 17181335680) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 128108608413863) (lf 8781695110963702595632) (lf 128108608413863) (lf 128108608413863)) (lf 3211553)) (node (node (lf 10625612834976808796184) (lf 9298167918430513791028) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592315) (lf 891809487940616204) (lf 4362592315) (lf 4362592315)) (lf 140203773452463) (lf 3342701))) (node (node (node (lf 2751668233) (lf 1144050654458658936) (lf 2751668233) (lf 2751668233)) (node (lf 97318121808009) (lf 130853897093132) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989319) (lf 108861583835156) (lf 6375989319) (lf 6375989319)) (lf 9445854497302812360888)) (node (node (lf 117110136283283) (lf 7084387479601361141788) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 891811144321777712) (lf 132504104607917) (lf 132504104607917)) (node (lf 123160269340830) (lf 8560181053094384680996) (lf 123160269340830) (lf 123160269340830)) (lf 141304359002337)) (node (node (lf 33537051025429) (lf 9150593959243499175976) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526425) (lf 74772159741960) (lf 12953526425) (lf 12953526425)) (node (lf 8121032807) (lf 108858899562566) (lf 8121032807) (lf 8121032807)) (lf 3391797)) (node (node (lf 106113677861009) (lf 9150666030031676768320) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819226783) (lf 127550328799244) (lf 12819226783) (lf 12819226783)) (lf 62129722695761) (lf 3375485)))) (node (node (node (node (lf 286727) (lf 1008889889079164952) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 9372081019704308629600) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197728417) (lf 87970459942926) (lf 141300197728417) (lf 141300197728417)) (lf 2007251)) (node (node (lf 1206980094170578948) (lf 8265006119719660945432) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11812577444) (lf 98416223682580) (lf 11812577444) (lf 11812577444)) (node (lf 122609976533143) (lf 891797393983979546) (lf 122609976533143) (lf 122609976533143)) (lf 139105000128700)) (node (node (lf 14429642899) (lf 9372080982320913285148) (lf 14429642899) (lf 14429642899)) (node (lf 93089501971846011145191444) (lf 1112511167039520838) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6913040483) (lf 7248412714) (lf 6913040483) (lf 6913040483)) (lf 3227907)) (node (node (lf 52228882915343) (lf 963875884916981824) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311931) (lf 130851011411976) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835899561) (lf 122053039210576) (lf 136904835899561) (lf 136904835899561)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 95669055520814) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 806241099449761800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1044913185855504398) (lf 1630279) (lf 1630279)) (lf 8389566565)) (node (node (lf 97317584773263) (lf 9150666008041444212760) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403519221903) (lf 98417028759584) (lf 131403519221903) (lf 131403519221903)) (node (lf 794709) (lf 90170691190816) (lf 794709) (lf 794709)) (lf 9445881521099734106334)) (node (node (lf 101715094446217) (lf 1026915284315570216) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564857) (lf 16576774224) (lf 1564857) (lf 1564857)) (node (lf 15638241445) (lf 11811815472) (lf 15638241445) (lf 15638241445)) (lf 3326223)) (node (node (lf 122606218043535) (lf 1144037462198173792) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021021) (lf 87966299193356) (lf 139100906021021) (lf 139100906021021)) (node (lf 1957999) (lf 15972810860) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 1080969473349779520) (lf 9597689991) (lf 9597689991)) (node (lf 26940786647049) (lf 135801497583628) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047094281) (lf 7305631310497920057364) (lf 7047094281) (lf 7047094281)) (lf 974951)) (node (node (lf 29139004497941) (lf 837764099160358940) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526761) (lf 1071955128611618852) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332690001951) (lf 127554087092256) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590897)) (node (node (lf 85232590957988797898440714) (lf 9297996775047603634216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 130853897093228) (lf 3825639449) (lf 3825639449)) (node (lf 131407143297191) (lf 891816087560699964) (lf 131407143297191) (lf 131407143297191)) (lf 3326245)) (node (node (lf 10625756967207516209176) (lf 8265006138411358617658) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341807) (lf 891816085010481164) (lf 4228341807) (lf 4228341807)) (lf 1144046262788341934) (lf 3309935))) (node (node (node (lf 92919001325703) (lf 8855139800492854706200) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447385737) (lf 806234502782550030) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989263) (lf 1071938082557263892) (lf 6375989263) (lf 6375989263)) (lf 2056315)) (node (node (lf 99516071190661) (lf 8855301932278463594524) (lf 99516071190661) (lf 99516071190661)) (node (lf 8855301943827497320616) (lf 1044933531652653104) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1843297) (lf 122056797306916) (lf 1843297) (lf 1843297)) (lf 141304358904033)) (node (node (lf 33537319477261) (lf 8855464068462118993960) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622809) (lf 846751502105542664) (lf 16711622809) (lf 16711622809)) (node (lf 7584161893) (lf 127556637229126) (lf 7584161893) (lf 7584161893)) (lf 3359031)) (node (node (lf 7084274890716363292816) (lf 9372062987713613070400) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1581121) (lf 14898937868) (lf 1581121) (lf 1581121)) (lf 62129722499121) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 864776900026302492) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 9150666050922397696102) (lf 125905692565667) (lf 125905692565667)) (node (lf 7121298999747529801888) (lf 78072573673486) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2023635)) (node (node (lf 9961593105863866925062) (lf 7896161310237346398232) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 98416625795098) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 891797395863027738) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 115457138711704186634747998)) (node (node (lf 7895918115861830975622) (lf 1008900885134966814) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 1071965574978715718) (lf 103916265447573) (lf 103916265447573)) (node (lf 15504007331) (lf 884778) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 88521357615255) (lf 1135012670757371968) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 9529573388) (lf 35738221977629) (lf 35738221977629)) (node (lf 1080992019110461608) (lf 1071984262045827152) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195211))) (node (node (node (lf 10000343173) (lf 123156846215264) (lf 10000343173) (lf 10000343173)) (node (lf 6912598055) (lf 12013600776) (lf 6912598055) (lf 6912598055)) (node (lf 15436792007) (lf 122055320911886) (lf 15436792007) (lf 15436792007)) (lf 16980582645)) (node (node (lf 96767761850510) (lf 774706007795548188) (lf 96767761850510) (lf 96767761850510)) (node (lf 1071961176731410598) (lf 1153019921635999776) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 696345) (lf 96767761055776) (lf 696345) (lf 696345)) (lf 9408965512754617893054)) (node (node (lf 828750302635278484) (lf 6641611585233067819048) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466535) (lf 140749501890640) (lf 1466535) (lf 1466535)) (node (lf 61029942616135) (lf 122057602613296) (lf 61029942616135) (lf 61029942616135)) (lf 3162395)) (node (node (lf 1318945) (lf 1144046258291196016) (lf 1318945) (lf 1318945)) (node (lf 139100905971885) (lf 90167201529868) (lf 139100905971885) (lf 139100905971885)) (node (lf 110621361578709332567834702) (lf 1071984262045859944) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3457383))) (node (node (node (lf 10134610055) (lf 1144031962760986710) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 12013142028) (lf 57727649128457) (lf 57727649128457)) (node (lf 876623) (lf 891794094777778196) (lf 876623) (lf 876623)) (lf 2023639)) (node (node (lf 83418980732527781374738436) (lf 1080958479038808092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524493969) (lf 135802974158890) (lf 97318524493969) (lf 97318524493969)) (node (lf 105785658228184424664186958) (lf 1044923081728786464) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889525313)) (node (node (lf 102265185861787) (lf 9150449844055423057960) (lf 102265185861787) (lf 102265185861787)) (node (lf 8120705081) (lf 1044909887320064008) (lf 8120705081) (lf 8120705081)) (node (lf 9076870068535266164902) (lf 127555966140476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195179)) (node (node (lf 88521357598865) (lf 8265105220901695832128) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341855) (lf 13288128524) (lf 8523341855) (lf 8523341855)) (lf 70926084202605) (lf 3252619))) (node (node (node (lf 684626317392527492) (lf 8855148807692109463576) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128105521160329) (lf 98415820800014) (lf 128105521160329) (lf 128105521160329)) (node (lf 1513271053890756686) (lf 140747421515796) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17114833147)) (node (node (lf 7822122132367603810436) (lf 8855446047466539712540) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 16577429564) (lf 1466419) (lf 1466419)) (node (lf 70925010329681) (lf 96762392346666) (lf 70925010329681) (lf 70925010329681)) (lf 141304224686273)) (node (node (lf 103914654638235) (lf 9150666016837537234984) (lf 103914654638235) (lf 103914654638235)) (node (lf 94905178124558541550665770) (lf 8191246156226359771144) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66528037642281) (lf 8560289158177139441734) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 1335331) (lf 8855446078252865290324) (lf 1335331) (lf 1335331)) (node (lf 70922862534705) (lf 17180917772) (lf 70922862534705) (lf 70922862534705)) (lf 141303419363561) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 1134992877669023772) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 9372081032898448162936) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933327044768) (lf 846754800640425998) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2056371)) (node (node (lf 96217938927759) (lf 8265105198911463276568) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060943) (lf 98416626106394) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120885333) (lf 84669643751450) (lf 8120885333) (lf 8120885333)) (lf 141304358985967)) (node (node (lf 1677893641) (lf 9150666011339979096094) (lf 1677893641) (lf 1677893641)) (node (lf 134702859460773) (lf 1466448) (lf 134702859460773) (lf 134702859460773)) (node (lf 64328745918501) (lf 1071984262045827114) (lf 64328745918501) (lf 64328745918501)) (lf 3195149)) (node (node (lf 88521357582479) (lf 1117009267364134996) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658900736126696767516) (lf 81369229328396) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7449976939) (lf 1153052355081388112) (lf 7449976939) (lf 7449976939)) (lf 3211601))) (node (node (node (lf 1220741) (lf 810743600102408238) (lf 1220741) (lf 1220741)) (node (lf 15503532199) (lf 1071955126732570632) (lf 15503532199) (lf 15503532199)) (node (lf 663623) (lf 140747018862606) (lf 663623) (lf 663623)) (lf 16980549861)) (node (node (lf 1812127763) (lf 7084306414808068325404) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688745) (lf 891811143516471332) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967193) (lf 108862389141536) (lf 8120967193) (lf 8120967193)) (lf 70927023841377)) (node (node (lf 1269787) (lf 6862999535715749363752) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 2023532) (lf 2023615) (lf 2023615)) (node (lf 131407277777123) (lf 140749300564016) (lf 131407277777123) (lf 131407277777123)) (lf 3490077)) (node (node (lf 35736342749209) (lf 8855446057362144362542) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 344076) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 110621361574202983892762670) (lf 3195245))) (node (node (node (lf 13356032135) (lf 1144037460319125600) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 127555362160652) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465223) (lf 1071938082556952596) (lf 5436465223) (lf 5436465223)) (lf 141303956283625)) (node (node (lf 86321931657363) (lf 6862999529118679597084) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849681) (lf 135805256138794) (lf 132503030849681) (lf 132503030849681)) (node (lf 140202833862871) (lf 96768029491236) (lf 140202833862871) (lf 140202833862871)) (lf 70926620958785)) (node (node (lf 18143888236565) (lf 8265096200508301541416) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 84671522357256) (lf 12416622761) (lf 12416622761)) (node (lf 57731273498665) (lf 8781695117560772362300) (lf 57731273498665) (lf 57731273498665)) (lf 3440943)) (node (node (lf 88521223381137) (lf 9298167925027583557696) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114341567) (lf 1071965570347876364) (lf 17114341567) (lf 17114341567)) (lf 70926084202577) (lf 3449251))) (node (node (node (lf 756688309946753156) (lf 954857689203769368) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8560118009301034123400) (lf 1071955127135223822) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117661972979858) (lf 90170288537626) (lf 117661972979858) (lf 117661972979858)) (lf 2072701)) (node (node (lf 7822230220957885309060) (lf 9150611967044938924060) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482931) (lf 108863664291910) (lf 1482931) (lf 1482931)) (node (lf 6510223393) (lf 108857020432426) (lf 6510223393) (lf 6510223393)) (lf 141303419248833)) (node (node (lf 103364831715482) (lf 9372080988917983051816) (lf 103364831715482) (lf 103364831715482)) (node (lf 138001528610971) (lf 9127460872) (lf 138001528610971) (lf 138001528610971)) (node (lf 132506789404901) (lf 1071965570348187718) (lf 132506789404901) (lf 132506789404901)) (lf 3522875)) (node (node (lf 15235063971) (lf 9150593984532266614870) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421857) (lf 1153049056546455564) (lf 106115691421857) (lf 106115691421857)) (lf 140753663541480) (lf 1008889885857701912))))) (node (node (node (node (node (lf 548869) (lf 702645114417414168) (lf 548869) (lf 548869)) (node (lf 10773132748219717271556) (lf 9372026976508780085344) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 141300197728441) (lf 8559955861018387841038) (lf 141300197728441) (lf 141300197728441)) (lf 2023669)) (node (node (lf 1206980094170578948) (lf 1135001674298916888) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 10994736881380117200906) (lf 98416223453204) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 96767358402586) (lf 1761367) (lf 1761367)) (lf 140754468946164)) (node (node (lf 10268893319) (lf 9372026939125384740892) (lf 10268893319) (lf 10268893319)) (node (lf 33538930286629) (lf 13288529990) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101313184) (lf 655402) (lf 15101313184) (lf 15101313184)) (lf 9482770504547611443392)) (node (node (lf 52229017165851) (lf 1135006073687605300) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548349) (lf 122054918258696) (lf 1548349) (lf 1548349)) (node (lf 136904835915945) (lf 15972810832) (lf 136904835915945) (lf 136904835915945)) (lf 3408193))) (node (node (node (lf 1089541) (lf 1144001176435408926) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 806232303356608520) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1745029) (lf 8191246159524894654478) (lf 1745029) (lf 1745029)) (lf 2007157)) (node (node (lf 95668115988614) (lf 9298167903037351002136) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221927) (lf 98417028448288) (lf 131403519221927) (lf 131403519221927)) (node (lf 991319) (lf 130852219371546) (lf 991319) (lf 991319)) (lf 140204578824415)) (node (node (lf 88520954929289) (lf 864785697729937448) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857884217955877012) (lf 135805256138832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15369789605) (lf 891809488611885104) (lf 15369789605) (lf 15369789605)) (lf 3162383)) (node (node (lf 87421577519247) (lf 1080987067414872160) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665309) (lf 10334978060) (lf 103916399665309) (lf 103916399665309)) (node (lf 1639378441600868458) (lf 15570141288) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3162463))) (node (node (node (lf 1543626759) (lf 1116988374764159022) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 12012830732) (lf 15503515783) (lf 15503515783)) (node (lf 7047012361) (lf 1152999578523238414) (lf 7047012361) (lf 7047012361)) (lf 16443416757)) (node (node (lf 14161240211) (lf 9150341751067296202780) (lf 14161240211) (lf 14161240211)) (node (lf 1369155862660497448) (lf 1044933530847346724) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 8255135771) (lf 1044923081460154400) (lf 8255135771) (lf 8255135771)) (lf 70927023743073)) (node (node (lf 85231410240267290920763402) (lf 9371756729744811786280) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 127555362193512) (lf 1515577) (lf 1515577)) (node (lf 131407143526599) (lf 1071953475720282160) (lf 131407143526599) (lf 131407143526599)) (lf 3277089)) (node (node (lf 10625756950164884652056) (lf 9150666023434607001652) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592303) (lf 96762392346636) (lf 4362592303) (lf 4362592303)) (lf 139654084813030) (lf 3162479))) (node (node (node (lf 9740061028098481635332) (lf 774704908015468568) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104984289445) (lf 140749501890572) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449731143) (lf 8560181044298291658772) (lf 7449731143) (lf 7449731143)) (lf 1153058410315284664)) (node (node (lf 86321931657349) (lf 8264979100320919928860) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030833297) (lf 98418102501424) (lf 132503030833297) (lf 132503030833297)) (node (lf 139653010940062) (lf 11006509092) (lf 139653010940062) (lf 139653010940062)) (lf 141304358969585)) (node (node (lf 33537051025421) (lf 9298167911833444024360) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711688377) (lf 9127149576) (lf 16711688377) (lf 16711688377)) (node (lf 66527500754985) (lf 1071965570347958342) (lf 66527500754985) (lf 66527500754985)) (lf 3424565)) (node (node (lf 123705863905425) (lf 9298239982621621616704) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325167) (lf 7248412684) (lf 17114325167) (lf 17114325167)) (lf 62129722695729) (lf 3391869)))) (node (node (node (node (lf 548871) (lf 1080947483117223960) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 8855473108646722584676) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197695665) (lf 90169483231246) (lf 141300197695665) (lf 141300197695665)) (lf 2007219)) (node (node (lf 1171471) (lf 8855301930079440338968) (lf 1171471) (lf 1171471)) (node (lf 12617908397) (lf 135799619026964) (lf 12617908397) (lf 12617908397)) (node (lf 1108007568553951430) (lf 108861986488346) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140754468896956)) (node (node (lf 10671546503) (lf 9297915704756752678942) (lf 10671546503) (lf 10671546503)) (node (lf 93091568025198314593337380) (lf 1044943977214443590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 106993846205060452603936802) (lf 130849266335786) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3293443)) (node (node (lf 86441664369572614550798350) (lf 1008911881190768704) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 33539064504349) (lf 8560289124092278980616) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803241) (lf 1071978764487606352) (lf 136905372803241) (lf 136905372803241)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 98967590404148) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855876) (lf 846775145363636232) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6912925767) (lf 78072573984782) (lf 6912925767) (lf 6912925767)) (lf 8389566517)) (node (node (lf 97317584773257) (lf 9298239960631389061144) (lf 97317584773257) (lf 97317584773257)) (node (lf 131403384938639) (lf 1044933530578911264) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967253) (lf 891800691847544864) (lf 8120967253) (lf 8120967253)) (lf 9445881521099734106302)) (node (node (lf 101715631349897) (lf 1080958479844114472) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515687) (lf 130853897093200) (lf 1515687) (lf 1515687)) (node (lf 16443547813) (lf 999895880608383024) (lf 16443547813) (lf 16443547813)) (lf 3227925)) (node (node (lf 122608365592719) (lf 1080990365949755494) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557073053) (lf 10737680396) (lf 106115557073053) (lf 106115557073053)) (node (lf 69826572574827) (lf 17180917868) (lf 69826572574827) (lf 69826572574827)) (lf 3342691))) (node (node (node (lf 10134560903) (lf 1008923973939626070) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128485) (lf 103366105989132) (lf 57727649128485) (lf 57727649128485)) (node (lf 860169) (lf 87970862596116) (lf 860169) (lf 860169)) (lf 2040055)) (node (node (lf 46732801155093) (lf 864785696924631068) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526737) (lf 98418102239274) (lf 97318524526737) (lf 97318524526737)) (node (lf 69825498701855) (lf 10738303008) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 85232590957989897410068490) (lf 9371783751342576058408) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639541) (lf 140749501890668) (lf 8120639541) (lf 8120639541)) (node (lf 9076870068535266394310) (lf 12617121852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375401)) (node (node (lf 88521357631641) (lf 9298023806540972556346) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341791) (lf 12616957964) (lf 4228341791) (lf 4228341791)) (lf 139654017630382) (lf 3342703))) (node (node (node (lf 92919001325701) (lf 9150287705672744402968) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716705222793) (lf 98415820488718) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731087) (lf 127553281785876) (lf 7449731087) (lf 7449731087)) (lf 8523849851)) (node (node (lf 117108257235077) (lf 9150449837458353291292) (lf 117108257235077) (lf 117108257235077)) (node (lf 8855234388183685070992) (lf 135801498075184) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510338129) (lf 127554355527716) (lf 6510338129) (lf 6510338129)) (lf 141304358904001)) (node (node (lf 33537050976269) (lf 9150611973642008690728) (lf 33537050976269) (lf 33537050976269)) (node (lf 9150449853405299277976) (lf 103363220307976) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8121032805) (lf 13288439878) (lf 8121032805) (lf 8121032805)) (lf 3424567)) (node (node (lf 8265006124671624773784) (lf 9372081002112122585152) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738356162593) (lf 15570108428) (lf 35738356162593) (lf 35738356162593)) (lf 70926084153393) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892088102420508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 9298276037806919712880) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595545776) (lf 7305703364793423233038) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2023603)) (node (node (lf 9961593105864873598986) (lf 8265096191712208519192) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 34637904994347) (lf 846775146571595802) (lf 34637904994347) (lf 34637904994347)) (node (lf 9076798001593970114710) (lf 10335420442) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457138711704186634747966)) (node (node (lf 1253401) (lf 1116987276192055326) (lf 1253401) (lf 1253401)) (node (lf 134702859493557) (lf 1112519963132674118) (lf 134702859493557) (lf 134702859493557)) (node (lf 126459139874978) (lf 15972810794) (lf 126459139874978) (lf 126459139874978)) (lf 3383707)) (node (node (lf 88521357615247) (lf 1144019870012129344) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311925) (lf 1044913185854963724) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117020816129425576) (lf 1153049056546455632) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260747))) (node (node (node (lf 11074084997) (lf 125355869470820) (lf 11074084997) (lf 11074084997)) (node (lf 11342766243) (lf 1044933528968298504) (lf 11342766243) (lf 11342766243)) (node (lf 14362927238) (lf 127552879132686) (lf 14362927238) (lf 14362927238)) (lf 16712114405)) (node (node (lf 96767761850504) (lf 774711505353768988) (lf 96767761850504) (lf 96767761850504)) (node (lf 8781505959783715618958) (lf 98417296883748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120868889) (lf 7305757417884556427296) (lf 8120868889) (lf 8120868889)) (lf 2105473)) (node (node (lf 828746454143238280) (lf 6862972514117985091624) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466519) (lf 140746079264848) (lf 1466519) (lf 1466519)) (node (lf 61029808136231) (lf 127555160834096) (lf 61029808136231) (lf 61029808136231)) (lf 3195163)) (node (node (lf 18144022470681) (lf 1135043457082949752) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905906333) (lf 1153011673150554124) (lf 139100905906333) (lf 139100905906333)) (node (lf 110620845065368920025317422) (lf 1153049056546488424) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539303))) (node (node (node (lf 11208351879) (lf 1035951069262037088) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 7986610188) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 647179) (lf 81369229508628) (lf 647179) (lf 647179)) (lf 2039929)) (node (node (lf 83418980840616371656237074) (lf 1116987276057837596) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 132503030849705) (lf 12013142058) (lf 132503030849705) (lf 132503030849705)) (node (lf 105784551419033653416149022) (lf 11006197796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889394241)) (node (node (lf 102265051635858) (lf 9298023796645367906344) (lf 102265051635858) (lf 102265051635858)) (node (lf 3825541145) (lf 78074452492296) (lf 3825541145) (lf 3825541145)) (node (lf 9076870067985174806694) (lf 12617351228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244331)) (node (node (lf 123705863954585) (lf 9150548936441364922432) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 999907975236206604) (lf 12953575611) (lf 12953575611)) (lf 62129856946257) (lf 3375481))) (node (node (node (lf 756683911430455428) (lf 774711505085333528) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6789194545579406164104) (lf 135799216144398) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14430150867) (lf 9445804903823055896596) (lf 14430150867) (lf 14430150867)) (lf 16980598971)) (node (node (lf 7822230220957885309074) (lf 9150593952646429409308) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 434227) (lf 1044938479656304700) (lf 434227) (lf 434227)) (node (lf 53332689952801) (lf 11811553322) (lf 53332689952801) (lf 53332689952801)) (lf 141303956250849)) (node (node (lf 103914386186389) (lf 9372026945722454507560) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 891787500258377736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584161833) (lf 999907976175927366) (lf 7584161833) (lf 7584161833)) (lf 3391803)) (node (node (lf 2885984291) (lf 9150593983432754987092) (lf 2885984291) (lf 2885984291)) (node (lf 70922862469153) (lf 1044957166320730124) (lf 70922862469153) (lf 70922862469153)) (lf 132507192074417) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 1144000076923781148) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 98415417589768) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602263833815416992) (lf 103363622961166) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1859795)) (node (node (lf 783713206245908614) (lf 8855401009271242670104) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 25841409253391) (lf 10335182874) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167513) (lf 1071941381092147226) (lf 5839167513) (lf 5839167513)) (lf 141304358985951)) (node (node (lf 2214797321) (lf 9298239963929923944478) (lf 2214797321) (lf 2214797321)) (node (lf 6936804533563976614036) (lf 974928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 107598678076773038304280612) (lf 1153049056546455594) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244301)) (node (node (lf 122606352326807) (lf 1008923975818674262) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658900736126696718364) (lf 9932275724) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7315742763) (lf 127558247841886) (lf 7315742763) (lf 7315742763)) (lf 3244369))) (node (node (node (lf 1351813) (lf 837765197866680366) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 1153019920025387016) (lf 11745419427) (lf 11745419427)) (node (lf 7047094343) (lf 8560289127390813863950) (lf 7047094343) (lf 7047094343)) (lf 16980549845)) (node (node (lf 10134659219) (lf 8264898035527627112476) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 1112497970618089508) (lf 62126769446959) (lf 62126769446959)) (node (lf 991257) (lf 8191246169420499304480) (lf 991257) (lf 991257)) (lf 70927023841345)) (node (node (lf 32437673631771) (lf 7084360464600666636328) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 15972810803) (lf 1368215) (lf 1368215)) (node (lf 128108608643271) (lf 8560289146082511536176) (lf 128108608643271) (lf 128108608643271)) (lf 3440927)) (node (node (lf 53330676293663) (lf 9150666020136072118318) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401632412) (lf 127550328487948) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 140203907735783) (lf 3244397))) (node (node (node (lf 1122313) (lf 1117024658647875696) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 135805256138764) (lf 128104984289447) (lf 128104984289447)) (node (lf 6376005711) (lf 96766955749396) (lf 6376005711) (lf 6376005711)) (lf 136905641238713)) (node (node (lf 99516071190675) (lf 7084360458003596869660) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390276241) (lf 12013371434) (lf 97318390276241) (lf 97318390276241)) (node (lf 123710025162911) (lf 103365099356196) (lf 123710025162911) (lf 123710025162911)) (lf 70926084087873)) (node (node (lf 18143888236557) (lf 9150539916047970631720) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 87970057289736) (lf 12416622745) (lf 12416622745)) (node (lf 66528037642343) (lf 13288210502) (lf 66528037642343) (lf 66528037642343)) (lf 3178801)) (node (node (lf 123705863938201) (lf 9371954901322555981888) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 1153030364848504844) (lf 12819325103) (lf 12819325103)) (lf 70926084202545) (lf 3506553))) (node (node (node (lf 106507) (lf 963864888458526744) (lf 106507) (lf 106507)) (node (lf 8560118009301034107016) (lf 1153019920428040206) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1744981) (lf 84667764391962) (lf 1744981) (lf 1744981)) (lf 70926889492541)) (node (node (lf 1237015) (lf 8855473069064303984668) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 108859637760070) (lf 1532083) (lf 1532083)) (node (lf 8657838113) (lf 13288128554) (lf 8657838113) (lf 8657838113)) (lf 9482770506747171700960)) (node (node (lf 103364630364308) (lf 810743601981456430) (lf 103364630364308) (lf 103364630364308)) (node (lf 855787295844221082) (lf 999873890375827464) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904835916005) (lf 1153030364848816198) (lf 136904835916005) (lf 136904835916005)) (lf 3277117)) (node (node (lf 15235080355) (lf 9150666042126304673878) (lf 15235080355) (lf 15235080355)) (node (lf 106115691323553) (lf 130849266565132) (lf 106115691323553) (lf 106115691323553)) (lf 132507124957360) (lf 864783491727163403))))))
set_option maxRecDepth 524288 in
private def p23965 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2de45eb4e479af2359c2358d609af3118422f8d7896f30fc404587230e3a1eac3f187630e8a0b2414a8b79014d390e2e1828f13212dde5bb8d5e9aef1aac2734d4d8d42172a6a5c677070132de1b2841499230d8c20b4c8988ae114c7234bcd89e60722392c7830e492dde5bb846318492de60c18b7896f7115c7524b7796ee060c22f845708a62dec0d181971a963a8c6488d7717ad2dee5bb818308be11545bd8d4b1a9a32dc0d585a719122f3422b845302be390a5bdcb7b08be35aa740c5f50d3a172a6bfc11f03891d1e3e5874696f72ddc0d58b7b1afd32563b082c88ea71d4c3f0875e96f70fc45bb818316f605b40b08ba296f7115c22a8b7b17463a0464a4b7b88ae115474985a717b6022c5bd871c9d27115c22987bb1c861f8439a814b06e62ee26bfcb770306115c2298ea11d262eac6bbc1671c85330e1b98cfe97bb00640108cc296f71f8c3a28b7989fa07225bbc463184a35242308ea708be2ddc7548bdd16ea2de45bd8bdf8a063a325eec45f17be2f746bb8eab17ad2f7e7538bde97bb2ddc2818bdc9afb19542494bdd88c23a345ee4bdf9afe3aac5ef4bdd9afa3aac5ee4b77857232f41f88b770fc61d8416482951d5f0294756c0a7009a02da5bbc4550f7a169c5bb4ea788c6309422a8d6f0b4e1ef43f1876108963a9c5b98ea9809a02a40504ea79d52013475380a69d5700a474e4ea9857202dc0528ea7852a0b241f983f7196d330e1cf8305051e08925bbcbdb08ae1c745bb808b009a05b405080a919853a960b6808a9d4711542d38d769d4311542d38cc296ef1c743de84550b4e2ddc5ed8e9f8052022274ec4551d093a6e32a865109d53a6632a865109c53a5e19a86210aa13a5613480788cbf197c3124e93834606ac63c4e9182be021c05d8e408e731f2c39c4e8f8bf2172a746c6a109cd3a2e01c80789d131a0c34286249d0f093c6ff4e438f761f0c3f087ab0e6a1c8c7214e859cfa0222741c51908fe10aa740c5a71b9a022a201c40308220d1273fc3030602009273ecdcd0b4d39ee27e8cca9cf304bc03a4e77805209546fe4e75822e070c03c824b059539ce38485c30e0539c63d5876289e313c473884ef1b4939c66c484f189e213ec6c04e6f9b9210e2736c275025a01e2043c07f005e05a40434e6b80ee01d41b481349cd306740d083449ccf00bc0468dcd0b4939963d587c29cc700fc2154e6186d204e272fc10d0921389632883e31c491ac632886b09cbb03040124e5b82f2121272cc4810c49395e0fb8dca8f331e6422d4e558e4a1e0c3d146678c9e199a38cc7d50e3119ae327866a9c5f0d8c03c47ef9c5e1fba729c7e30f79389e71383109ca3151c21c4e4f87ba1bbc20e437785f20dda0d8c331065a06c23f8c7f10fdd3936327836b0cc9392e261818d0291392619d841c9c8f02ec0a44e4589ba10da721c08700060522720c1491ba21c6a71fc47709251d9e3ee8766819f033c18847758fe21dd271ec3e5056538ee11e85529c731f4c1884e378c9e16343324e358be617ac2ef8d989c670f6c20e476b87ce172238ac7150ed50c4617b83109c63194433a86ac9c5f1fc43eb4e2d85fe19e41c24e2b8f121f6e3ee87da864f0bf419347d38eca1f623e8c1c70e3a1f8c3a247b58fa21ed238bc64f0c760d8433246058e2e1f4c30247318eca1cc2714c5110aa5389e3c387658fd21d92712c6790d611db638b876d06511d463ee87509c4718741a24c4f8a860d12399c15f189d1c4e38987329c430bfc32886790c490c8617e8320864b0bf41924e1f863608aa1bac2f906e938762cf85a69c3719d43574e1986d23862257c885095e21f270cc109026d385e0fd82488d1f06640ca815705fe0e043088344863f0bf418f468b8d1e18243454e15917a24fc1c789489c270d541a7893e9c23195408484770921383e3278637112d383631e868d1c171864298437f85fe0dfa703c64f1c0d382631f868c92bb193c4ae441f8ca6090428a85508277182430d8484826704ec19881328837107c196841a9c0f0dac31c86689c0b277c50386db1415380e4f28a170d7e28624b2c0c102a51ee6207840106891c4638887b892c70ce420b496186ce19aa3aec75d0fba1dba44dc64f06d619aa2aac109027109fe11e855484f709ec197827e912f0dac3344499912e226c45084991149257e1b6866a92bb0db4334495b92b6258c4b2849912bd256e4ad8961093a25724adc4a3095e256a44bc895113a127444b4895894612bc44a4e018c6e198a6ffc0311bfb02246fdc2c71bf31c743f187609bef0284051807700ea04441f283691b910a0e04282829beb1f843a947598e221d626f9c12901e51d2e3d5874a8eab1f8c3aa4df1853a02526e7cdcf0ea9372e0188dcb011301fc0444def8b420a6c1414095810202526f6c27300ed37ae03b80751bd30da413c4de786ca10723c7c7e10f1d37962ec85a49bc7167c2d24de184ca01da6efc0211bbb150421c4ddb8ea61f8438d4dd9809602526ebc26d00ed375638d87278fc21c9a6e9c127068937463f087349b9f1f8c3944dcd8f861eac3914dcb84121d2638f80e78faa1d2206ec0dd01ce00926e4c653047a0d126e3c3ad0301088610882210049371602984389b8708f42a84dc1821212426dfc27104be0d121fcc34907120fe26dec50d0a7136ee106821b0049) (q (ReplayFast.packedGroup 6 0x1494723c53d0a2d390e05682ad0149390602180949c7701640534e378112000404a4df78b3e37be14c82849b7b139c6bcc67907c62de26a5c29d1bb11ebe0c687af0016024a65cc59d053a16e2594c28f1021225602c8ddc8fd3097413783448fcf016405047e380861c6c39380948fc3025400682828fbb01346fb44578c22115a3eac0831d211f1e03f8e668f6300bc65c47af8106392a399c1630e651eb625e8894850302141404287810a0a1a3d5c64d1b7914ee326853a8a73193429c4285810a0a1232dc0851bdd1926324865a8d33192c34c469b8c961a6a34bc64b0d2d10c62108430829f020c0a741478106051a0a6c0830299052e041814a8293020c0a440978102025a186c2f706190c3e17b830e81230204048409981020262049c08101250fe61e283f8811701fc045408d80fe02323c6c2ff1a951e0e594845d1af11df63c6877c8e871e343a1470f8fba1c3a3adc7830eb51d363c1874c8e5b1e0c39647718fc61dc23c8c7ad0f211cf63d6873c8f4f1fa43f347a58fd21ec23bbc7e90eed1e063d587808e1b1f5438647978faa1e923b7c7e10edd1c2e3f0870a8f2b1f843e347938fc21e9a287c7af0a1d116e3cb845a8ee31e5422d476f8f26116a194c77106511c3e3b78328802f1c3c00b470d8e1a005a385c70b002d376623480811bb138a63298e3a9c3711ec72f4e138ca2386a707c36b1c6d38063298e2886b30d64709495f8c9e257a6e1c64f1c0125863278960912f193c44b427f8ca609fa356c6510d590e1617f83848d6b194435a46af8ca21aba334c64f0cd1199632786648cc7193c33146b38ca21aca064c30301910c8e17e83228aa7194c2a945578ca6155a2a7c6530a9d37063298dc28aa3194c2a84201860208026cec6551b81123e32a848e892f195424b44918caa124224ac6550929363e30b8e969aa316347074cb980fe058c05d8e41011932760298c99806e378260ec65910bd2f76094803500e90ffe05681290e8a09bc12e8e6907fe07b25bdc2a506891f363d587cc8a47148c294862496eb01fc2cf8e6696db1a4c2dc43ff9cd202b41ff82d3068a015404f407d809e01f259bc3ff05560bc203ec051068901ee03d801900f909ae01a8e6c845f09ac1a24227845e00741134b3380ae0abc0514b2b834e0d12594ce4708ca119c6c74af584ea0d123b9c3290f1a1dca579c8d903c2265252bc50b09cd1cde3f187368f8706ac3e149b3979e244665c815f19151c763f1871c8f972bcc57a83448f87054c3e0c01f01411ef6044877f9bf20b2a3b1cdf905911d76345828f136504e61b28cbf02711d16026803500e51cd635182b10b950e0e17f83e107051a5634a816d02c22e9a34acbaf02ce31ea22bc6190aa6173a1cec2ff0705064e1f882c8817b2dd40c980bd08ba11a460e84651aa2068c754869483272dd4234845d032630aa1c0c3f30739064e05e8b7508ca11740c981830346065c64c8be302ce115c229808b0e361f8439a814b06e634220c9cb7508ba064c5f0815b02ce05bc1c04193817a3aa45ba845d16fa2dd422e84651b022dd422e8d8516ea02f40c9845d0e8a0ae422a875d08ba19fc5e68d888ebb3aac2d387bd0f821f8c3e587610efe0b241658295049609340538bdd1765064e05e8ea916ea11745be8b7508ba11946c08b75017a1d1422e83f307da064c3ae8bcd1b351d7605e8b7508ba3aac5e68bea832719f422e8d890a061a840c987048e8b119c22e8d868d2b11145b640bd96ea117405e8d4e892714b41154381992e25946344357888a2df2151c0210451064e2fa84471b0502f65ba846508ba36045ba846908ba30ac5ba845d08d233141f8846705720a8c5ba845d08d2331423380bd030606ac58f8b1b17c20d5c64b40bd96ea11742338469198a361c3a283f108ca0ae475782b1051e02f40c9841b0d16265433f8d8883271adc3508193119e1bf446a419382fa060409e80c11d3613ac0ac82ff0702186c336849301fe0cc420a8911132e0f54325869503261fdc3a0c7ad0e8102f622e8467198a361c74680bc8e8b05b45f042a396522cac5f38b7b0e461eac3b182c9052a3abc0c181ab06ae327205ec3f108ce11a422e84550e8a060c0d5875d0cfe169c3dd87bd0f821f0c3f087e30f961eac39a87610efe1c8c5bd82cb0592295c5d281610462119c234845708a60e741cf82f906960f340a48373017a0a8a3aecbeb166e2ccc1ab8ca08e8b0fc415c846708ba115475784e7052a1d1433f85a70f7a1f8c64a47458836390c6ce435782c20fc422b845316f61c8c38d871d0f561f843f187630e6a1d1416482cb0292052c0e28231079a02f41b9835705470ca43ae82a29c7f04147354d7f83562592661c7bd0fc61e725bacb751a9132fe19d84148e5f1f543974b7985fe0e025bbc6551c7d2dd65bb8d5f08c6118422f8b75184a35c45bc8d731ad62f360d18bde96f319fc6b74b7597aa0ae422b845308c632f41f8816d16f61c8c38d87ab0fc21d8c39a82c9052a30945ba8eaf030606ac6478cc302952dd6231845f197e309c5eb83f116f605b4391871d0f561f8c3b1874505920a545bc80a3014a01340c18d7f16e92de622f8cbf17ae05b415c80b5016e013422b8b7917a632ec6b0808b07e21c8c38e87ab0fc61d8c3a282c9052a029c0c18bcc96f3013422b845f197e) (ReplayFast.packedGroup 6 0xfdc7ee4fe9807238fa7f3c11109213f960fb8f489fc718fc2424f0b83461f9a02dc05b1e15324603883690261239e0d5815885d30ba464847af82ce1eba470c8e711d60e244704fe18046007407c4fdf935212dc4cd4fdd89fe07327edc059086d3f6600c876c9faf13f40e34fd5804608aa7e9c76d00e53f4631f8686931710e46be40ef81de0384012447388e620d2466c8cd1316232c1c488ce931723341c5838f1309262617e898b1fa2261c1c988ca9307124421d48cd919a260c1ca89889fa3262c1c8838f11b1262e17f82fd1316260c1cd88cc9f9f3f3c4ca89870712262a7e7cfcf13120e444c24fcf871a0e5c4c14103820e040c0124fcd88c602527e5c24f12d91ebe6e8872708da1eba7c4c10d00491ce639c87210119128e41a8833094620ea048c043012122963378f890d0222863d387f2913b22947e5889d097222827e5c4bf097627f2452c4a1094e12a44524fc988c6025a3a8c62b0ea123fe38a87ec8acf159c47f4fc78eea1f924b9c5610ae615dc4b94fc58886112457e4fc38ca619442e34fc182ce022a7dfc05b08711eb601d80f2894b110c224844f16e1126624c87ad1f7e129424f89f69f7f27cc25889fc8f5b12dc3d684ab13e13d5e01d80f701ea0bf47ab496f9f7e3f042bb856d12dd3f067df89750ae2284a7dfc5730af215bc4b64fbd80fa01e27ddc59d08c21dba7dcc5ed08e93b360218ecd0e353ede2d28fb58a3210aa747c6a11d1d3ece3f0808a89b7060c24384da9f6317642d34faf80a610da7d6c3e505693eae0af808a9f3b1c743938f9d0119043e087810500e93ea603a8077047237a239dc73b0eb20a1273ece7d01193e9e0cd84e49f4b33943eec0390fb93e8e72a84749f4304b418a80f29dcb02bc7724f9f8e461cac0448f9d8002024a7cdc59f050d3e662e082450aa13e5e2c68278847f009473f823f06890f4e1e986969f2b0064010822c9f270ac40d080a49f230a6c1424f8f80a63772703cd511c0e10aa44bc7070e0a18d444b4f6b8062146c7b546e58cea1b943434f8d8ce60dda7c5c05901453e2633786969f0f0f2c1fd4f858c12183426e849106761ac27c1c3c907f53e0633a86b09eff00c40444f7d8a36372a12bc2570fd53d1e2e482951bb139662418e588ee31d5438e859f011200147a3815682871d5438e807f0b3e1dc40458089028600141434f7b82e6066c4b24edd80fe07dc76e4f79834602827bbc11d01a90bce20982f28f471cb43d14f75830a024a7b9c5e51ee3167c28d85a51ede1d363a687c49edf07dc1044f6d80523dae2d28dcd0111390e0d18e429ed3068c2734f67805e02227b2c2c7012e3d8e393875e9d2b04b474a4f6185321c9c6fa8df11ebf00347a44f5d8a8a0d127adc01f00f13d6613482591b763d5e05f83449e470a547914f5596f63d4e0d680a09ea308fc1004f4f8b3e1dba7a6c04b08d2024a7a5c29d012d3d262cf82829e8f0dc414347dd80a610e43ee84369be311bc6f84751869e192212bc75104ad3d1605d8f209e87213c21788569e8311dc2424f3f8d4213aa71fce3f00e93cf60608f3b804a3ce6120851504013cd602680ab16f61fa479a4f37868a3cd609687449bcb16746f24f3380ee069c0d487e895eb098457a4f318c7a14c25bdc0a116f6028a797c35f06453cb605383e90b9d3cae15782b106893ca60538f27835a06bc1a24b7b87ca2dea6f0c037009a02ac6f04f2588f635f2791c183014d3c860c384c302913c7e2d082829e3b015402b8344965706a45954f1b82b2060c76f80928edb0084115474f8eda1d3c12b4f198b9615f42e74f178b3e0a1c6ed808a9e2b13ac2728f138d42142a788cdcf012d3c3e01b807500f2099405a4f0d824a0d12785c05d06893c1e2368f069913061464480929e1302ec06a4f078316024a782c04b08d206140af8dd58126375404640178eb2005a23ec63b08f93c0e1b182789e0311b40c680969dff0304079820f00490e0e33b83829dfb068c7544efb81522ccc7348ea89df30d741904ef78a6a26ba77ac2950a661722758c5a103ee3ac23ccc7250f313bce2b788c68f531dc43d44eed88da3bb223ec3610ccd030e061847c81fb008c11440f781fa006c07b4ef1832e029a28fc7b30f4a147a75cc1971d713bbe1ef878c9ddb06340494eeb8e361c9c76a4ee99baa3762767c0391d9d3b9e054804d039e06840ce8ee58fd201ca3f0c7230e361d6439387e09dc7003404a4ee19ba601ea76fc7290e3a022a76ec70b1db71c6c04646b58e121c1c33a86b49db3028c0e880a69daf14442a84ed585323762720ce410f6b115414143298f6a0ca2769c0a100aa0d12768c47709213af62378ebc88b71ce422d4dd3825e374a767c05300e9042e085810f00493b3639380929d9719f42d440998132373c1414ec983ee0a0a763c54108693b1602980249d87384421b4ec185063afe3ad87989d7b010c6f8452583fa149275dcddd003210aa75cc17312c93ade0578273025201ea75ac657022e1302759c0af04e60bc2758c2a10505399e0268e669d570a540534ea783f60092752c4130bf20bc2751c5270a5e18922bfc6370afe14442984ea18d421c1274bc1270fd13a4e3f4807a9d2300e4746c05300ed39b6014808c9ccf02a45ee4e5f855a028a725c5410b911ec626187b08247048c09583448a4b))) (q (ReplayFast.packedGroup 6 0x7f4012510398ae3f946284f2182be3c82880c31306dd43d623090f48e6b1cd41a250ff871a0b2287ec5850bfd375e01b8dd69f5b016421c8f8b048a3eb232fc46b213d14ae312852b0cbd43ee1b98f90a1f30dc433e83bca1ef068c05350f58b3a16da879c47701e943c618c80f6a1df35f427544e98caa19442744ee195ea3b827a7c0851e9d197e1a2822f0cbe164a84bc037025e425a876c3d9082d43ae1ec82b4a1d311dc6ce80f2a177046c85d50e787ba1aca2aace1b01f603d41af8554a1cb07f428b50d3849608aa3d4c59d0b4d19ee74086248a731a9c33d451f8a1a147c29c408381061ea285cc12d21a51ea626187a92171438e1d9822aa1c31eec0028df51e91437e0628024a1bb0bf4180822a863f08641ae83b3063d436e01a8125017e03d283ec5f320f9436613482590689055e0bb8156a1af122485c50d5820a0d12869c3190f59434609280bf0229433e18d8ffaa19b17842f88db49ebb09ac7ae8438a1973a9c864c3df056942d62d090b4a18f06bc1588e3a8f8306ac3e08158a18b0a540fa8f48a187386c01250c1856242fe0d780a6845f096c11750bd818a056285dc16b0399385e2a18e16a173061c26184d688b7020c261845b1e8942de06081770f59427e041909e9f5b1f9c7d68f8aa16b0a6c2db4fed9fda1dca3cac7950ebd42ce0b681c8a163013401b8e7e8e671ccc858816918f542c63998c4a81fb006c07e422d85fa0c04116426384c60c64113501f809a407a857c1811da605f27a9c0551ea542b66738d871e3e341a855c6510caa068c2754b7b815a01643f3819d16f535fe329865500b210ea6a9c19702a924460ad816d02d224446a98d7f18c1068605682a90342027a854c46108be368a3a2c1290e89429e85180ab1f160aa415287e7009a00d484287451cfe04b479a908b214b194c21d50a381563e2c15487e71cbe0134139826f087210dc6c781111b913c7e0fb8f1ea143117c84fc4c30edd0bae1138f9505d60b5c051508f84c6423a7aac04d01563d5284ec30305fe055a6d2c4f70a02369284dc0a1034e2dea84cc1ab01420b3c053509784d201ca84ac0c102ee00ec18d80fa8ee713dc3b950939f460232848c1a30149423e18982269da703040ac4e699cd23b4a846c0590871422e32a8111068942263dc82eca10f1e543cd4b6d88d62db2842c1250e89420e0828134a08f0c6c113501f8156028a749c0af1d251c5635e87149dbb00c476e4c8982ba322277fc03b1dfd38de2318e369e230a847884cb98bb232e23e9c34f0fa53e86281901e8a1f00d47d044238846143a7fdc0351ff540fe1a79046a0630f2c81f455d87a240c229dc55d0a753e361e88f8ca103066c5ef507f82122dda70dc6551c35383e31b8e0e863b189418e822ca0fb0fdc164507b8bb216da83cd005004941de136807aa0eb060c0ac506f807641ba839c03501822f740948173015e01e4079835d1dfe09e23b5c76b0b8d411601b9044a0e314442c08dc0a0df0c6c75381230f590bee2968e6281b30bec17b84bb095a0362836c031209b1d64826506b8bce169274bc17506f206640a84e939d2601d474b80769d2701440278dd31d2541a60cd817502a5419e14e8dfea0cb0db43335063815601346f6c0391bd9418627e9008a0bf042421b505d89fa11d27afc79b0e4e1e743aa82991ebe3fe206fc0df0049416e0218f068c0b18143f286809e8b05747a24f0982ba3c22016c02d04a63dca82cc0ad1e15415e3aa8f488f6b0a643da8ff8a0ab11dc2474e5f809a02ac72f505387563bba3e9d0470fa61d42828c0c102a13a9e02e8ea6a09f19c434049b382c62fc234ac69513653cbe32380f11e5d40b61e8902ca09b1c8c044504b9bb63d22188c62f062141262c7889aa08f18ac187504584ca08a2821c6350cc541063388376a07f1afc34cc66f0d3140f61de903b87be0e1281cc3df0b9540de09d8fd09dcb067c0d28ee49d9b118c7668e6c8e2b19bc38a87ed0d0140d66fa8dd1050a0a0422c8011029940ce34087a70fb13c462378f111d6116e623785b88e931d2410550318ce61a6210fc35d0c8a087c192502d8ce6133c34c50298c7640b20a4d0290291012602380490e1d390638d87270e461d64720502f86c20c8a816c3610cd140ae1b0863b064140a62298092a04f0f9403a8077021e38fc0968239068937e61648df9011940961658df90115408e31c895ca043091415b501f8d4a0694273501d92be226c03d501b86d20d1280cc4ef08e9405e1638351059140560fb865aa02701640124f639ec60b1a808c299058d403e1f683ba9f2316847c8500d867e09da805c35f063d402608d81c69d2b00dc74a5007840200923adc5a103ee16dc3ad82828b7701643d085bb0f9a11642da45b98b7202520c4c0470312024a151c019054516e639587cd0b714016010841f0871400e2db875b8eb61f3a2a7c5110a9d400614e8dfb9bf6022a0cac0c5032a054a7ffc1771afd3ff60bc840d07853fee05f812501f13fe614c80948b771e843cd87cd0f26136426a8183090e029c21d82950a6616ea7fbc0a703b6028a3b9c45f08e90f3e01c842a85f30be41e787728a7708cc286853a9feb0ec43454e5180b239427f9c4610bae11d27f8c7f50d313fbe114822703fa0c743124fed998616922d1c67d0b453fae09a8e8a9fbb) (q (ReplayFast.packedGroup 6 0x546bf804d1bda027c77e825d054a112458842a5815600546bf804d1bda027c77e843d04bb194c32a8b01164e14d4591409f815601346f680151afe0a9404f8a53087e297a04fc2a5015601346f680151afe097455f8b11155600c42ed83ff161a453c80f8a9b013e2b521ffc0310ee61e74166c71d0111097615280ab009a37b400a82cd054a10fc01880ab009a37b400a901f15ba0a5412e42cd887e2b22152c0151afe2c04055804d1bda00542218b26813f0a540af8dda802b013404182a5013e005472f80ab0fba01346f684491af50a9604f80150156397c3ee8d6684df409c050409f802a10f4055804d1bda397c2218d94802b013400a8083807239fa00ac01504de020c15290a7009a02ac04f8ded1aea11246b0409f802a09bc04190a7009a02ac04f8ded08b62f6204fc01504de020c853804d0156027c6f68467059a112466042cd815601346f690a7059a112464942cd89ee0ffc01882cc88cf00541378083214e357a1ffc4c3030e057c03f846b0e720234009871b0e3a1e4c850879d09b216bc3b9426f854a00d4853804d015606843a283ff0fd209bc77391168107005415280ab009a37b40418467087e020c00a82a51b01119e21e8d8a854b02ac7a98f55065a3cd2041c09f088602ac0268ded0f7e1324055804d1bda00548538e5f010613dc01a807700ea141c13f91791e85020e23384211a16326c2d084f30105027e00a80ab009a0a9404f80351e650a9601a804d01560a941548f3722da1fa229ac5350912214200ac04d002a068401c8e92973700cc7b947bf887a331a22dc4490fba2f4a16bc44317c90b362248fa481cf140423a4015802a418c073844901561f7421e8bd881cf005407380ab0fba418c224843d19c9039e00a80ab20c6013416680e701561f7414a844918ce31e466042cd887a005600a80ab20c62f943ee844317a50056831801519d602ac3ee844319c1039e7f4809e802b005407382cd007201340558e3e859b02ac3ee82cd088632ea166c295006202ac3ee844318c645ac67e425d8b42413476440e7a0c6364a00ac0ab0fba418c026801519de11245d98cab18a233840178169011a1c8c3e685d30b3a119c29a85b7052a028a00ac59d20c601340558e5f200609bc12e90a304fe3d5462685d30a3600542d287bb0f8a37446fa872501ce027c59582cd087e2e8c5eb8b9b1e8a2eaa166c031011a10fc62440e7852a0b3416b8ec91dee2ee4657808718a90056626851b0ba6397c80190a304de3d543c1825d0496167402680ab1962027c5958015174a2eb45ce8bd308b62f8a00ac0310b4a1eec3df80e71ede082400a8c7e99630a546584c4da006313402680ab0146175c05582cd05ae20e2626d063200609bc7aa90a304ba167402680ab17ca358c6358d8b0062108488a8c9b1656027c14a8c4ca00700e402680ab00ed32c628d85d30b3a32c45dd8bd31e3e119c29a9002996300c42d287bb0f8a37d439291031d9202340b48cb0989b2f940188c4c82d700cc0b5830901a527ee24489faa2f3042424a505d8e3a1e7482e517789fa3fca8bac3090415116e210845a8e9305bc18487490119330e6619122a2e70aa411f4a8d951e2a341a24e3f9c7e027a524ca49148e0d128a8c03722a13bde2ed8ef6a10b184c10040838912020a645c16319151a3e3478c709307188c6c7898298c331840b38c4a9e6f421479b517182be325a8b7c15902a605d45bc516d824a01d263ccd0318f2021a8b5c1691bb7023463ccddb1e3d31366c98c6b198e33ac6858169011a376c7f2447388e620e2624cc4d02d2057c6244c4d98f2058c6264e238c22388a8b4c39711b1459e7d18088a2cb2d7c0af8b5c903f206440a86c9103d458e0a3814b0022116414351619aae05b4667515f874605628aec33f065e04d2121c23f04860d12030c20700160184069468f82de355a229c68f02a505362298455029a0044143515b82f210240f94a7394e229cc3124c4188c231028acc15f1949455e060817301e545562fd8d88a29b0a9c8a6496582ee25928a9c6530c9e16628a8c2fd060208928a7c1ab01414536155834496df05b45b74c7f9a1e167463f514b8cc23c9a70bc0571c2d452620582ec85df0bbc759514786aa19228a2c167192d450e33e83ba8f5319fc3d4508f8512423a8a0c5411d8e3efc2e3876b0922186c358513f852a1f8289ec7251d3d44ee0578c98a273186c3434a39947228dc1a2513780b6123421d513591da1b4448151338ca21732898c315068931d60b78c74a25f17542ce912aa25b3dec64b512b8cfe05bc73e47a98baa1ea2177c2ef08120a42823c289208d44a632786510e0d449e33e911f8d221c1288ec5fb0a82447c7df911d1b7d44962ce85d70b4d448e2ce85d70b49446e38385990d22446a890c2a10fc31f84044511f8bf6447a771c0890e461c6c3ac87271dc63d223c6c78d1af21c1288fc5411bba16647df805d0cc20d1488ec2ab0d46173288dc5330b794466325864d0b6942de18d90b6a1e743cc2485117a1a20c86247860d08ee436c7fd8179064144560b1865f1db5435e27990d6a227057c0e35111809a02a46eb510f86e640d284bc04d0152425c77d510d852a3f9263fcd090cbe31fa885c3b103dd442664b87b11b01427e232909ea20f1c8c3e690b48e73057c39c8f20a20b) (ReplayFast.packedGroup 6 0x1e6a436ca5910da057c0458a2308c6061438d8727144a024a511c86d030a29640af871b08c61c9c04980410e421d1c766830106060094830803d144521b621e886c9527118c17f8303213a056c78d486d952621b45498a59213a056c51a82ff060641d47664a9394b22acc38d8a93213a056c0454a939efe2a4c4478289152e2b260b6808a95671c9c23182ff06062894049818315662afe02980829567056454c4aab806645d2552ca2b089a2b6a54dc43d14a1294e2258a20944b010404148e5889229ea439c7a914d614d4521887311ca112455748e5807209cc2498aa51efe1c8c3ac8a2511ca2aca512cf8f087a2aa2249c30105fa124a472ceb1154d223e13291508f5314d43d4801510e7112c51347a98a6a005418083030f520164012803d007e112c50f8a23145205a404387230e4213f408d87590e8e071c0c18e3b052a0ab45158f1f14791ea622587a890db112c51247fd889628c23dfc03d00491ea600a878d887a28c23b7c44b143d1a962258a348bab0c041818ec48ba7013404143f986920e2471383f88b7b23c41c888e48a6b14d42aac44b145914d60418053087a2b9222dc62f209d004e02c8fdb0872386c2a29006801f1364009800f002a112c5b942eb82be323a16ecf7f02af3734891400f802600540ab82dd001e21ca16ec15700260b7422591770f3a1c7401e80590b5a005480280250182459404542d580b23f6c80290c282af004c16e801502ae0aa62258b5282af005422591770f3a1c743df400f8896004a004c009001e3eea009c4d91abe116c0098be081fb03041bd815680270b7400985db0052016401e8e7f1afe16747ed8439091a151407e9171011a1c8c73285bd05d6142c26f84dd0bf61ee471d82d505520d14330859b0a6a1c02175c02901fa45c404687210e8e1c7c3cb87231cca016421c853f0a8a3f6c245848d090e00f473f859d05d615542fd857d0ba610ac23f8d891cfa047c26086d1039915568b88d7f0aaa174c42c8029011a1c843a3811f038e269c0c182cf1c75174e27f8d8885d716746a787a922aa0baa2dec02901fa45c404687231cca016421c85451fb6123401e8e7f1afe16742e885d50b7a142c26f84dd0f7238ec16a82a9068a19842cd87010a323b2a2dec5d1005203f48b8808d0e46399402c84390a7e15147ed848b091a00f473f8d7f05d636242aac40b1d121a92175cd8900b210e42a28fdb091a39fc6bf87b90d4a19f42d485190856382434f8a5309cd03f602c84390a7e15147ed848d007a39fc6bf80c10356426401282d5040214b407e401385ba00a401e859d0a0e16f42aa876f22e2004c04685d31ed61c8c732878d0b7a1ff4673859d05120c6c17585190b491ff66738289134d1e360be88f5102e0b9c469476f80b216b406090788aab0b7401485bd0a0e00f402c8fdb0872386c2a2853f004a1dbc8b8878d0aa91dbe02c803d004a10e429f85450f1a353c0b6808d00b210e42a2853f007a00943c68d4f0b5a1c8c73287a922aa1dbc6c4478d84c608022aac507007a00540be8555102e234c24082cf0ff91dbe02c803d004a10e429f85451fb639fc6bf8a9b06620cec088909b1c760b6410082630f1a0562009c07f1936362c0af84c30e7211ac04680130f311a9638487050cc21a941a242dd8ede0b7400a886d16a521ce2248b5490db00548bb879d0e3a021c5ad485188922fba3fecfe71c751dbe22582dd802a2df416e85db889e360a2dec4f31b010b7600a8b7d05ba31a22d8c4851cc50b765f082dd09b2357a16ec0870e421d1c0b48119002a01642de846b026616c42ed81c703061f9c05382dd059e220a2edc1691b0213fc00a8133023236242fd886d030205ec20581ab111e06fc43a45b1802a04640b480870e421d1c2de813308d6016421c853f0a8a3f6c6bf85d10baa16c42ed81cd038e0fb40c187e7014e0b5415482cf0ffa12342458851163a2aac26e88808bb700540998059087215147ed8d7f02d204646c0848d0bb61f9c05382a9059e362458e84b9068a198444245db89c206ac0bd88728b7b016421c85450a663f6c6bf80870e421d1c38f872f0e461f340b481190b3a00542de85b50b6e0a5471d81830222071c0e286cb02661dbc8aa85da8edf04643b745bd80b210e429f85450a663f6c6bf8169010e1c7c39787210e8e1c8c3e681190b3a00542e885d502661dbc246848b0bb607340e383ed03061f9c05382d5052a0aa416785bd0d22214458e8aab868a19842cd870106de14b42948e89064d214628588808bb700ac08c84ed095a2c746c480d50bb61ee40d58851014e0b54330829522351dbe3b78d808ffb141c440476f80b210e429980870e421d1c38d87230f9a05a403f859d0a0e13cc0e387fd03061dbc05384d1052a16f254dc0591afe1ee442886610d6a1c1c15483e91c75297e102912294a7452c383485196560d1415480a68f7f0224045803116de2d8c131c2670a5a411a07ec03b04c608a415180fd03f645cc79445db8176325a2d7c1ab014d168e0d584e48a6b14642d142d5814e0b5405044d9888a10f422d446786e2056222dc01516f9108e28085dd08e90ffe0d58152854b06ac76941f983f2108a12ec40b05e102ae433900b119500566f08014813f00147a44015802a027c72f8b311afe2c5c055804d1bda10fc5a5409f8156)))) (q (q (ReplayFast.packedGroup 6 0x26b2489c9a51226132c48c49a5899a133c4d24ae3960a380c57189e88f473c1c3d187729b9b01647c590f7016d365601c8d7b80a601e2675c24d04aa33ba582c69116092b7e3628ade88b70e4422d4ce584b6385a660c421213d32ee2f690cc96f735fc5bd4cb988de32e2249c03f092522861e888a08fbb174c3ee4cb1809e43423a2c0a90e8927e608889f8995f04347924aad804e2ab2655c17920dd324e02d8e6e98ff021476045bb88d616ea63cd0dd1fdd319e3af82c6989b00e4296826d0856089c7978e8a9893065c05687e697b302bc6f64bab8bc240025d1c51b106d2dbe5998f931cd12d8e2eb90f496ab014c7ae4b4f8b3a11ac83d47b5800200143da4b4d809a3bec0548e789697014c136852d1d162d1e76183ce907f20fc8464b458c3e14c2598c76b05652c8e2ce8fb0962f187c3058484962711bc7a549fd9f7e3b424fcc4df1da1226644c84bf13f107b6094817903d927ce871822880430084256849b096627f24f8c5c307ce1aba010c9f1094212e44f9401d8042007403b49f79dd23dfa4f8c9f1094e27da588cae31c062c365718b0c960b2c447018ae316092c4636086c90d7627aa586c6d514392b8e36d86c515c52c1636086b913cd2b8e3688a1a95bf1ae436189dc95bb0cdc311849085a70b4c1b190ec95ab3d8c04a4acb89e64022563c1690fa2021a55ac5cf0b921a843014ab385323b8a558d0af02a92abe029843920e201da554ce71059102968a781ab0f82015c86480a4954f06ac2734a958a063a82549c5e108c211d2546c04d014d29fe12085150aa529ae0c28f4c94cf00d4749432186421252530c6391e81293e5278a6113b61b245054a618d8e1b7c4f64a4f8db61b6436089de820f041408380a09487415c3944a3b81460f940504a27999a2fbc0b48c6e8edb00dc3b68078914319cc1ba484b88f6043406448498c72199a423c449108e210440948479082009c0578c9d108b3f14421c43d161d050670e8e7d0f7600146fa8f9a800f118c0a187290b3e01fc044808b000a00040038093027e050475f8f9a908300fc133849282871c740448007028520fe29990b4907b001432d4829806a37ca180c30105fa00ec115482186020c0c8094813866a0ccc1958337089628e2404cac716923ac456d47f5811e0a645428f8f15a51c5621f8a50837f0bfc18181be8df73d9c0458a8102b637ca376c44b145107060e08a1e8d2f2acc518844d161d185e576844d1459018600680608a6b0bfc1818197037f05d40a8409b889a2972013c33506660cac19b8535057206fc0138ab10ba602dc51d809b1cfe00fc01e8acb04ee2a34098824d0232202204dc027037e174c51d8059088a2c4a013c1bf0ba614d415c80b7013617b40df83b100b23e2c21c8e7f052a14cc01380890e4639c43e682c721ea185c2e08839007e0a3230bc03f10d90ec65828441146907062208a50813714d415c81bf03823abc04d8f8b014629440268441143d026e05b809b01050706530833306560cdc19a8a490b3e14d42f682b914860bfc17e8295038229141468ec91bea1eec3af8e1d03260b2433e900f149d07060df83330656185c19b8303216200fc50f823f0882016452841bf8a6a0cd4199832b066e06fc0e08a41053229220e0c69707620704374c43d14e10706224844b03811a5e29a8a85037d0ec629a81bf05322b7c2f68463154e417429a81bf05322a9c0448fab00022a4c54a41c194f63e3c51041bf8a6a0ae405a82fd066a0ccc159883d105a0a3c1468387040606fc2e885f30bda17842f88ab1169e2d345a387d3108e13f442186fb0dd221042e682c10b0e20a20dfc535057202d419a8333056620b41468203051e0e1c17e883d108a1a5c37686b7037e210c37b884708921f4a0dfc7f5070e14d415c80b5105a0bfc41f82fd107a0cac27b81bf10820ec472788491096116c450855c837f1fd43af87270ec21c740e081bf01163f2452046ed8d2e1fd43b0871d0a6a0ae419a8333056602d4195841d10821c5437647f58ebe1c9c3b0871d148638dc53547158a6a0fdc0e0808b14cd1a5e29a82b9016a0cd419982b3108a0b24163824b0d2e1bb438a907d16891c5629a82b90c0602d419a8333056620b4146830105fa290c5588a6b154e2ad42cf84630dba1f8442380270b1208aa376c5350e2a0fdc5588a6b0dda2a9a38ac535169e29fc57186ed88c63d7c23a46978a6a0ae405a833506660acc17e883d105a0a3c1c3828d0406211480b82c90e2a16b417f883f078a0b1c35b85f5155e0954410881310861bb437b86f31096211c424866f0d2e40fc3b387f49043289c21f80370baa2aa2409c6b70b5a14d415c80b505fe20fc16483c5070e20b417e883d06660cdc0e08821102606cc1db86a11092212c31788a4955f14d45578b4714ba29ec56d859f08c61f847af8005000211d40df80988e2b17fc30085590d6e1f4c42386f10dce1bdc424884b108618bc38a830e950b2b545424821859206fc4104ad585360a74537406f80de01b40124ab3887e2a5e19a833306560cdc58784410ba628e2542ca7d05322b82539c3951279294e6e78fe4944b1104542487395a610fc56d486d947a093456647a9957a10fc5634017802e3e6a29ac5350f5221cc43686210c46183c30e8a25157e10f45394a2590da294a511c79d1f3a) (q (ReplayFast.packedGroup 6 0xdd47e3868086ab009c0da86b7005a0bfc17e83ed0c2e24f41e28355128a0ef43388af90e2a0dd43bb87f30f0e0fec1ac89430dce1bdc4a3894109de40c238ac33506660bf414d82b512690d561e286b70de61b8c3788941128e250c1aa83fb0f0a15763f884ef0ab9185e1f68559004e06d459d86b70ba20d2430b83c507f61e243c287db0eea1fc43a887150cfa1b8c37885a7100620144bd87bb1f1a42842ae4715866a0ccc195833705fe0bf438a47a78c5e0c3c101828a8c2f0fb42ac8027036a0cd4199832b066e0bfc17e86170e2b0ef43e5461786921adc37186f1129e252c49b8f8687170bfc17e8617071629ca30bc2ff05fa22e41c488ba8aab1d443ec87a708b50e3e37c86f112ad074e1c386b706660cac17f82fd0dde1bd437e841512fa25344a2897912ce0e3c3a888c90fae074c3f8902d121d10fe17f82fd071a0e5c49e43b1805a1802172c5d314e900b61d8802d05ca239453a42e587620b942aa861705321ed421f8afd1daa1ca438e87551676027e04f8088887f0b942e883b1087e155430b87150f6b0a6459d84630b3e2acc002800105061ea66e78fcc8e2b2c9414c8e87158200dc2ea461795ae0ec42248ada8aab2954226c44914b910fe1d8871516760b9401683b10ba210fc59288c51cee28ca21fc3b1005a0b9421f8a3714f600a4231888e887f17441d8802d05ca0cac19a82b904fa113451085550f690b961d882e5087e185c573443f85ca0ec42e885f9087e1c5652a809b8136287a21fcb3b087e211c38a859f15491c5640986fb889a3dac514443f964a2b5c59a8a330b3e00a474f8f6b0e2a3a12172c3b1087e1bec55f82e48df71bec52a42e596760ec4172859f10e62b5a172c3b10656183c2fc8665167617443d48b251ed60b9456047a9908e1ea47b58b38887f2b9c5768abf087e2b92447cab315b51ed65158de30f761f143938df50e4a1a5e3da80888aab146419a833306560cdc51c851b0f7a28a2016c5d30aaa2cec1d8888f0d2e28b45768acf12e600b4410803f15711a5e01383b1055a02b47c586969397113421f8a30911f155459d83b10ba228cc5928a5515ae2b9c014859f0bf202247b58e85166a1c563918ac10cfe399401f8d4f0b4a0a2428c822c8aab0ec42e88b3b0ba6188430787150aaa14c401f8821111e28c421f8a32911f111c2268afc8aab1c541958335057209f42aa87bd807e43722aac32b066a0ae413e8555051a24b428d8ac1089a28a238ac32b066a0ae413e82ff05fa28dc52e8b2515b600a42cf8e850cfa11045878821007e00f42aa828d19de2a2c3de892306120fb41dd8af685cb2cd459d861d0c1e0bfc17e888f05120b943448d4f0cfe19644e589d3071227aa37dc03914ba175438a455599d60cd4199832b066e28e41278a28876317dc37d8b3b07622c743b7855514262844014844114e2118c5598ad294232884518804b1421288e2498a6c94273774020844b14232884515846305323fe45598729000a415a1d8c89507622bf44d9c445146525ce572844114591bee37d826d0925231653a829915ad1fd623187e08df73e3c59d85f50bee174401c86fb15ce2bf45608ad70ba6209453a46fb918a2cec37d804d1cfd1bee37d87230e3a1d643ce86e908c611d43fa88c789f634f23fac43d157a2b4c3fa8fe4918b2cec19a833306560cdc5258a51149229142e98a41104b0a645298ed48df7009c17e83031efe1bea2bcca5515fa2b044fb8a748aef014403b45738ae6231c2bb89028ae715e42b988c48acf209447b856711e9209641289090da6240a412c6d9104925c61ec82d908390bae65e82eb17a91cce1ee86b08dd70f74375841c82bb1ccc5d38b9f02ba2eba486c5eb0bd234b2480c615090923f637e860291f3456466748c398e226cc65248c18d9e1af44dc4855830a288a41bc6711be6413a413c6cf0d7a242a2b0ca130ac1208e41185711de5208e47e85791181134e41d856f106d133e3f7855c899b13bc73d44cb89a6133441384cb1045133626684cf10a92176361890c909f23dc47c86b911f5209636789048acf1b342b3416582ca20946458c60904b05945e7457588de167489044d390ba213c26988248acf242436c88f88ac728444b985650af225c22afc5630ace230c2af88c48acf15d42b34563918e240c2b18900942715942bc88c2942325cc50a856912e915864638569120103a6074818082cb15845cf8165174d15860b78c608ab7156c2b08a0f0ae628422b0c5650ac2284a2adc55b0ada15bc50a496b8bae36a21ebc5710ab625c211dc5770ada15844b540ed87ae2de206fc0ed01bd08de11d82369cdf0da4648807120190f4e33987750fe2228414d83d29cd30dac7cb4e5f9d9e01dc1b4905f0269393e2318f5f1f7138fe0268b3300ea01dc51d8107203508de11b802482af055c0454e0b8c12382a71cc513040127164e2838913b90bc644b82f08867386c0128433022612523a6cf6f0e9a378a6deced312ca36f2715c19f034a4362713c5cb0b8e09142a94e17832e3aa2661ccc31fe5380e0c58aca930f0ac4053498581de01e21cac395132a0e6c4c2439587320e544c34df39f8e0dda6f0c2fd06ba0d126edc6c91419245e48b89b909a6268a4d2c62b1c721d4249bce2b0ea124661e383c5126d245626484f09227244c4cf891509a6) (ReplayFast.packedGroup 6 0x239a162c6a516390ade0f089e683a7060c3d8409b94aa10f45288abf0edd00ce5828b1113dd00b659d80330136005458e83010ffa00cc15b85fb0c1e187401683870d12074c04d82c505fe0bf47c582db05a23f3a016c301163a009c172803303a6026c15b82c50bf600b455e8abb1f16102416882f4805b0c040e98b1d08c200cc04d82c50ba200b45788f8b211a0a5456885330eb500b6180803303a6026c15b82c5163a118401383330c3a00b42fd86af0b3a102429a82f505a23e2c8488ad31632294454c8b0b010a1a4c2618f7f0ff61e62180c43d16390bd630e860f05fe0bf434383ba85cb00cc42082b78136074c01982b7058b02b40078aac856f026c01682b7004e0b1454b802d01360adc01382c50066026c00a89ca858b0cdc02c8f0b13050ade04d802d1b1e2c9415b908d15f90ade019809b002a111c519409b81362c72116c7e31d3d026e1168033056e026c42086ec81370adc11681d31676167401985d101362cec42386fb19dd0ade11681d31676167401685d104060adc37d8f7f0e461d64162880914f50b160e98b3b056e08b47bf871d0f3a3fcc2e880310b3a3a14019802d0c3a183c199832b0bf61abc33382c5089628fa162c6cf0d7a23041738864856f1dbc116c1d3006608b455f82b7157e2a6a15bc6e90062022439187591d622b62116c8471589074e019802d0c42183c5978027167608b451e80af03a6211c13982e1159a2d242988ba2845b00b42258b2e83a700b45978033004e02bc01c8077087a014c58a41c185921afc65c4049853a11bc56a4033805a00cc0e981c10091074e2c28d8e80930124573802d165e00cc12585d114ea0a742378ad5058e00043b0871d011229520e0c049211a2bf42e989b2809300cc125802d0ba20cd419586010bfe43f42c5804904ee074c15b908d146a00fc1168a25051e00b459d8359004e17440bc83010cfa169c3e2913d03810ade2258a3d145a288414e830f18cd074e065833500660cac01685ff0b16012413b860f0c4616c2031c3b703e501261368335066600e42e982b71cfe01ac146882d150a2ba2019c02d0ba2074c57482c505ca18042ff86b7006601242e98b3b14fa118c532802f15662b82024c5d3066a0ccc15b80490f761f146fa8725066a0ccc195833709263d9c5228a411d622922024cb3b05ea448c892851900c60d547b387230e3639c43e68759001229b480a8a6e801311842ce91190e4e0a7465c8df1012e0b2480b866f0796002426880491fe10d5659d82fd14820a745228a5f051a25fa031c03721b900ce01682e50bfe0b1457481d30066018c51e8a21061e1c6c7b38a1e861f2cec7b08a2a80c709341aa8441049a156459d8063144637c414e87290e56394c3e69123224a2d8c316853b0a1a1ecc3d28520806700b417285ff0c020b1457481d3092621b42258b3b0b3a118401385d11452287c0198f7f1d0a1c8c38e867d0f9a1e747f984ed0f1a423429985830b6a2d8c34882950e0638ec0ec8f8a85cb2ba40e982e5061e28ca172c2e5005a2cbc57485ff058a2cec2ce846f053a124c560803314aa1f8456b42c595d2074c01682c5165e2a1c1878a33006a17fc2e9849306ea3a346ca812901690dd653a829d0af10c3e12a824d164a124c56042c595d2074c01686010bfe2a24013833506660cac19b82c5061e05e43e5430f858a009c2498349061e21b21a4c2fd060620a2187cb3b004e0c3c180867d224a1f143928a591efe2b12187cabb049a28ba180c2ff05fa10341de42c5968218743078b3b070e1a3401382ff05fa2964162815b02ae14641808ac5052608147e781e1105d0b161c3861d0c1e1a344c484930525074e57483b1005a174458e85ff0ab20b1418783870692080c14982ff05fa249449183890722249c1c781d286930d540ad8b3b0b3a0d242498a4486932cec04587231cca39c42d3843f05950c3e187834906aa0a6c2498ab686ab124c5664349804e0c3c1a4840d02f20d5459d82ff05fa080c1bb8a6506ea2a421bbc29b0406009c0bc8b3b05fe0bf45238a8306eb0a3401791431d090d2657c829b15a10c3e1ba830f09262aea187c375004e06d435b83350666103415a82ff05fa24e44908919126a0d241db83fb12761e243178767061d0dd619a833304060ad4146892086ab0d6459d42c58ab22cec0168355058a0d662cf859d15c10d5617f82fd0716385437c81d306aa0e441c988b886ab0bfc17e893d073622ea162c5590d6e0bfc17e8355058a252449e86ef0df21bd44a7894b129a19bc31590330ea10b161aa85591676009c35b802d0ba20d6430b8377078a0dd41e683d1058a1d8472985a70aaa2554377897a86ef1adc2e8867d0dea1b8c37885a710021ffc4ac89550f763e343a890a1099d0dd61aa802d004e0d6430b85590d6e0bfc17e83c506ea0d3c3a887d30fae1f643b28377124e255c1de87a686ef1adc01685d1081a1bbc57c837712fa1e9c499437791420f4c80a875305890dd635b802d0ba22554402837512f2103437787e50ce22be44bd87f107a60ddc34c82c50cbe1d7a1e2c6b70df21b9c37b895912a60f142ae87e48c2f156435b87790efa1f6c3f68751078a0dd64aa86f506e90f1635b845b071d0dd635b845b12f10d6635b82fd127e103437786f90dea2be44a38943128a1c5433983d10c52))) (q (ReplayFast.packedGroup 6 0xb2a114c229044e07f432386248b0303043df417382e641421f3c3e70b8a384a29fc23d0b023802009d08d0a7e004a371c50710b11b260ea908281b7036c4ed84a113ad036e25c84a713a9035e06d800301ad1b0675680b4848f090412380248d5f25bc70085628d4b057c76f8a6a886b10d4384468d8d46172a188c68111fe0c421cdc331197d0bbe815817905dd0346068839a8cf30cc419f827c84df09bc051442f885e358a339c7ef0c91108e19b84228c2f06d4488414982be05220efc5f303bd06fe2fc81be819f0d3406743e38d920f8a2fec46521ad16f6017912e8a970d9c37544bd855e3392030c00100c111ce017912a88470cc489b43e38ba22c321efc4610845003e0da800e878f0ea46bc43b18c6a19d4343438b814607640534389865e258a1bec46905050c9e1b9916286073e8c04542238c8e0c9a0a4c011001a3744393814884271fa484441218426088c0124101820206f409042e18662392210fc79b0e4e3f240f4c2a11779077e2f485dd1a8d075e2de8389072e23a2055c129024e045c77e8039003e0e2c0ef81e703ae07a428180770ce6087c215847902762c5c7e884850c8e18e4064815507c60de41ef84eb05ca0c0c6e085cb0c2e326417083c51ab60e54467916901550c0e139826d0b0a0a4c1d88d5b072a204210fc039003e01dc125821f1c1e0c0c064884b0c1a187c27586e50d560f8c1de816506fa09cc136829310210df628c80770a6217f464c821d119a355c69283c70bce2352181c33d06060554063837d07c60de4751852305221a2c23984bd078a356c63a84e3919645a446744bd897a2e845db8c0117862e6c5f544bd85220f12239c2910d160f146d543c79aae34945e88c2106b235721c5c01f025200e41e381a51f4235dc27384e507ba0f8c1f38caf109611ec32f843902aa1a2c0ee8077155e10ac58b84850c8e37041c58eb3051e3f3c2398d4e878f3a64181801f025204bc01c8dd31d260f1c27181dd03aa07942728caf109611ec21c805d0a8a05542a585ff0cf2388435784bd0856408c31f8708897b12f431e870889c73a64181801f0252049c097803900ee0b1464990d9195e3e9c064860d0c3e11e4298842a878f3a64181812f09ce138c0ea83c7195d19ce181801f024e04bc01c81e700ee372433984eb1b8a32ba344c479090919ce0938303025e00e400f81e700ee372428181290ca213746e98e93058a436411c8ab50ce61abc705842a8ce71394275850302761aba32fc1750c77066c0aa462b9af22a9a0a4c185029114362868e010b8d15a62b4862b135a1b044d4462b8d8e1b644dc4569936226d436189a687af0f5c4b68569141d18a619c86a30aa1188e02982470aa501262ec8049053a00046fe46179f0a180c2e544bd8c6e148c33442d987b20b640f28cb6896319dc34644af895e12c425e899c8bf7013c86f45b18212041427542ff86ca0f6417f8345021213aa09bc369020601bc09b458388be40620b8d04102e21cf43bd45799e3a029a2aec3670ccd15560f28de685f3040417c45218ca609141a2450d8b8e09142e543c780a601dc0878c9286a329fc0124231878e08c41a8874e87970fc40b6902485070a64559859f000a00041418dcf1ff10f161e583c489a307d486944cf834607ba249c46322cd11065018a050da2276221fcfa31efd10d62df870287a7117c27a83d1811239547dc400982c6325c1e88c87001217b465243d182c610d4651816918f6032c1e98b5d192e2a8c55080151816230c01c837707a2329a004c163086a328c0b48c7b01960f4c5ae8c97005e230c04487230e361c747328e710f9a1e74004843d191d002654f8f8f06aa329c605912519722a4c35e8008886b058c2248c9688331954329843487f719f459143d38896058c64b43d186ea32021e6ca0b141a1b444ef43cb8796265435c899287971b1435f89b6878b26ec4cb86d113710ec65828b11132d0e6e1a789a4871f1904191438b8b0a37021bbc5f704e602bc59b82c486eb167423182a10fc2001400087a91e910d666f287bb0f8a1c9c3928df1000202221aac0a90fb90cd61d78418863b00fc751831c8667112466a432b8656242c36588f686571b1436e88fa80bb01742a68438864b441c044430f820604d2180c83d01110bfe1f290d485fb18e483242f58c7640ba10dc1dd1cde3244106821b02050bbe31d83610649044e0898f8885cb11dc4c542c5858a01440278ee0858b01d403b82611ba506fe2098a94828b0a8404dc0310fc1026657482c500ff01fc58e8027157e3adc422407f85ea01fc592860f065619a43108335157e154c01686210c1e158c2ad82650a6101fe04d82f5150e00bc01c884104e62b0404c807b00fe045c6a7830902de023438f872f01a6036c008847f1f6a1d2204cc09b05ea21045608273150e005453a803906560cdc17f8303015e3dfc55681350e36365403c87271ba22bf40208f4d19120b9203fc09b16760bd44208ac104e62a1c017801514ea01fc19583371bda2afc03d804115fa04d456b842108d20bbc0fb859f052a3d2404c8c7f0eae060c38681bf028a2a7217ac0150136009c59d8847157e3f1442182ef052a0bd42cf82fd150229b401787f485fb2cec8368fe485eb10f456942ef84e602bc01682ee85cb41d454e42db8a662d8a168c2ff0606) (q (ReplayFast.packedGroup 6 0x124391851904961f3416d85948a77360411985ed087a2f5c4b182bb0a76309a0b5c77702d5259e14e8b62899b141c2668858846734d41198da08a770a0c68042339b0217b44a68d810a7610f405b82331f5a35aa119c895046514ee6c085ed0a76253628384cd129914ee6c0803904660ca65a58012846710f46b540478bb2167414e846f06b201246f88cb91a962c4c80b85b7046614ec02383d50651258e88880a912c524462a0891092c70a3441c4955849627ca4a9d0050865253e3ac8e710b3e231414c90ff1bdd23162cf8e1d0532438474247f382521fca3a6c51b049e179c018874d1a11199601981eb128516ee35b8a050b76199435c8961140516ee35b8a0721ce38c42dd46658d6e24242ddc665088113d6282856888bb11746ed89dc89b70a6c1808c9488770164349845f09ea1e6c46285bb0f260a542998e3b09b610ea4a6c0b510b1252e18087c891f7130c64b48c580b2177427a846b0d261e843cd85bb0f9a1e4c2998b6d0876116447d466b8cd600ca41ec03109251fa62b289b0895f12bc41e415582ea05523d3c4f10a0a0f8a332c6b30d5a0cb430486648e2f02fc3f946c785621e9a357c5590d5d1aee3f48cd0892f006c24b46339b861c5a30ac6d30d8d117636a86ba854709b41514353a2221852080c35302010bc6462809885bf42c484b42bb88ba0bc2067c633019d08c615d823084370b7c10d42b386820aca4a4c2f11ac211b461142b3867a0acc37647dd89ea35aa03ec26900fa3d623ddc7dd01ca1eea3d6c7dd0f59125e23d8113092d20f67ef88808a0320f427cc50109f23602492c053128201746e9807891ef06ac37c48dd9406237450248ed8226126238bc7171136089a366c6d30d9920f64928d8889f313e466245018a0213d466546df91ee1b7c48186dd11d91b7e36f883c91ef23dc47a86db11d5251e0cb8152928b32d427b8d349287217c43186b910c124265038a050d7e2762471c9270e0e2b743518dd291bf23346a746fb8e121bec38048dd8d72281a42ec9351a9d016e02e805a8db3066402d46cd8db21b7c4f5444188821b3450486db13b91b3636a86d30d9a276a363c6df0d8e27ba35dc6bb0da6277a0ebc1d711ba238c1c688de909f26ac4d486d1131d209e427882710ba24220d4c1a9130d0f361e68adf14121afc4ed49418caa429249fc883136212ac4d0493d825235ea49dc93b138a274249dc93b072e0e444e6493b93820e344e149339266353a01dc03b21ba08ac01181fb01e642e4786493987d20f942e549379ab62fd40b38ca8926b2f840b78c68926745145f049278d42140c38343e3949e381450186c513b100ce582803315c60f8c36689ec80b7422c02d8436924b369466949219af240e45bc490f921e254a48cc1f705323902488c05d07ad232635b8504917f232436b88be921f259c35f8968921701647c58ef1016d1f2e01787ca91ff22546cf44d588b2135247dc48709a923be1f6911e91d32f9432c8bea90cb3e3c43248e780163752346c0351cb9084e3468212918700d479e48c19f1e214245dcf8f08922ec245cc3f12165043e01a810f196122862778492911f3844439cd9504f20cc4248486d889235d2432cecf1d2201746f44847889235b2422c44919dd0bc622f8463184d0aae15586a308020bc211bc23704f1210e8848c68908300c40178c50907b1b64477482f8e8e2b2a416cc2d0cb230ca402c43d100920a6089849490273bac0444809834a35da402c44516d107261fb82c91e460722401c3b722150f5e59885c8847708ec1eb46e58bde1b92129c2531702094c5b4824f16c1094e6758d3104a6336a400c3391c021daa3ffc5e512d51ff65c687fb86ea2d9a3fac0c10572026401f828906361fb488285271f29090e12185788fe70c6c0bc87ac8727030488287ec82e31c7404480050eaa394c70e8f9b072605c2180c71d0eaa0c021c0c67f07010a8e29682a28fe305a463947ef98122a3c84b47ed81fa396484a47e982da3562195c32b11d51f9608181130229115e35384568fc705d41bd81548fbb006c7ea42f3912e0bca3ecc3e9130d1f5e28288588fa7143c03e4271839a045c7de425f84be09c437443778bee0ae404c82730072454c1bb47cb8012424a3dfcc1906ea33da162c04d015228ec16247bb8c8e12123dacfff18f9185601c804d1c2e3aa405485d3169a399c0ce8b3300ea01dc30986150192080403740e78bd2039a3d9c3711f351ea61418cd68f4f1aac2e54161830a0dcc0b091628f4b43c47ab4799852a16ba3c6c28f18991e260898cb08f0f07ec8644785851a269a3bec5870ed62bd23bdc3f121750a5e02682968ef32a4c3ce8755202a2f02137c04d04dd1dde0088aaa8eeb0a6c7a4476f87520bb23b2c01b1eb51d7e18480d68eb717a427d849285470a8c626467b879e165424084830a7a19ea3abc2951a991d4e21e8cbc8ea30a248a4474f86ea32ca3a4c6530c9e165a39ec5cb013a139a38ace3902251c3601c852d04da375c83b83cf003a3f64078835f061d1bee3508506852f092c1308275058e2cac75541718eaa394c70e81431e923e6c14b81708df3457c0a946f5852a3a3a0a7c29906e6130c0c68f010e521cdc3aa86f5029d1bde2248ccc8deb004414046ef8a46391a376c65322651bae78984ea8dd33c9c2bc46e587e6) (ReplayFast.packedGroup 6 0x110c6114069803a08cc15f8357016e01a45f28b510bce09544158679175a2d44730811f101d01a605b80690bce331c5c080291d3e1c8c38d871f0e421d6439387190e8e416c616805901461f9c14a81831a163d247f2800d002207d46778739007e326c72e8c6b02d2046403382c1038901a60d9806886af00741ab838b8bce360a1abc2bf003a08cc1ab850703660d860298859134e02d47ed89731c2211dc70d805d1b2a36ec4474357857e014c01c82330856371421b8507086606cc19ec9f5134e08542bf84b314050c3e01c842b1d2220e4557821d10c90bc62528d631b06111c5be42bf803a0af66c184431abd0986700853f0aed043e1dc88de80d302dc371401d97c20984034801d04660af474f871b057e0bc4488810e85e31c9c75e8c2a857f3a7c38d87930e461f347328fdb211a225424385331b0e01642ec846b0b3a2c8c5a785b50cfa0a543488e3b12160e2c7fb818311f61c1427884d6857b00745be426180d2007411980b70a0e098402e88950a820f5a130cd870bb221640d9c4f3198904164c18c2a80d300741ab8d5e8083140442c401d97c201045a5801d046601a48888d5f185611944c140698a5a09b43de8039067a1c3405a804d00f218e4092810502061b040fa8295198a31a4683904b010d010600e80690081043e618846d036501a62ec804f9f1e361a020c01d0bb201045d98bd317d201a41a98b93104a2eea020c04f00d201040948233003a0cf442080890e361c9c1a9830f1abe11942448c2b0096025415e828d1255013e119801d00d20cf41a982610082049c094884101121c6c3c7872705e2128c6af404184660074034833d06a60984178810f007201e4027805100820c3c15f894909120d847de828d12560af4160898107b226321b0c07900820d841f2c71b1efe339a1b0c4650e4e1e3c21885330b3219841b08c3322ae3bb465042bf86a60bc418782611082357c04484650e361c9c3c78489185610c404a8533057e0af42cc859512a214a4201855c85e31bb45618a7716020a544fb426194ea2b0457e82f113ed043e1198069061e007419e84a1021e2bd413083e507d217342c3853f0a7a22741e78e591d021412130caf50efa227428286a3051a245c25384bf10fd043e1308353021e32c40ed858c894301a4119801d067a2104044871b0942357a251c46515ea30ac244804b1bb210c414a85330b9a1a8c6c444a18f1e1c9c1a98c2b08da12240258dd91dea10c20d9c2831a1d045602680a900e901a608a91790a0e01a405a828d1066128441a40698466007408a833d00d2454c8bc80390ba601340d9863909460b042658507026a0d941b680da8c73454c2ca83cf0b36150c31c836d0e6a199a251c039022a08cc00e8069067a01340d985d322a6128c265c26b1e563abc2e48939189d128e01c81b30a0e45e409a836d084a256a0d9c33f020638e479c859480d30cf4036807122f200e428384a31cfe01a41a181b280d300e48bc80710a0e128c13a826100d21a2409a8af50ed624e429e84cb0d523962344c103024a2c5c100406984c200e4034842a8947174c71f828d0c9e128a08ac01d022a0cf401c80b500ea013c24a807b00a2141c2c6c89d0b0e0f5a08ac5d3067a00e4026807500f2141c2c69055113a193c2c386390efa172404e811519621a222c6c039009a01e4130842b0b1a38e4012849709310cf62ec8d8683670cf432881b3099501a629f83d6803b08cc00e806917c24444615899588da260e1418d0680d301a45f0496b887236544368e111f5d21b601c842b0afe371221cc0530b0e10e2034c0691f5e01a47c7801d007221b40948e11108210ac28c80890e4639946f28d8690db01a47c7886d007235ec1258ce71856419c6c34785985601246c34069846601a44b58a5517a62fac24486610f0a193c01c917920aa1254215833b0b1a3ef24b5c23310da0c3c3c284891293308c2d5c949050633f2187cadd12d501a65f0803900d216ac8bc830e8b5701d40278495061d01a611985ab15ba2bf4244889f00d2020a2d5c01d130604a40f381e500e221042cd80890a321c8c73285ab0cfa1c246c449939abe2626244889f913e12fc4ff498392d625e6146893e92d700e432a917920aa125470d842b06620cec02785191f7a009412581f51b96339a436c01d007208cc1aa80a9009a01d48bc83551abe214e2448785851a2682187c86d10a5007601c82330f0a14b413683cf0b3625ac05a8dd720ee00747ec836d01e20c3a4b5c52d079e09b45a58039009a01e47088507198a357c27989fa90db129c42f4785998a08cc28384f30f0908ce6c0886d0466112469f486d90da11246c0486d9b0221b4119896a90db3604436823312f610f4224897892ff3ce421949799aea2fdc1aa897890db3604119886d12f711246d9486d9b0208cc436844912d525e661f84630506346a4b5c44b171d21b66c082330bda25ac436894d12e700e416a496b8bda25ac047894c92db093c7be496b90da23fc2248c3e91ff112447f49699c220f3a436c43d10d908ce1198d348f2b386c87942db8a8227f476342339b0208cc16d453b858e1e545b142db88962e1a119cda11b0208cc16d853a8eef0124125829d06b214642ca853316c61f243e7871d0e5a38da16dc35516963e3c61a8ced1b460a745f68f7f06b2))))) (q (q (q (ReplayFast.packedGroup 6 0xfec382457f853a1764394872b1ca639c45918399059115de61782c11a1915b66c28d2d1abe30ac23481048abb10f46b8455388922ff22a7c46318810b0614e846f0b420c043f08729058108ce2248d42800708cc0018d388a7b11246a2446b887a3362194c56d0b5108ce2ae80030a9e000c2ae823308d6158c01c832912e613362d684cb8892132a235c0b50ac613342eb8552846708cc2ae80030a9d08ce119855d0a7a000c69e846b179113b62248bca89a710f45e240a3881a07b40cb8745009a05e4599828d04f2028c18a8ffd07721a0c81d446b88d6158c26b833d9d9e014c01c8f8f067a10da235c0a908d6158c60c8c5f005e13bc276855909a6132a276cd370bca124a235c0a9081a04a40bc856301f62d2c7c7896b08d634ec2768c1919ba00c426940fb80a600e407d806c8ac710f4694455d800634b229ec003046614f469689451792153c692843d1a5232d4564871d0f3a1dcc7f985538bca132a29ecbc91a5a14f42a7c44b16d514f629e8d2d0ab210f469484cb16960d542eb8cdd183200c4450453d9a5a135e2248d3689a7175c24944cb9a6e3e3c69d42b3806e0acc253d0d9124912963d7871b1f81128e21e8bb8894309b46bd42c1800237c2027c4ef1c9d00762f385d9009e360a001c01d00060b04218c43d1add0e765da877917fd0b061ce8431003a000c1198bf11f1e2d2c16085e11b5911ae38386b507d207ba160c45f058233c2218c01d000610be2248da687b311245fc43d788ea1e6c393879d0eaa1c7402984371c361fcc3f786971a290e7600e80030727112c5c543118c5e0c42130c44900f905c6303890080fb30a47278d0280a3303c28d8c368027112c5b34003803a000c1c5807d003a17b44a6826100a200e4009806c800701f400e85ed0466117c21e800302e21d4c27b830f887e338a0b8c01d00fa09842f68053061e02d40b88ece861f09848468233003a01f40018053061e1c747bf808b047632b40af88c318f90c3e2f6879d0b05000e00e807d04c217b41198051129a1d4c2f687730f3a1c74564873708be13dc1e880031e4200bc21e8027007201345848c65191e0e4c6a44051803a01f413085ed00a6014405a8f0f02e33b0c187405184c22d2c00e807d007217b41198fdb211a13bc028407d84660074130807d02e20e2e21e8bd486f3393c5dc433d955e25a203ec33d00da25ac27785ed00f90d8645184bf140501f614689a7107226c40f3807c867b0d540b88b4b09de11245cb8e4f177d05c619e845f09de3ee43ce83d1005e06d42f6871d011605c41abc43d19fd0cf62f6845f06aa0cf4277843f00da3e3c607877719e50cf6277845f1f721e741e8802f036a17b438e808b02e2056c3cd872700022d2c1aa8053067a04a46ca8eff18223bb464040fb863603ec21b433d8892316a190c28319fd0c2653c828315b10bbe27b8bae84c3007413080b70bda1332160c4ef087d09fe1418d1884c3007411982a90bda06d422f844b09de3ee41e8879d005e1c74045817116cd091e225823d88922e2211dcf7f1ece314a10ac67d11dd06ce23b8fae831b0a6468640518a0e10cc4d38361042a0f3a00ecd8500a22df400e85da81f7386c87480fa80f7339c1848c6880a300741c5805080d31254198832080a301a400e823300a201b4029803900f60f3c21b8e1b1c2236547038dbb136201f625f888280f7014c21b852f0a4e014c01c86551c3608847488d951c22079c4ae81e51b8a3a9c0128551067a238c48a406d80a600e421b8dc51c36091c036847700d60f3a036cd9d10e501ae3068b4480a301a400e823300da01ac02883cf20aa09843b6902904790146119801d00d201b403580510a5e2f844ae8d830ac6194c2a782df132a06ca028c039022a01e4028852706ae0b02035c0391c0e01ac8bc812900f60f3c58b8e290ab6360a03dce07043a14fc4d789b113421594217406b8072381c08a807b079e415423581b30ab6194c714827f0c422c5c03e80e50432441403584d280fb11b4218824b127e455c03e83d90d4606342e582951ec901ee703821d042214fc414846b0fd226ba036c03900d2007403d83cf00da08ec130d02312de360a11dd055046601e43b280510476154c30f860b0c322c5c11e90290cd20d9c8ab80f3065a0e7211ec96f08d508ee119823b05dd01b600e8069007201ec1bc824b1c0e098403680711bd23ea411e85c90ab61e145f24261803a00e4703823300f60f3c82a899280f7007411982610c3e182c288848f07ae01ec4ae856305df214c6b1407b803a0f5c130861f091e14443058069046601ec3b284a1205219a41b3832d0a22182c30f8e0b00720bbc58b915701e60e7672d8e091a9e0a4c1ce8fce8943158c235c9891ac50bbe01c81150366146423580f901ea362417781e302f20784706870888d7357c5f0884106b2022438d87271e8e361a0d9c1b3185910c64c48d6887af0984288801d007201a41eb801d0072381c130861f091e25e21ecc9891919098600e8e0b007201a42988f310c1a18dc24783d908d610c42a78261100214340f281e70e121ac2235c3570863158c6c143d98a7e25e41ebc24b06f201b40388fa90b921e145f04379809a02a47d480a2833306641bc815486af188c7148e8a85830f5c3c18105820a2f8215fc51b1f95095625388ac8367) (q (ReplayFast.packedGroup 6 0x231432c8d0a82af09b429682fb0b3611f417e876c81b317ac35b868b1a9e19fc1f989e702ae07ac1cc84f11409011e0238bc901b2011c02486b7118e0a7466e83550bd200c42498c18856f00c47bf8e9d1f450a7606c804709a60364023846b01b2011c02486b7118e17a4018849300921adc463843d182e02a40e0cefd0fad0366696804781b2011c02482b706aa17ac5ca846309f611d43ce87a11ca639c43e6844917de3e3c5f9829d0382449215bc0d90716011a06cc049008e036415b8355181e118c3d442b78092011c06c843d19c5036601883d3087a03641aa82bf1f1e0ada15fcf7f0e3a1e7401884fb0eb62a4c61d42b780621d6c12ac449186d03666b5875b01b1011e0238be0822b227c2548254808f0b04673811519ce2c6c58f80490bd61adc7bf87230e3639c43e68727056e0d5461580471b0e21947c78071057e360a15bc0490bd6357c2218d8312c615b208acb1b163e00bc02485eb0072045415b42c197c201242f58b1f1636339c63480310252399c15bcc2b01121c8c38d8e710f9a1c4439380471b0e0b0415b42bf8cb2093c15f8dc312e90c9601c8438858315b42f580531b2a37746e2824b1b0614cc165851b0da215ea15bc8c51a0d09fe18d87ac842b24140f18a0482af0adc4824083887a3092028c5f10bda369a024c2150006012469e8ae900a22bbc21e8d2b00a6371421b8fa1091a0d641194051809208540018d3d15d210f40288a4d178a014c6e284371f4212341ac84ec80a32ba469e8efd0ac6014c4a08dc5086e3e84246835900a2112460d40518ac62ba4029894107f610dc2468dc51f420d6429e8375089233e2024c051042a000c0248b3b087a020c5ed8a631802014c6e28437091a3e841ac83d881073bf42188083188e014c69082c11b721124202408380a610dc2468dc50a66250477e83fb1f4240841ac8cbb200a020c6048c45005e11841928c14810732ec2818039089a11246da4049842a000c77e80490716371429980831732055c60189670f921f3c3aa872d1be200343ba8bc282af014c6ee855281073bf42818fa102ae2e546e28efd2042014c0418053086e12344a08dc50bda00e41ac900504fe113614e89bd004a12ec055888884ff11245fd415780a625046ee844d07f5012610a805100063bf40248c3d0006085402880490bda3bf40ab8dc50a663e84256827f005e15c461d8461064915c677e8a6f0892014c21b848d1282371477e8359182509fe0298437091a25046e28efd14d20d6413f44ad80a6250477e8ddd11ca0fea13fc449180d055e21e80d99dfa3092024c463050603640ab80531b8a14cc13f80491ece1c8c3e689671a4501260248c7684ff37742248d1e82af118c141843d1a090366231828301b237142998fa102ae3d9c39187cd04fe259c2248ae100a610dc24689411b8a34741acc54515ea374c6ca427f80a6250404183fa82af118c141815718ba01261ac80490eee15c4637415780a6250454183fa81b3118c21e85ed02ae00bc7b384930e461c6c38f8e710f9a1c9c39784ad0976036413f858d960e163213fc02f21022f7c004818311ce03520abc46305063152028c2150006014469e8ae915d610f46948053086e12347d08b5509ad014610a80031dfa01440ab8daf17ea30f4231827e880b37746db419f880a0ff41a2415782f20d240948503081a44a40f7819f034a10f42ed81571add176e21e81290a0605e420681ef034a067c894834902ae3bf429dcbd506133094164c4630641055e0298d9516aa10dc270889680a3000c7bd8129042a3bf40288937087a35cc6d78bf5187a014c6ca85ed049640042248db11bba36aa028c21500063dec0948efd087a014459d8d571ade32945f88b3d187236540b383fb04962eac6d64051842a10f400181291dfa17b40288a5b14b22e545ea8dc51b2a0fec299824b17e60a7429d4051842a000c7bd81291dfa176c0298d95086e250424682c914f2302c1fd8c3b1f42436457a8c1f02ce01440ab42c9825236541258053086e12344a0846300920b245a084491f422bd46d442c980a625040948efd06120b222edc003042a10f42f68efd184a02f4190458d808e35c22bbc4630505085610a8d2c87f7140c164805d1012374a10ac21517c10e664998f7b10b90b267c786a100a6140c6ca843700ba225c2468402842b3624001858d042a366477e8576842b000c77e8c2b000616341fd8503042a0b246c382c10092092c1cc800918ae15fe01a893c8733176c31187231ecd0b26206850301161c8c73287cd0c42361a10acd4f042a059c0b782c90bb2167414e846f0afe025400080891d0a1c8c1cc8aa88593327c7bd8c6c842b140c04587231cca39c43e68d870bb20a745918cb9042a0b220f8c17503e1188e7bd8c6d0582315a310cb23224e32e221cc4391c0d176e3ac87cd0cbe066c1b884e71bee1a4465c8d0e87f73bf42ed8d4f185610342818d8707f6357a2edcefd1856176c0b3912d02de31b4631857f1a95176e045871b0e4e16d42dccd4b1b0d16d638d87270e461f347388d6715f62bfc023458d9b0a000c35085030b6a3e3c2c680031dfa30ac00190810b721c8c499808a8b73000c2da8d4f003b00744a78d068b6b3bf42b6458d881a249c54a88970d0a25746ca43fb853a16742ec804b1a9616e439486911ca6) (ReplayFast.packedGroup 6 0x1c1a9812700d20aec02385f50ba203ea034cbe1008e001c2fa8353024e00746968069185605c46af40698a0a00e4094817900d22274824847d0eca03ca003c00710a2028a003c047000e17fa036c43d061d001e05184d7014601b40238603003a00b42e8810100a60d5421b82151c361fcc0c6800712f6117c27787cb07ad001e0038d110aee30d2003c45f09de160c1e8879d005e1c746258c59000e30120c6c053086e386c3f9803903660982080c0a3087a01b40808b0905bd0406051843d020235ba036c01d008e180c0c68053128201b20c6c0a302cb10f442340a381462f82036cdc50a8e16fc0298437081a00e4016806d0a06122c2738e891012016c21a836b1249028e02385ff031a05941aa8efd1ac22c0405480470c06007470b82df1d52323405181830f62318a0b2cd2d008e17fc0b2818d008e180c0168269042a357a134cd811856341c23682831b09098674b892482cb09840c6801d008e180c2068039005a059428186a104d209fc029843710ca37144a0854709163ce474484e70e0600940ea83250ec909fe6b28ce119fa07dc4b64269808e180c3508503031a00742068039005a358c5938053086e3714245854710123a2414e892484c30634264806d184616ac6b2418d831a0b5a127cf4f1db5063602385ff031a093c59082de849f3bf470b8ea9030602a40238603003a028c421418d885a15b20b8c8411026341a0b2cd8d1b161d34674414f9cce01dc2c5842b02e20b1200ec01d051e02a470b814f02ca05fc408414f9cce00760a7801d024f3e3c093401d808e17fc0238603029e0074692802d1b8a16fc130824f042a063402984371c3601740d98d951d2204bc0ee845284c337142df805d00a634940169073056609840c6cbc91a4a306464384a51a69053e00e8d2d0ac6007613f812704fe053c00e8f8f04a9053e13f814f024f00e4023802d0bfe18040c68d95024e3714329857d06b210ac7d78fa11c21053e00e827f008e00b42e88f8f0c0637142df814f1aae09a42248bd084d315dc67d414f9f1e053c1278215057e23020d9c26900a610dc70d894100ba00e436c8221085606cc09d8491067645ba15fc463057e25ec34784ef06050afe2bb8d1118b213bc0178492849f37140298941086e01747c7803900da0a4c2819081091a139c0bf8fa1080624946f08325119a0e0c21a414f80a601747c79073056609840a78449049d053e15f897b1a2a053c65242bf8aee0afa130c05302523a2c4a08260857f34442528c808567014c0948e8b064a01747c7907317ba371403682931e0609e428184e7086a0d740e883831199007600e8c2a853b0c94381401d9a9e09fc029842d008e017c00e85ff0c0215643c686b7052606346ca8e910afe402c0f281dd126a232c45b810f119e0e5c1a5845111b21e4437884b10fbe235c3138648831b16146e2401d9a9e09fc0c68d85003a2f8210ac053086e12347d08214803b24d400e418d808e09fc7c7805d00a6174409490731d1624cc125829d17ce022c3918e71031a0b1a14ec05300ba3e3c83989331a9e2f8400ec08b003a1c8a13fc27f010615b213fc56d087a35bc21e82c9071509867158bde849f2efc5e88bf7029e2ea210ec45f0a9d08560298941006e129a0e0c12904fd06360c68c2e820b187c10040fb887a35cc67187dd087d0366044871b0e4e1c8c3e68e71160616346b740cd849e3dc203ec76301150126017816f1bf1011e0238d390092011c066807d0d6e03640ab842e81b317cc1aa84fb01f63e3c06c839c81f70f641aa80fb0892310a07dc4fb0be620f442240d999e220f421f84611889033603e8047086101f66c28047819a01f402486b7008e055c26b40cd9a5a01f6023803900921adc2f580d902ae01f433e80cd020a070402984fb01f621620e0c0490d6e055c2f584fb02023bf428285bb11ba194416f4101887a14ea066c67d0d6e055c2f580a9087a14ec02984fb0202257c066410181f60d840f2844081f71adc2828e450cc903361928d9480fb012435b8047053a033403e80531d222f7410a821c80fb012435b8039008e055c066810501b217ac27d81c10bd610f442f865900f9033614e838700921adc023815701b217ac101805f0202033482184fb01f604a40f381e5206e0f8c1e786750a5e1a1a07dc0531b2a092c12c821506361c5c0bc80fb01ee0d2431f89410d0e43640cf8e2b0cee19d41f58295058e1d847388e530f42169c22a8fb8842b014c81b83cf0a5e088421b86871c36212c33b865e819b17ac27d80cc8203036421e80a900921adc023815709f60982066c6b7140a085428281db03d6079c48f89e7115e0fd4159847d13920334186873102010ace50b866509ba12ac500429d809217ac35b875c81b301242f5804701b21adc0ab901d183a360a10ec5eb10c104164af847d1136370c7e940d980921adc02380a901b2041433e85eb02ae410c14e89b11fea0eac1db89e512060fd4159821d0252079c5018c6909e22f8432f8008843b00e42ea8053076e240c1da89c7070e080c02f8d95115a08746dd80cd085611e41868fe30ed2250407d87131c56040448e42b3815215b2082c04901b202a402386b7163a2c84615856d020a014c236846f02ae371421b8d811b0e153424682b3033e0cb4355866a853b17ac35b88e9105a))) (q (ReplayFast.packedGroup 6 0x54020801d01be30e468a82890b420a848b08fb28203042c0098015008200742308cf11872040468a410b808200745f840418026014c4a08039000e2f6403f80af1d262f7474883391b8a3b5c6e08b17079d0076085801d02e2049c05a8041002505c600e810b002605c46d18bf3187633440d08cf316961ffc3b987a30f3a000416641a1803a05c46d18cd1021630ec0c584f71686004c5f98b3f043a014c02f8f7f00621c6c39084930e4e1d1c2f287ff03123c1c7e48273001a3a2c08b80fb039614641188dca82e3004c00e810b00a605c478780fb0a3206840d7874f181906be2eb859d1fda34441ba8c348343175c0d9417182e2007408581af0026014c1398e8b01f6146416e81a083672fb45d78b950316087c3b941af8026053e02980391b8a254c21b40fb80a62d1a00ec01300a610dc243810b003a053c69d8bf319a213f40d78c9d01be0b9c1448d5915921c7c3cb80fb089236a20d7c14f19a2004c27e810b1876009c5f9801d1a76014c21b848b091a121c6e2894119e63dfc018871f0e42124c3ad87970e8e17443ff8db10a8a09cc3dc8e8b022e06bc2cd85290a461a7c383870109be1a0c25886bb1562071c0c28ca6835f195c436847f0981053e00e810b02e21efc0a78cc31fe614643ce879f0e3a1e5c7bf81a100260f3c02984370916121c6e2803904ca327406f87bb05ce009407d841e8343303c1ba8cd682e3175c230859d00263714299810b047a2e547f987a10f9a07a42db414f85820dd415940df8026014c21b848d1b8a009c01c82651e1e0534288852d200a1544112832f01be04d20a6c053086e122c4a08039079e08a411380f10275042e00e8013002a053c08581b3029a34ec0098015128a11d4001843b1a69053e0098015003a053c2308d3a829f004c00a801d029e32d45e484fd1fe61e7438e8ac9010e349462f8fff19ee050c643414f8026005400e8d3a81f700e4136852d05f612842cd847f1d69007600982b90bda007407d80b500830cf42ff80410d6e000a0a6c013211a3f6c02985ff21fa15f44b48e8a81f700748548013003a0ae407d85ed029a09a46888cb309ee053c21f800319ae2d2c2ff414d803a004c01c80fb0bda368c66884f7087e33cc5a582d481f7423429985ed17e62ef40b882611fe5007607d84611a2e03ec0d080fb08e203ec23084550026014c21b848d1b8a17b415c8027128200e41238cd1035e053465385af003a0a5412282b50fe237ec196824b1fd5053623084550026014c21b84870bda00e40af8fab0e461c6c38f87211cca39c43ac8dd10f2e1d1c6f18e1d039205347db84490c5a19c41b9847f1b521a0425087eb022e1f6c2609147039906be24680531e7233cc0128f7f1ed61c8c6d487591fca0a5454685af035e2d54425424781f611845f940fb81f6004c0298437091a37142f682b900720acc1548246856713f465942a981f613247dc879d0e3a2ef47b3808b1966316430b8fab1ffe320207dc01300a610dc2468dc50bda0ae401c80fb048f02d47678e91155e39ac87e83cf01c220e46dd828c81f703ec11e826909fa334211ec4fd175d03ee0098dc50a6617b40298fb90f3a1e8438e87550f9a42d45f98143013e0a542d78ca68027112c21e8b7301f6118c009844b16ae225411e40fb848e03ec16282a8848f10f42258b730026225412340138896004c164846105650b26154801301f60b161c9844b058a0a0c5b34013887a112c5b982c901f60aa413480128593112c5c642c588962d5a160c4fd18190afe2fa8002857715042fa81c100050ace2318b5884d3252c134429d80061adc28287a71f02110213fc15d02f6201a134c4610bc220fa133c2951bf5098684390b4842b0fcc02441df83561f9a0e0c6a10bea171a0d9c46108be35020d0c46308c230ea07dc44b16d6112c07d843d16e503ee225809901f6028c11e40fb97162e345a980fb16b61ff45ab800f16be41640568c49170e1f9c0e98b5c81f72e340d08b57001e03ec5af41a18ff62d4a04aca43012906761ba8cfe831b205c17188e082e30bbc5f6414f87be177421d41459d4631e2095c0591f1638ec76c819d03aa00f43ca41278ba217a4001410b8ba2077c00140fb80b206845bd905901f504062d0814481f70cbc19880591afe3f6c091803d1c361244012861f0902080418c8fe081b304ac18a817922b603dc4fc8fda8147036420c80a281b317dc76385410832123424585c70ed61a9c6df85230b29028e2fb911d228101b62fb85410a5a099c2ca40698bf21d42027c0bf02161f92020c6030a12010200ec04d03560a9434687871519001e00e8007024e0e2c051401d803a001c09385631a5a007600e8efd000e049c0518047887a0c246b7401d800e049c02381010146007426984a3087a2f5c5c8804f17b500760518007024e158c02380070202049c051843d184a011c00385d1024e01a4296801d04da01b40518101057603ec2fa843d18ca00bc06c40fb887a13c423a879d0e3a3d9c63240a3800e011c08081270ad901b60bc81c080d301a400380fb014501a60038127008e17440348783014610f403684ef1ad5028e5f08047000e04040518d2c820300e401680a9009a053a051c00700d2049c0518d6519c2308c2da8f7e814730ac1f287270b7101a60518069000e03ee093838a8147) (q (ReplayFast.packedGroup 6 0x1460098be0809f004c178404780260af2020c11b02d5009e15c8099006a039a00ec48b1d12101c381870109be024a009c027003a004c04d843d1ade009e02880410026011c00e8027024e02f402787730f3a1c74045815b1f56014c21b8f8f0892386c68987711945013e00e804f004e23fc02340bd803a004c0208007008e3e3c37b409f9b8a00e4029897f086d009e028810b017a004c0208007004e011c029801d086e12344a0805d009e43041a28f8f0dee032486c8e951b2a0d7c094879d0e3a1d540438fab18b2312c3cc809e8253011c0098d95022e01442f6801d0082001c0278f8f007211247dc8c6f144e344c22a8f67158e1f1c39181830a321d6471d90c5045503260098041000e011c00e8f8f009e014437b80c90f3a1c747bf8ac91f5608ec3da8cde8193004c0208007008e014c00e8f8f004e013c0288437091a250402e80bd021617b42458dc50a8e00e42248fb919de11547bf82b70e4619f473287591f6e0804689802503ee3b24143829506e216bc29c8e590191042e0098041008e133400e40d78072381c0ce40bd8082004c00e8007008e3e3c27e86f681273e6471d40518026053c023404f8026011c00e8f8f00a20952023c013008e01341c58041000e1d4c0b885ed087a009c00e84fd02ca2c24027878d0a4a0bec1368e8b19fe045c83f80931ad6117c3b983d10f3a00bc0a18c650fda323a049c01d00260134020843d000e1d4c04182eb01161c8c3908e710e8e071c0e481831e7e35ca027c013003a010400380270ea60e2c21e81710bda011c0b284fd009a00e46718f7f087e0adc391871f0e42115422f80bd1cca39c439787470b4a35ac1c38fb70a3a430423f809318ca09ac7ff82eb039235cc2fa81c11a9a3ce40278520812700c4584804d0b5a046c0b480d7039a3c240e4820507de323c6b988a5052e17d43508976808f011c1c5408383561bac2d14051802604a400e814d1f1e01440098129007201040038053011e0074013810b016a10dc78781091cd6020c27e8e91049606340a68dc50a8e2504049846308ea0f2c3d08d571ce21fb480888f910aa320a0c6c013025200747c7809307b1020e04980130082001c00e8083025105360098129003a01047c78093046504a6218809380260104003808f029a02d40c68e91049604a423184fd034217b41e88fb900021e743d0879b0e3a39c4393808b059606e404941a1831a010400e85ad0996004a0c6c14d011e011e0238171887a0104694414d829a004c0a7c8c10039053609484fd087a01041bc8bc48253004c02080070252118c65a8283196504a6009801d0082001c45d8752821700740098041000e02d443240e7815e10240f68179025206940b88ee481073e3c199404181060104009801d01373e3c2174083887a35bc020c0410892004c00a801d01063e3c61b40638bf210240df892700c61a144ae408380260054020808280ff3ef471c810280831124020814f002601fc00e818d0136099414480e700a63e3c21b89411b2a37140a68547199a344c28c852f0b3e257408585d10bd236ac20587510b8a1c1c0d086fa8217042c2d240e78026026c132814f087a118c2248041003a33fc2cf8d6d0bee098c0ab8c650ea200bc89f409b831a053c23184490026007401c809b00a63e3c21b8cef1a26371466680311efe167c79c87e10e3a0a543ce80e7022600946d5847b0bf23534248409b86ae167c0c68753029e007421e84630892004c03f82b900be06bc2e885e91ada2c246718d7304e600c47bf809b0e460a5414f8e650e961d640dd8c650cf614640d985a8837713f40a7843d003a046c563818b1d1e35aa0d9c1f71cae3e6c105834b04ae116a0d7c43d19c613f441e418d802600740d780ab80a6017421b8dc50a8e02aa0a6c14d01f505860c291128217118c3e28e650e4a1e847cf808b037611d2020c041002600747c78015089230dc224801d0082004c6e2854700a610dc02e8f8f029e005423180ab02163c3c08b8d131aaa3334564816d0e461c6c390871d0eb237443a3879d02c2039c6518dab1fae167c7c78ccd0306062c6cf8ab106e21bd4142410b802600740a780411f1e017402984371b8a151c055844908c6250403f8039052233bc1008d13199a00c47bf859f0fc21c7408982950f3a039c6d585f9042502ae0298039015e44ec76782010155010600e814f035e1d4c21e8013002a30942318d4915921c743ce80e71ae617e439087470e461d640b68b0900fe00e427e84491ada09cc020810b0a5a0a8c386859b059e19743308e8f0cf63a041918507030224840c6410b99fe0a440858ce2835f004c00e837702c9018e06f8409037e140c03141a19d12122c283419d86da36520b8c01f0fa5053e00e801300fe2144051838a8217443417640ab804a02ac2194101815e09941bb85f92102104c2818ea51d320aac1538a671ba605fc0f940df8bf2104c350850305e5007600e855d087a007400980df002a34a45ea8013000e1d4c27e8a930f3a0c0467f40df803a157400e8083003a10f45ea8d6f087a0672020c3ed0802103c138401d81be010400e8dad17e2333c69c846109fa178423a879d0602345206fc041003a333c00980df008200746d6814f0026005461c8da103162d2c6788f111a29037e020801d1b5a040408584610026) (ReplayFast.packedGroup 6 0x47c3908445089e1d1c0b582551fba0aec123409580820254005803d00a2050c021811f1d3e00a438f8445089e1c640b5825500ce377c125824d019214b470f40418082002c15c808f016a014413082050d4a3eac08b816b0e46179c7488e71049640440dc4041801602c416282b9011e02d40288261025215643868040825305b404587231ce209542f38193053206e2058c00b0572023c05a809502ee427415c8051059209840378865016101be060803d0fda0c6c85b852703fa01bc1154041808206e441280c8822f014402086a5040901ce01a812d06d601ca076c3a101d90256114809504c1025e4c584ea812b002c04b80950236050c028811702d23d9c227872104aa1d1c2a08fdd0382091a04bc00b0572023c05a8097022f0144058c16b06fa06e204ac26100160254099811b0572023c05880b98a0e2034059c4f30489025600582b9011e02d404b80b90166025402840d7888a06ca065c1a5037d02ce059823c817305c404a81a081670df40d7400b8016014204bc03900a6397a043c1cb089e08ca036c7d10115011e04c80a2808309547c7816a80170984020800b0166011c131806d040a08a418a816a80db0994000808f193a014c6ca806d086e042409a80d703620c8c102817b04aa06142b982e71169011e020800b016602641318001045205a404387230e361c8473287270e8e380c04b804700020894122816b0bee37643ab8156812f099401b8053128236540368225086e042409a80d704aa09140dc848b0b3e025c0c08289211e051428c837b1d9614e204bc8230ae614642e887c680db01b411240418082098a042c5e303d10106059800b05ae02640428097008205ac78284430439010616b83230192081412a82b7057a08a46e2808d030a146c08d85330e461c6c38f87210e4a1f54732874b02921cbc3a38459098a131c020820b02c216a40fc830b09fe181204bc2d7000204a40b58f050409021600580b30132021416b80010646089406482550452023428d87230e4239943ac87471c0609140dc8fe51bc60a542f18e8f048d021601c82d7031607342fb80890e361c9c042816b0842012c7a68dd903060a541398323019206e476e80b900d1021616b80890e3e1cbc391874b019208a408d82ec80d3054c0ac86f90edd002e130800b0166025c1318099039a032c03482050d4a05aa034c26500a625046ca8e95040a06e408b812502be06148a6808b0e461c6c39087591ba21d1c0428161058a01a400240cb839a026402380c104ca00d402989411b2a3a9c0dc82551d2a16048828dc50fea045c092859f03ea0b141a2914d02da022c78b87230e4239943a380cb06523872065c3710cfe0e3412381c50c521ee40c183ea812f002c0658255019200c47bf851b0e4639943a587590372167c0fb8e571bc616a47cd820b04a2178c33883108017098405980990002023c005826d012e14b405a90470e920a8c17382cf02ae19ec112400b84c602cc005820704e600d408b8d7b0eca1c8c38d87590e4e05ac06481b914d63d340fb82050306119c7cd400b840e07347c785590196017c391871b0eb21c9c0b580c9037211a47a681f70016060c7cd89650619081e7bf80c8839b0004112418b800204a60518224816702cc17982630252050a0c4c445052d04a60008445044a01b40b540b3831202cc073c301024d02ce04780b3061e0a7c0e680e7037e146c0188f7f03ee167c72b87231ed6092c732874b0eb217442f185a904163f947cd812907220a5412e82c4831302641318001044a050c0518147888a05aa04bc52d05f609b46eb907701e23f6204ac169010e062c4178720800b13fc123400180a211bc0dc82a104c215d400280010129002e7bf871b0e4e062439087471ba21c8c3a58031056e0af4102815f030a05247ba8161012e071400584ff0462051c10482070a3a0fe2176c2c505da3a0c020432382d208a218ac02f1e090c461c88310861f113c12a430d86e22ac200ec65300390c260158f7682cf0e54271408582ce0c9a00bc085002d0c0e23c87ba8603113c0f442f384aa113c0a1409b889e026a178c007037d0bbe221816a834b113c0d242ed85ba1d7c16242eb910e21ec1c6887885c7108c1a24165888a050a087c80502c9004e009810e80f7004c03d42df802624ca16ec01310b9094e009825285af004c42042d5802642b2166c01316590b260098b20858b004c6a742c180262f9a15ec013163d0ade0098b1a856b004c5a842b380262e92155c01317750aa60098bea854f004c6c9429f80262e0a14bc0131ac90a1e0098d9a84e3004c6644269802634ca131c0131a5909860098d8484af004c58e42558026360a123c0131b1109160098d80847b004c5f1423b80263642119c01316fd08a60098c68844f004c5ce42258026361a10fc0131a5d08760098c9a8427004c66242058026325a0f9c013194107b60098c8483d3004c69841cd80262e020e5c0131b1507260098d96837f004c5b241bb802633d20dcc0131a0d06ce0098cfc835f004c68441a58026342a0d0c0131ac106760098b70831b004c6b1417180262f4a0b5c0131abd05960098d26829f004c580414d802635a20a1c01316f904a60098b84824f004c5b4410b802633a2073c01316c103260098ce6817b004c5e3409b80262f92049c0131855)))) (q (q (ReplayFast.packedGroup 6 0x174c01c804d219e05740bd83cf1c7e02f403c81091f5e09547008560817b01c410888ec81731b7c00140b182061262057c0ad054e17ac0f440ad8bde178c13440ab8156057c0f683f703e502ae05e83f7055102666a8842a812b01bc16240938bce0332040c081044901b6059820500a20914064815f030e3dfc036871b023e1e4c0a185fd013e05aa047c17b207a0b1434a81d6810f04540478b770222026482a80ab06c213740438095012502ae25c84bb1159026648e84bf10e90256000808f022a415426e80870c96191c31f86430c16189c2648b77067e0cec19880ff07aa02545828099097e271c50b82f7069a19bc055869b0b5a155c2c8855b142a16cc4df80ad03221cfc3878537031902b60da8971128502ae00087f70e8206444d881b5036e0cd44814099915e1ae4456409587aa025444588af115a22ac34c834f0ade19ca04ac00107aa12fc50b86990fee1d040c889b1036a06dc0de8903066a2792049c00107aa415426e84c916ee0cdc07f84770caa1214285800f007a06d42d681130322171c28a87430c4a1fe4336869a811f226425984b51159021e50c84bf1161021600080150125020600085ad001d01ee000809280c703d407b80bf2261003e049800d801a003c26c816a801f089403d806304520144112820504c2003c10980ad20b21f9c0e9824480c70894031807b989201ea031c22500c601ee109800f04c1018e102822505720264056905900c61f9c7c58245058a0b7c0dc8183052a130c1b985a10e76052a033c11f0171018e0568b7b01b21f9a024c32b11e608ec244814c801b00341098263044a014403382290646046c01782610b3a17647b38e850f8e1c8c390862d0eb21d1c7ee8049070e018c09e81b909b63e441f7883680c7098c1098051045209847b3871f0e5e0894191802f040a05ec05d80d3060a018c0dc404984c6084c0288067045209847b387210e8e01ec01c82250bb20134162809507e201243bd82950b5e02ca03dc21300ce08a408d8133016e0214052808680cf098c02882c9044a095c0338081006a098404782c500de032403d8f7e811f176410983f1011d0206033826300a2089405b814304c23a7c01e87231cca3794222851902d6077c3f38fdb034e3b44215406784c6084c0288205010200d41308fab0e46019c04ac0510426098c10282611f561c843a387231ce208942ec815f058a064c14a80951172060c546409587e2013454681831cea0712047c4db037102061098051040a057c1318143023e023c13080811f55023e05b82c502fa0fc440381391029021e05b827e810b02dc05c406187521f040bd400d80c20144003814304c6089404282610b3a3a7c39187cd0eb2113c12a844502d642340dc853305360a1432d8b4f06e20034122865f01290216003814304c6098474f8081807a01ee39180678eb208940dc829b05aa0c6c14d85d91cca39c43ac8de5058e196c28c84d080c7176414d84db01160fb4391871b1cca40d487c8b2280c30184130805104c60894162800702863a7c391871f1cca1d643978de50a3211140b5806304520b74731847f061200443ba81b880c700fc112800700c608140cb80c102e6432c485406384c643ec0dc406180c60144162800705ba0b5c1318143019208a403d808d049a0474391871f0e961c64397806100cd018e0288225000e09841318143019217641268dff052a11140b58dcd02563f6a029c819076e2182023cf4310ae216c2b2818c8017000c0218084800300040058224808717442f5800280831adc15f40278cfe091a005c261008e02040a3805100a6009c023800b011e02040218ddd0a82377c02e80870082025400c8263040a091c2f581b91d3e1c8c7388e650e360a6448c80631bc6404488780c90a32092c70f82c4808317d4350804117bd02560148263040a08a474f811d001202ec38f87190e5e019c06a824d08fe024617d80c8810f377400f8f7b033642048348159058a3a7c16e83710e461e041318381048d0206055800a80c737d439382991bee04fc0484047804e018c15c8047028d018e00583770285012e3069138804f0c3c0058087004e001c07382b5033a0df40df4027810e0144027825500a6002c0318095004e0b1416f8205048e178c33f81b90b3e0dcc0a0402784aa002c1648027010205ac1028247045206e4210804b0bc600bc0b180bb16ea023476e85190e360324385828903ea411204ac00b00a6018c7bd80af058a09540dc82290b3e0254221814c815f066c74d8039057202640cc8e9280c702bc15c809901be018c0808290810f002c04380ab800e050a043c00b0156050a029c26100a6021c07d80b1019503ee07d805100a6021c087844508da0c82087c05f021d03ee236805100a603ec14182f1001503ee00580e7800e049a065c00b000e08ca043c05100a6021c12282db1d76146476384870a82002c003846d02863a7c116871b052a1e4c72585cf0ba217d43488f6d09e21352043c00b00a6001c043846d00a60144005800701ce0a0c06540a38b3e3a12029c00b0572026402980a306ee02d60b2816a80a70bcc12a800b015e014c17740b1888a0682005c00b0425014e0298c9d1d9e10dc07d806b1b3902562f18472801700040058224808338f42e6400b8016025402082c5057201440a1816d1d3e) (q (ReplayFast.packedGroup 6 0x3962037c34121090126026868d018200d473f80a71962090c3098f50808f050c00781b500f61204283808b091e120c02680351cfe005403e82c5008e09b413580410a5a149425e874900f2055c333806f1cb2049407585971c4616fc4c383db01b602ac02440478286003c0da807b0902141c045848f0906013401a8e7f008e3a54334889d024a0384077835103f60b247968344808f050c0da85070116011a047c0710371011e03d82b1001e06d4240848f0a0e120c02680351cfe005474a8669011e1adc00185c1008e027465882c91e55023e301841d0539022e0078483090201ec01a804d002a37147ed8895013e10cc2488d9d1d2a04446ca8669014e08342e085c50ad2000a03ec07d028501fe6bf814e80fb02640648095006a003c241848100a201ec0268387002a1e3405883f1011e020400782c904aa09842f3808b079601f4391872104960a5473287590e8e029c0c190b3016606e42f38e7f0b3e41ac70e85190cfa0c0c03f40b180f600541314095812a0e1c0da808f030201ec00a838716510256028807b002a098c1c381b50302025405881b500f600541c383f1011e233c20d86b700061bf405c40b180f600541c3828e812b023c04687231ce20fc41c381b50302026406480b1006e01ec04a88ce811b02340178228816301ec00a828e812b013400a809500f20b6485f8cb6812b092c1b182c3012a105204cc14300f600541c38203051602c40da80990a0e023c0c080b98166234a058c099040601ec00a83870526023c007809f20aa06d428380b311a6267c07584a91101026604081b50162142c350807b0072013400a800f04060e1c14980b9013218fc3798e09096204ec15285c702fa3ce446680e500490266101807b002a0e1c149804d218206d401c800f0132120c061817d02ce03c477c80788187013472e82a50b5e2de430c8f50817301348608039002a0e1c05c40b1810201ec02690c1036a00e400a8387016202e620a8cb71c5d02c60da807b010200540078203070e02e4345863f1c121a74258813b154e1a54149817d11a6233c05888cc817306d403d8015001e0e1c04c80c3070e06d434a8203052605f405c40c38c560a9205cc167119e234c058c0f10386219a04cc07b002a003c1018387044606041498166812b0a5485f408f82da014203fd105004a18940fa87b30a7101c604587230eb23d240fa8e651bc637ec28c8954800300040c7400f801e0bec12a80391f6a003c03d85d3002a001c109805104c60b2413085e70372378c3e2872501163eac0b68323012a0812035c385011d00863508040801f000405c807100f6174c01c804d001e10ac0108f19013a38fc04c80768043000401c807b002a003c146842b017201c42e9804d0186032c01085cf0b96027c7ed8e51218e017430184df21163cc4257836508690086000807b007201c400780cb009a10ac061806b1c16005414680b900fe001c2868d7d004202f428381ab11fa43041c280b08197013400a809d055e37aa061c0391c0e18dc4ae8078817b02f443f89a3096e266205ec0bd10fa12ac4ce40bd893e127444240738c9e01cc1a240b980f601fc00a828d0172027c24a807b002a001c28380bd0d6e000c3738020817b13c44cf849b133502e6000807b00e200e400786510ba638fc04e8015051a10ac1f4807f000e01340d584e10d4e1a847168fdb012e01e42aa80b10a46030c09a817b06be004a058c07b002a001c0268ab50a22380453f853122ba191406e8012812f01ec00a8af50a7e2ad2038c001001e00e4215807b002a0a3402680a7055e38e403d804d0072009403880a7130e01fc2e98015000e01e404b88950172454c795836506da32bc78a80b0817301ec02680a1014e261c00a80070bea16242e1850b0aaa139c24b8501122626b44d4898f0d8a08ea04bc07b009a029c14a8015000e01ac05c85d10b82170c04b8d9d017a141c48940bd843e072c11e8e87021502e603d804d014e02844c38015000e3f0c795836506da02c405e8f14816301ec00a8007000613e414e407180f6013405382af0142261c03f85d3007200540038071085639a4058827506c601ac05c80cb00061adc05785090a02269a065c07b009a02840538015000e3c5401c842b00fe02f6035807b002a001c026898b0b8a144439e8f310df6142a05cc07b009a029c03f8015000e170405c898b1e2902e628384ae81630d1413c80998b163f0a03fc00100f600e400a8007067e02c4007807f035a10ac38a8f1480ff01ec05880bd00720054003809f0a0e02e424c809900f602c403f40bd820e01c403f40b9867e044c082848e80ff0d0c19f833b0662174c01c807f085502c6000800f00f6005400380b1035a3c5403d85d3009a0424086834306760cc401c842b04423ef2058c0b105f60cc401c86690a5e10aa058c07b0072005400385070172044c05840b9807210ac03d8015000e174c28380b905f60d0c19f83310072013410b82111c7e3fec03c82550d9204240538fdb0b861aba05cc07b002a001c17d80390172069c2fd80c5217a054c05e8ffb0302371c1d187030a02180c2208002817b0cec1d3820f16f206040748d950c36123c65840b980f6005400382fb06760cc405e8415051e1a541bf817d002602e486d8603071e1c0a05ec07b002a001c17d8343067e) (ReplayFast.packedGroup 6 0x262a009cbcd000200f473f81a31dfa050c00b90f7090210948558e591ca200ec88290e5017e171487740019ef2068c00b90f7052a43047218001003a004c5ef847d004600d4146828f048e00fc23e8009008e0ef4130805104c606e44868070808f0d9c4b0804590920bea01ac03503c20d9c1e08416806b3f3c1dd82c4804718d434340139ef2008c5e6804b1fc6004c0f581e51fea12ba009ce431ef200040048bcd0046005c34386410c16183c303804b1fc61a2c00e8efd028643dc15790c10026079c0f18229023a051c4378ddd048e196412a40139dfa068c009828d076e200c27384e507ce27c40848e190dbe14ac2af81c88027004c0ee84ae8047068c87b82af21823bf401185030d4239cc27486ff082200b42e085f505c6013a011c2471ef2000400490f7004607ac0f085670b86209a011c0010012068c00b801d1c8643dc14a80230ba2170c1e2828d051e00fc01a83bd04c201440478262806b048442584ea804700040048e4300460a3c0bf88d711aa1b6c4674023802e000400e8f7900460efc0f1884f0d9a264436e89b0804743dc01985c503463a6c7bc80010012005c00e8e43055e0a54860828d007e39fc011852d0b26092c10c83bd03c6110436680511bf6098a011cf79034600ac05781e303ba0ecc011836f05c6021a011cdbb10961392000c0171ef243dc15781a32182390c168908122de0314855801b0046031c79580350002056c16e863b008a0a341d290531d4608ac1b4836b045e133c3018247015e00cc26e8114808b3de486081a321ee0abc00b82d122de0314855803500020b741c3815b1e56031c01190811dfa390c02283c30d0e3f8c305863d0c6a0c74024860304f6094c49789231262011c494892d0ad60342024cf790346430400b916f112a32bc27281e70179011623e835f062e0c4c6f08625090a1bbc1298877126212dc494403583c2067c5bc863a800342ac16890f70346430400b916f018a3cac8408f791dfa050c721800103c63da427285c5211a32ba000c34722de031c011801b018a04f4264863b16f2000414683a520a63a8c115836b045e00d4015c603015e44d44824001870e06d446788b50792000439f87410ece1e2c7c1802b0d0e19047f186351196234446b80cf0dba219c0f388d28057233c1e188d908fa1b4446b40178346390c7bc86a7179a3da40f581e30092005c31d87e30cee0b1414782dd11b2236c46780270d7e0a1a00bc0491ef21a9c7b481e303d6079c0d18efd028613ac5e68e4321ee212c00b8025007e00ea004c051001208a200bc84b0c3a18443048619055e0a540fa8201002e1a2c33b81471bba12343318f2b22020c4c6dd83b8802f1824353853906e2016c44a806d058205c411382b305561084022802b0176005a036c02901121c8c3ac828101ad016e3018663006600d2024c0491ef21a9c7b481e303ce2f3430e861121ee0abc8608eb9007a018c345837f0a7101267bc86a71ed2078c0f581e703463bf430e86110c3618240a184eb179a186472190f7052a109421384850092180c33185c71c4e1234795805b06de092c04d8603005202243918e71048e02bc01982c70cfa09a405181ba80b70c640728f3a80930abc44a8b77195e0cc408980f31092080410785970b82166a023c6b7015e180c497403b828e390c0d180071c76423472888951f32094c13d828d125e02bc01ac44f0391004600886d70d9625f2018c8f70735001e0428006805f017c099401da0760e141f080a68023256435e8956800b050c0028051045206d4191801d001e11fc03d802f011a1c8c38f87210eb21cbc3a3811b01aa00440188183035602cc0e3403184c201ec00a8eaf052a3d240dc401d845206d40ae800f08fe046c017808d0e3e1cbc7848204800b014400e8081028601ec026807d058a02cc00282c904c243047ff86a1040a3eac0af87230eb200c418d80348063098403d801504c60324018803b0b9617d412a8093037100ee13082951fca06e200ec081028601ec026807d058a011c8608fff0592007418d8261040a057c01ac00f00f6013401a8e7f084a3a54024807901d600ea024c07b002a098c125826d04b2095437485e704cd00760238143001e06d403d8481009a00d473f801500fa0b140248e590d4e09bc02d832f025a09ac03c8e0700da02742e784570b963f6c00e860280db0cc427590ef09ce0b9400e850a80b701ec01a804d1cfe09bc02d82af013a3cac100878880b7003c03d804d006a39fc72c86a72182005475785cf0dd2016c2a18e2904822612024c143001e01ec241804d006a39fc03e82c5008e3ffc86086190092009407280e3017e01bc0368f271e5615246e28517012e0922036c07d058a050c03d804d006a003c24180471ffe1864024802501ca038c8608015051a0e14036406f802a2a3481d8f2b051a01b61dc83c1080e1a1a024c6190286003c0da807b0906013401a80472182008c289851503fe37140248a8d00da08fc092806f0382142c33384e713e21642037c07b009a005411b807880db003c1988b771e29012603d8dc5002a0a34007804d006a39fc86081ad1e4e2ddc096826b156a02744198073101612ac41d40478286003c0da807b0902013401a8e7f00fa0b14283808b091e011c036817701821a3407e81a90a1e01240378b2b03fe))) (q (ReplayFast.packedGroup 6 0x1e4016802b048a06e402882611ece08542cf807f0e360b1412a8077012a0814660816a805b007402182608047002c00b805b0132051a00bc00b010a005a00ec0110002029c00386b7010211f400786ab0d4e01ac04e40118d6e00440008a568023020435b8011003a1414009401d8016005c042864f06ce0784011807500120ff404f801c8047002c00b808503c200c4008802d0006008a016c00b002e02140f281e106ce1adc01c40118016005c04286b7005a01f400881e103ca0d9c01b80398092011401f403786ce193c03a800907fa007605481950135005e005805b002d004635b85050d6e01f40058085003a01e40f7801105fa0934048401d801607740f1801100ca0072018c00b0d6e07ac28440278d6e01c4039802391ea241435e890680430d9c05e4013815a174430a80308017002c35b82570592004c00080210a0a00e4040802301660284027402184c2029400586b710720174039401380f200ac00580070d6e084c00283f7023220c402f880a801700ac01b80070d6e09840528051004e0b140058073044a20640048323010e084c122803d0d261ab4431400b8d6e00dc015826100a2009c16282c904ae001c044800b00120c8c04380210426067c28280128017002c01b8261014a1adc02e8818804f0e1c0b780270d16207201bc06f00a6002c35b83b7006e017603e8095028d014e005805102b639b439182611cca00ac03c86b700e6089459185bd0cfa0b1401bc3af02b6014c05c400b800a1adc00580370a09002e026800b002e01640e7803900b9002e002800b006f0004109400b80de1adc27886b70072002c03e808f007d002e005800511ea002401b83a1012e084a01bc0050012004c109400b8072013473f807900e217ac166800b007e00dc059405380c219f41db8053102a207c36d807b1035018600388c900c2206440a86d5103902e635b8035017200e4027805d1c1e0bf421540618002018205cc079017201c405785eb012a062205cc84d00a61b5c42c40ad815a00c436b86cb143502b601889e90d7a279a055c23900d9017e055836500bd00de01b80ad00b9023e047804e80bf017c098408580be0212036c05f00d901a602f806880c7017c031405d80ba050a027c04f028502b60978142814309d40a1408f84da050a01cc039028500de01b814280b7016c0a1404d809a050a030c061030101fe73b807880f71b841d8407780aa055203ac00705b90026003800880e338d403c405d809a01d2027c04d00ed010e0218078807b01543f1402b800e08a2005c00504e1001e0058007012a0202003c30f000e005a005c07b02d5000e2e8800b054e1744056800280471adc03e84f1015e269a003c03d000e0284040800100f600ac01d8023011e017421980b91c36080403885c10b8a32ac001806f0d6e18cc27a4007800e013a03dc07b04261114002407b800e0592008c011121d004e009807a805701fc03d4015802a00aa056c01501590186030807a801700540054041802a0102021c015008502f600a8e328177005487540b9825601ea001c015000502be00a80ae816f251c03d40b58fb201ea059cb6f00f502c600a83888157005417040a98af201ea053c0150a95029600a890c8143208403d409f8a6a01ea04ec07b002a3aba04dcf2b00f5026671d807a812f354c03d4095912a01ea049cff700f5023e728807a811b1f9c03d408b9db201ea044cb3300f5021e3e1807a810b005405b4083814e01ea02bc05700f501f600a860280f300541314073802a1802038c2b100f501be00a828e80db005413e4069802a09da026c04d00f5018e00a827a80b702a403d4059814201ea02ac19700f5007600e805511661b5c44940558d7a1b2c448404b879a012c36786c30dba27ba025c04b0d961b5c50e404b93d61af44f64049916e0194433403f851a0056040803f02d601ec00a889505e5011e12284c3040900fe26c807a8077423403d403588821b3401a86d70d9e279201ac6cd13ce1b7450b403188ba2422012c07b165615e2011cfdb00f5008603d8055034e028200ec8a9114e1afc446400d800205ec006800f014a01ea007c07b000200340d5800f003a02dc3f3804e803b017c00bc0050425003e03d800d000206ac75780831d360b4444a8017003a142c6de8a61001e02d200ec07b0562000401085f50cc23cac7a985b1016e00e42e385871f79005e03d8001001a06ac7578083112a32bc1ff8159003a0abc1588e9b05a2005c553850b0bea1c0417f86f9082a0d6c018818116ee00f407c401d875a3bba00bc07b0002020c0068895195e0ffc0d581591d5e0abc26e83c70b8617146de85910b321094214852d1c7204dc257400d80f6005c02c8015009e01ec00b805500b2000400680831afa186c156801f0bee1b1c03d81ab02b23a6c168825f00d22de200bc07b0b5e0ab40404013832e07c2000c07b01023bf40a1800100b2051a000c0171c863de487b82af218200047bd803d003a39fc5e680130046079c0f581e301ee11f4012828d006a018c16282df0d160bac46b84b711a100d632a80bc804b03dc3d2831b0caa0a3c05e402380262f34000803d1cfe068c00b8f7b003a390c7bc90f7055e4304274812300461e940f08179058a0a3c34584af08fa3f3a011c03d055e10ac2738e3909ca1714012811308f6) (q (ReplayFast.packedGroup 5 0x14410980030016000412380410101000e109800100060954008801302d6111c026805b00b1004e04c808d052a01fc02d401180560004122818300aa1ec4102400b80a2002c00b805b0002004433e802904c2010c05181b88023002c008801306c6005c02d81d9002a01a402b82390105005600b800b0026076402d801106c6005403680ab00ae020a00ac019002a005c005801303c207ac00d8827001200f400e856901da01da00ec01307da004412580308037005c009801507fa002c0f081eb03b2000400883630d6e19448738733003e187400480a90b86159a00cc0170022096c00a858f0b0e00ec00c801b00a100663278017002600541fe800b03c207ac00883630b8e009c00480bb013e009200ac6b7002e002c003801303c207ac0ec805b00220d8c05882d305d201d4034806d07ba209c296808305ea01bc7ca4013802e007435b801900fa004c008800b0002016c00f80150012008200ec6b7003201f403c803707ee0044005803306d6383c42482131cc6018c02d40198d6e014403c803707ee004c008801900e6163c04a8213003600b4025401b8016016c01480010d6e00e200cc6b700f200dc1fb8011001600d41b58e0f0b0e084c000805b007e398c21580690036006411c808b003a17240118093004d00fe008836b0d6e212201cc01f04c20024023816b048a1084232824f037100d601c80348063174401840398d6e00b2018c03100f100de03c8011049600dc018c051006200aa01bc0790bd60982018c77f1ecd00b628580010a09004e009800700f20b141f9807502fe23c433f8260802700b44648012805b000400b40138026005a011c33904721724359401586d63934036860906721ac2009c0110d6e000402a80151c4a012c8248012802b01d4162801500a2002c02d807907e6001c008824b0d6e39b43918e710f021b9416182cb015e17ac2ef86cd0da6161c7078af3139e246c47889e313c20e7c10d864d046a1eac318851f060e224417c87b6802b01e416283f300ea001c00888eb12760c7c17a884e8023002c35b8011002e000402d80810a0a005402e8034803f01540008175003d0056005801700021adc2788505002207640f08023000601f400a88dd00ea002400fc03d003d008e04080950016005c0a3805a803f389435686b102a2007c05a40158016005c35b807d0022008c0f181eb0029008e00b8011001600d40f08566804300540f18034803b056c05b80088023002c35b8011003a0764010401d8016004400b805b03aa076c0e880550012007403288bf1179007643888690dae21aa008c081003a1adc0088023052a3894005801700b6) (ReplayFast.packedGroup 1 0x40da8005010a00040028007036a020408f802f000600340078009100d000e00081b5000e001401780668003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23965 : (runProg 6 (evenMask 217) (s23965,get4 s23965 0) p23965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h36 h38 h44 h46 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4271,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z878 u85 85),Z5833,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1641,(R (R Z7035 u70 70) u118 118),Z1641,Z1641⟩,(R (R Z2909 u104 104) u118 118)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4959 u22 22),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1063 u22 22),Z6178,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u98 Z2152 98),(R (R (R Z7326 u46 46) u85 85) u110 110),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R Z3181 u46 46)⟩,⟨⟨(R u27 Z518 27),Z5184,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6572 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2455,(R Z7600 u85 85),Z2455,Z2455⟩,Z3312⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z5423 u22 22),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R Z1495 u85 85),(R Z6859 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2677,(R (R (R Z7803 u46 46) u104 104) u110 110),Z2677,Z2677⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4770 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z5958,Z925,Z925⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7124,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z5033,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1164,(R (R Z6270 u46 46) u110 110),Z1164,Z1164⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z7376 u104 104),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z3245⟩,⟨⟨Z586,(R Z5313 u22 22),Z586,Z586⟩,⟨Z1355,(R (R (R Z6608 u46 46) u104 104) u110 110),Z1355,Z1355⟩,⟨(R Z2565 u34 34),(R (R Z7631 u85 85) u118 118),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3376⟩,⟨⟨Z758,(R Z5484 u22 22),Z758,Z758⟩,⟨Z1528,(R Z6916 u70 70),Z1528,Z1528⟩,⟨(R u37 Z2716 37),(R (R (R Z7834 u46 46) u110 110) u118 118),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3694⟩⟩,⟨⟨⟨Z88,(R Z4815 u8 8),Z88,Z88⟩,⟨(R u91 Z977 91),(R Z6030 u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 Z1825 36),Z7165,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z437 65),Z5082,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1219,(R Z6370 u104 104),Z1219,Z1219⟩,⟨(R u44 Z2246 44),Z7457,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3269⟩,⟨⟨Z622,Z5345,Z622,Z622⟩,⟨(R u91 Z1391 91),(R (R Z6666 u46 46) u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2626,Z7680,Z2626,Z2626⟩,Z3465⟩,⟨⟨Z793,Z5591,Z793,Z793⟩,⟨Z1551,(R (R (R Z6968 u70 70) u85 85) u118 118),Z1551,Z1551⟩,Z2839,Z3814⟩⟩,⟨⟨⟨Z149,(R Z4899 u8 8),Z149,Z149⟩,⟨Z1025,(R (R Z6090 u70 70) u118 118),Z1025,Z1025⟩,⟨(R u37 Z1961 37),(R (R Z7242 u46 46) u110 110),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3096⟩,⟨⟨Z489,Z5120,Z489,Z489⟩,⟨Z1240,(R Z6442 u85 85),Z1240,Z1240⟩,⟨Z2427,(R Z7531 u104 104),Z2427,Z2427⟩,Z3291⟩,⟨⟨Z674,Z5390,Z674,Z674⟩,⟨(R u91 Z1424 91),(R Z6798 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u36 Z2653 36),(R Z7771 u104 104),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3546⟩,⟨⟨Z817,Z5741,Z817,Z817⟩,⟨(R u91 Z1591 91),(R (R (R (R Z7010 u46 46) u70 70) u104 104) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2869,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4735 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z906 u22 22),Z5850,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1646,(R Z7050 u118 118),Z1646,Z1646⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4975,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1132,(R (R Z6210 u46 46) u110 110),Z1132,Z1132⟩,⟨(R u44 Z2175 44),Z7344,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z3206 u118 118)⟩,⟨⟨(R u91 Z548 91),Z5190,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1324,(R (R Z6580 u46 46) u110 110),Z1324,Z1324⟩,⟨(R (R Z2485 u104 104) u110 110),(R (R Z7607 u85 85) u104 104),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3316⟩,⟨⟨Z729,(R Z5443 u22 22),Z729,Z729⟩,⟨Z1501,(R (R Z6870 u46 46) u110 110),Z1501,Z1501⟩,⟨Z2684,(R (R (R Z7807 u46 46) u104 104) u110 110),Z2684,Z2684⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4785 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z5974,Z932,Z932⟩,⟨(R u102 (R u98 Z1757 98) 102),Z7141,(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,(R u57 Z2947 57)⟩,⟨⟨Z384,Z5041,Z384,Z384⟩,⟨Z1182,Z6314,Z1182,Z1182⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z7387 u46 46) u110 110),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3252⟩,⟨⟨Z602,(R Z5318 u22 22),Z602,Z602⟩,⟨(R u27 Z1377 27),(R (R Z6617 u104 104) u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u98 Z2581 98),(R (R Z7654 u46 46) u110 110),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3384⟩,⟨⟨Z764,(R Z5491 u22 22),Z764,Z764⟩,⟨Z1534,(R Z6928 u70 70),Z1534,Z1534⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7838 u46 46) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4824 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z985,(R (R Z6052 u70 70) u85 85),Z985,Z985⟩,⟨(R u44 (R u36 Z1835 36) 44),Z7179,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z455,Z5086,Z455,Z455⟩,⟨(R (R Z1225 u8 8) u22 22),Z6388,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2382,(R (R Z7465 u104 104) u118 118),Z2382,Z2382⟩,Z3273⟩,⟨⟨Z640,Z5352,Z640,Z640⟩,⟨(R u27 Z1395 27),Z6694,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2633,(R (R Z7699 u46 46) u110 110),Z2633,Z2633⟩,Z3491⟩,⟨⟨(R Z801 u8 8),Z5648,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1559 27),(R (R (R Z6976 u46 46) u70 70) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2855 u103 103) u117 117),Z3820⟩⟩,⟨⟨⟨Z172,Z4910,Z172,Z172⟩,⟨Z1029,Z6102,Z1029,Z1029⟩,⟨(R u37 Z1971 37),(R (R (R Z7266 u46 46) u104 104) u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3102 u108 108)⟩,⟨⟨Z497,Z5136,Z497,Z497⟩,⟨Z1244,(R (R Z6470 u46 46) u110 110),Z1244,Z1244⟩,⟨(R Z2433 u103 103),(R Z7541 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3296⟩,⟨⟨Z682,Z5402,Z682,Z682⟩,⟨(R u91 Z1428 91),(R Z6821 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u36 Z2657 36),(R Z7775 u104 104),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3569⟩,⟨⟨Z822,Z5749,Z822,Z822⟩,⟨(R u91 Z1598 91),(R (R Z7014 u70 70) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2873,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4753 u8 8) u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z5854,Z913,Z913⟩,⟨Z1651,(R (R (R Z7101 u46 46) u85 85) u110 110),Z1651,Z1651⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z321 u8 8),Z5010,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z6226,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R Z2219 u108 108),Z7365,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3211⟩,⟨⟨(R u91 Z557 91),(R Z5211 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1330,Z6588,Z1330,Z1330⟩,⟨(R u121 Z2516 121),(R (R (R Z7618 u46 46) u85 85) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3326⟩,⟨⟨Z749,(R Z5460 u22 22),Z749,Z749⟩,⟨Z1507,(R Z6892 u70 70),Z1507,Z1507⟩,⟨(R Z2694 u100 100),(R Z7811 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4802 u8 8) u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),Z5994,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,(R Z7150 u104 104),Z1791,Z1791⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z400 u70 70),Z5053,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1194,(R Z6338 u118 118),Z1194,Z1194⟩,⟨(R u44 Z2236 44),(R (R Z7415 u85 85) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3260⟩,⟨⟨Z612,(R Z5324 u22 22),Z612,Z612⟩,⟨(R u91 Z1381 91),(R Z6624 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2589 u118 118),(R Z7663 u104 104),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3433⟩,⟨⟨Z771,(R Z5503 u22 22),Z771,Z771⟩,⟨Z1541,(R Z6942 u70 70),Z1541,Z1541⟩,⟨Z2814,(R (R Z7842 u46 46) u110 110),Z2814,Z2814⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4878 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R Z6066 u70 70),Z1004,Z1004⟩,⟨(R u36 (R Z1841 u34 34) 36),(R Z7207 u104 104),(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z478,(R Z5093 u22 22),Z478,Z478⟩,⟨Z1231,(R Z6406 u85 85),Z1231,Z1231⟩,⟨Z2398,(R (R Z7477 u46 46) u110 110),Z2398,Z2398⟩,Z3277⟩,⟨⟨(R Z665 u69 69),Z5365,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1399 27),(R (R Z6723 u70 70) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2642,(R Z7707 u104 104),Z2642,Z2642⟩,Z3510⟩,⟨⟨Z805,Z5691,Z805,Z805⟩,⟨(R u27 Z1566 27),(R Z6988 u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2859,Z3830⟩⟩,⟨⟨⟨Z184,Z4919,Z184,Z184⟩,⟨Z1033,Z6134,Z1033,Z1033⟩,⟨(R u36 Z2016 36),(R (R (R Z7280 u46 46) u110 110) u118 118),(R u36 Z2016 36),(R u36 Z2016 36)⟩,(R u57 Z3112 57)⟩,⟨⟨Z501,Z5146,Z501,Z501⟩,⟨Z1252,Z6498,Z1252,Z1252⟩,⟨(R u44 Z2441 44),(R (R (R Z7554 u46 46) u110 110) u118 118),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3301⟩,⟨⟨(R Z694 u46 46),Z5408,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1447,(R Z6848 u104 104),Z1447,Z1447⟩,⟨(R u36 Z2663 36),(R (R Z7785 u46 46) u110 110),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3577⟩,⟨⟨Z827,Z5789,Z827,Z827⟩,⟨Z1620,(R (R (R (R Z7024 u46 46) u70 70) u110 110) u118 118),Z1620,Z1620⟩,Z2878,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4764 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z5870,Z920,Z920⟩,⟨Z1655,(R (R Z7112 u46 46) u110 110),Z1655,Z1655⟩,(R u121 Z2939 121)⟩,⟨⟨Z326,Z5025,Z326,Z326⟩,⟨Z1151,Z6258,Z1151,Z1151⟩,⟨(R u44 Z2224 44),(R Z7372 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3234⟩,⟨⟨Z576,(R Z5221 u22 22),Z576,Z576⟩,⟨Z1347,Z6598,Z1347,Z1347⟩,⟨Z2541,(R (R (R Z7622 u46 46) u85 85) u110 110),Z2541,Z2541⟩,Z3353⟩,⟨⟨Z753,(R Z5473 u22 22),Z753,Z753⟩,⟨Z1516,(R Z6900 u70 70),Z1516,Z1516⟩,⟨(R Z2698 u100 100),(R (R Z7815 u104 104) u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3670⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4809 u8 8) u22 22),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z967 91),Z6016,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z7160 u46 46) u110 110) u118 118),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,(R u121 Z2975 121)⟩,⟨⟨Z406,Z5075,Z406,Z406⟩,⟨Z1201,Z6354,Z1201,Z1201⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z7438 u46 46) u110 110),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3265⟩,⟨⟨(R Z616 u108 108),Z5329,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1387 91),(R (R Z6658 u46 46) u110 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2616,(R (R (R Z7675 u46 46) u110 110) u118 118),Z2616,Z2616⟩,Z3446⟩,⟨⟨Z780,(R Z5507 u22 22),Z780,Z780⟩,⟨Z1547,(R (R Z6962 u70 70) u85 85),Z1547,Z1547⟩,⟨Z2830,(R Z7852 u118 118),Z2830,Z2830⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4885 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,(R (R (R Z6078 u46 46) u70 70) u110 110),Z1018,Z1018⟩,⟨(R u37 Z1885 37),(R (R (R Z7221 u46 46) u85 85) u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u44 Z3069 44)⟩,⟨⟨Z483,(R Z5100 u22 22),Z483,Z483⟩,⟨Z1235,(R (R (R Z6426 u46 46) u85 85) u110 110),Z1235,Z1235⟩,⟨Z2406,Z7503,Z2406,Z2406⟩,Z3281⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5372,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1403 27),Z6746,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2647,(R (R Z7721 u46 46) u110 110),Z2647,Z2647⟩,Z3524⟩,⟨⟨Z811,Z5734,Z811,Z811⟩,⟨(R u91 Z1584 91),(R Z7005 u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2863,Z3859⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4954 u22 22),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1037,(R (R Z6146 u46 46) u110 110),Z1037,Z1037⟩,⟨(R u121 Z2100 121),Z7298,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3144 121)⟩,⟨⟨Z509,Z5176,Z509,Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6526,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2445,(R Z7574 u85 85),Z2445,Z2445⟩,Z3308⟩,⟨⟨Z709,Z5415,Z709,Z709⟩,⟨Z1476,Z6854,Z1476,Z1476⟩,⟨(R u36 Z2667 36),Z7789,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3593⟩,⟨⟨(R u1 Z840 1),Z5811,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1628,(R (R Z7031 u70 70) u118 118),Z1628,Z1628⟩,Z2894,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4301,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,Z5847,Z883,Z883⟩,⟨Z1642,(R Z7036 u70 70),Z1642,Z1642⟩,(R (R Z2911 u104 104) u118 118)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4962 u22 22),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1065 u22 22),(R Z6182 u85 85),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u98 Z2163 98),(R (R Z7329 u85 85) u118 118),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3188⟩,⟨⟨(R u91 Z541 91),Z5187,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6577 u46 46) u110 110),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2471,(R Z7601 u85 85),Z2471,Z2471⟩,Z3313⟩,⟨⟨Z724,(R Z5431 u22 22),Z724,Z724⟩,⟨Z1496,(R (R Z6860 u104 104) u118 118),Z1496,Z1496⟩,⟨Z2678,(R (R (R Z7804 u46 46) u104 104) u110 110),Z2678,Z2678⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4776 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5962,Z926,Z926⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7137 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z5038,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1174,(R (R Z6272 u46 46) u110 110),Z1174,Z1174⟩,⟨(R u44 Z2229 44),(R (R Z7384 u46 46) u110 110),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3246⟩,⟨⟨Z592,(R Z5314 u22 22),Z592,Z592⟩,⟨Z1356,(R Z6612 u104 104),Z1356,Z1356⟩,⟨(R u98 Z2570 98),(R Z7632 u85 85),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3378⟩,⟨⟨Z759,(R Z5485 u22 22),Z759,Z759⟩,⟨Z1529,(R Z6923 u70 70),Z1529,Z1529⟩,⟨(R Z2774 u38 38),(R (R Z7835 u46 46) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4819 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z979 91),(R Z6042 u70 70),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z7167 u118 118),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z441 65),Z5083,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z6372 u104 104),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u37 Z2291 37),(R Z7458 u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3270⟩,⟨⟨Z628,Z5349,Z628,Z628⟩,⟨(R u91 Z1392 91),(R (R Z6667 u46 46) u110 110),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2627,(R Z7682 u118 118),Z2627,Z2627⟩,Z3467⟩,⟨⟨Z796,Z5601,Z796,Z796⟩,⟨Z1552,(R (R Z6970 u70 70) u85 85),Z1552,Z1552⟩,Z2841,Z3816⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4900 u8 8),(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z1026,(R (R Z6092 u70 70) u118 118),Z1026,Z1026⟩,⟨(R u37 Z1962 37),(R Z7257 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z3099 u108 108)⟩,⟨⟨Z492,Z5125,Z492,Z492⟩,⟨Z1241,(R Z6446 u85 85),Z1241,Z1241⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z7533 u46 46) u110 110),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3292⟩,⟨⟨Z676,Z5394,Z676,Z676⟩,⟨(R u91 Z1425 91),(R (R Z6800 u46 46) u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2654,(R Z7772 u104 104),Z2654,Z2654⟩,Z3550⟩,⟨⟨Z818,Z5745,Z818,Z818⟩,⟨(R u91 Z1592 91),(R (R Z7011 u70 70) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2870,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4736 u8 8) u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z908 u22 22),Z5851,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1647,(R (R Z7062 u46 46) u110 110),Z1647,Z1647⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4987,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R (R Z1143 u85 85) u118 118),Z6218,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2207,(R (R Z7347 u46 46) u110 110),Z2207,Z2207⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨(R u91 Z550 91),Z5191,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1327,Z6582,Z1327,Z1327⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R Z7608 u85 85) u104 104),(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,Z3317⟩,⟨⟨Z733,(R Z5452 u22 22),Z733,Z733⟩,⟨Z1503,(R (R (R Z6871 u46 46) u110 110) u118 118),Z1503,Z1503⟩,⟨Z2686,(R Z7808 u104 104),Z2686,Z2686⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4795 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z933,(R Z5978 u85 85),Z933,Z933⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R (R Z7146 u46 46) u104 104) u110 110),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u57 Z2950 57)⟩,⟨⟨Z385,Z5043,Z385,Z385⟩,⟨Z1183,Z6316,Z1183,Z1183⟩,⟨(R u44 Z2233 44),(R Z7403 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3257⟩,⟨⟨Z603,(R Z5319 u22 22),Z603,Z603⟩,⟨(R u91 Z1378 91),(R (R Z6619 u104 104) u118 118),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2582,(R Z7657 u118 118),Z2582,Z2582⟩,Z3388⟩,⟨⟨Z765,(R Z5492 u22 22),Z765,Z765⟩,⟨Z1535,(R Z6937 u70 70),Z1535,Z1535⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7839 u46 46) u110 110),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4825 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,(R Z6054 u70 70),Z989,Z989⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z7182 u46 46) u110 110),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z459,(R Z5089 u22 22),Z459,Z459⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z6390 u118 118),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2388,(R (R Z7474 u46 46) u110 110),Z2388,Z2388⟩,Z3274⟩,⟨⟨Z642,Z5360,Z642,Z642⟩,⟨(R u27 Z1396 27),Z6696,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2636,Z7700,Z2636,Z2636⟩,Z3495⟩,⟨⟨(R Z802 u8 8),Z5650,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1560 27),(R Z6978 u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2856 u103 103) u117 117),Z3823⟩⟩,⟨⟨⟨Z173,Z4914,Z173,Z173⟩,⟨Z1030,Z6110,Z1030,Z1030⟩,⟨(R u37 Z1972 37),(R Z7268 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3103 u108 108)⟩,⟨⟨Z498,Z5141,Z498,Z498⟩,⟨Z1246,(R (R Z6472 u46 46) u110 110),Z1246,Z1246⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z7542 u104 104),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3297⟩,⟨⟨Z683,Z5403,Z683,Z683⟩,⟨(R u91 Z1429 91),(R (R Z6823 u46 46) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2658,(R (R Z7782 u46 46) u110 110),Z2658,Z2658⟩,Z3570⟩,⟨⟨Z823,Z5750,Z823,Z823⟩,⟨Z1603,(R (R Z7015 u70 70) u104 104),Z1603,Z1603⟩,Z2874,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4754 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z914,Z5857,Z914,Z914⟩,⟨Z1652,(R Z7103 u85 85),Z1652,Z1652⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z322 u8 8),Z5011,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1147 u70 70) u118 118),Z6238,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R Z2220 u108 108),Z7366,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3219⟩,⟨⟨(R u91 Z558 91),(R Z5214 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1344,(R Z6590 u118 118),Z1344,Z1344⟩,⟨(R u121 Z2523 121),(R (R (R Z7619 u46 46) u85 85) u110 110),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3337⟩,⟨⟨Z750,(R Z5461 u22 22),Z750,Z750⟩,⟨Z1510,(R (R Z6893 u70 70) u104 104),Z1510,Z1510⟩,⟨Z2695,(R (R Z7812 u104 104) u118 118),Z2695,Z2695⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4805 u8 8) u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z945 27),(R Z5998 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1811,(R Z7151 u104 104),Z1811,Z1811⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5056,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1195 u85 85),Z6342,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R (R Z7417 u46 46) u85 85) u110 110),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,Z3262⟩,⟨⟨(R Z613 u108 108),(R Z5326 u22 22),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1383 91),(R Z6625 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2594,(R (R Z7664 u104 104) u118 118),Z2594,Z2594⟩,Z3437⟩,⟨⟨Z775,(R Z5504 u22 22),Z775,Z775⟩,⟨Z1543,(R (R Z6951 u70 70) u104 104),Z1543,Z1543⟩,⟨Z2824,(R Z7843 u118 118),Z2824,Z2824⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4879 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R Z6068 u70 70),Z1005,Z1005⟩,⟨(R u37 Z1879 37),(R (R Z7209 u46 46) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z480,(R Z5095 u22 22),Z480,Z480⟩,⟨Z1232,(R Z6414 u85 85),Z1232,Z1232⟩,⟨Z2401,(R (R Z7478 u46 46) u110 110),Z2401,Z2401⟩,Z3278⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5366,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1400 27),(R (R (R Z6725 u46 46) u70 70) u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2644,(R (R Z7718 u46 46) u110 110),Z2644,Z2644⟩,Z3517⟩,⟨⟨Z806,Z5705,Z806,Z806⟩,⟨(R u27 Z1571 27),(R (R Z7001 u70 70) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2860,Z3833⟩⟩,⟨⟨⟨Z188,Z4920,Z188,Z188⟩,⟨Z1034,Z6136,Z1034,Z1034⟩,⟨(R u36 Z2028 36),(R (R Z7281 u46 46) u110 110),(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R u57 Z3118 57)⟩,⟨⟨Z506,Z5165,Z506,Z506⟩,⟨Z1253,(R (R Z6510 u46 46) u110 110),Z1253,Z1253⟩,⟨(R u44 Z2442 44),(R (R Z7555 u46 46) u110 110),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3304⟩,⟨⟨Z698,Z5409,Z698,Z698⟩,⟨Z1455,(R (R Z6850 u46 46) u110 110),Z1455,Z1455⟩,⟨(R u36 Z2664 36),(R (R Z7786 u46 46) u110 110),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3579⟩,⟨⟨Z829,Z5793,Z829,Z829⟩,⟨Z1621,(R (R (R Z7025 u46 46) u70 70) u110 110),Z1621,Z1621⟩,Z2879,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4765 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z5871,Z921,Z921⟩,⟨Z1656,Z7114,Z1656,Z1656⟩,(R u121 Z2940 121)⟩,⟨⟨Z331,Z5026,Z331,Z331⟩,⟨Z1152,Z6260,Z1152,Z1152⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z7373 u104 104),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,Z3237⟩,⟨⟨(R u44 Z578 44),Z5266,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1350,(R (R (R Z6605 u46 46) u104 104) u110 110),Z1350,Z1350⟩,⟨Z2554,(R Z7623 u85 85),Z2554,Z2554⟩,Z3372⟩,⟨⟨Z754,(R Z5474 u22 22),Z754,Z754⟩,⟨Z1519,(R Z6908 u70 70),Z1519,Z1519⟩,⟨(R Z2699 u100 100),(R (R Z7816 u104 104) u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4810 u8 8) u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z970 91),(R Z6018 u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7161 u46 46) u110 110),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z411 1),Z5076,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1206,Z6358,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z7453 u104 104),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3266⟩,⟨⟨(R Z617 u108 108),Z5338,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1388 91),(R (R (R Z6662 u46 46) u110 110) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2618,(R (R Z7676 u46 46) u110 110),Z2618,Z2618⟩,Z3447⟩,⟨⟨Z781,(R Z5508 u22 22),Z781,Z781⟩,⟨Z1548,(R (R (R Z6963 u70 70) u85 85) u104 104),Z1548,Z1548⟩,Z2831,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4886 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1019,(R (R (R Z6080 u46 46) u70 70) u110 110),Z1019,Z1019⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7223 u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z3074⟩,⟨⟨Z485,(R Z5101 u22 22),Z485,Z485⟩,⟨Z1236,(R Z6434 u85 85),Z1236,Z1236⟩,⟨Z2407,(R Z7504 u104 104),Z2407,Z2407⟩,Z3282⟩,⟨⟨Z671,Z5382,Z671,Z671⟩,⟨(R u91 Z1421 91),(R (R Z6758 u46 46) u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u36 Z2650 36),(R (R Z7722 u46 46) u110 110),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3525⟩,⟨⟨Z812,Z5735,Z812,Z812⟩,⟨(R u91 Z1585 91),(R (R Z7006 u70 70) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2865,Z3860⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4955 u22 22),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1038,Z6154,Z1038,Z1038⟩,⟨(R u121 Z2106 121),(R (R Z7301 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z510,Z5177,Z510,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6569 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2452 44),(R (R (R Z7582 u46 46) u85 85) u110 110),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3309⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5416,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1483,Z6855,Z1483,Z1483⟩,⟨Z2669,Z7792,Z2669,Z2669⟩,Z3595⟩,⟨⟨(R u65 Z859 65),Z5819,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1629,(R Z7032 u70 70),Z1629,Z1629⟩,Z2903,(R Z4047 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4303,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z5848,Z898,Z898⟩,⟨Z1644,(R (R Z7047 u46 46) u110 110),Z1644,Z1644⟩,(R u57 Z2929 57)⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R Z4963 u22 22),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1066 u22 22),Z6198,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R (R Z2166 u108 108) u110 110),(R Z7335 u104 104),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,Z3197⟩,⟨⟨(R u91 Z544 91),Z5188,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,(R (R Z6578 u46 46) u110 110),Z1307,Z1307⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R Z7604 u85 85),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3314⟩,⟨⟨Z726,(R Z5432 u22 22),Z726,Z726⟩,⟨(R Z1499 u85 85),(R Z6862 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2680,(R (R (R (R Z7805 u46 46) u104 104) u110 110) u118 118),Z2680,Z2680⟩,Z3614⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4777 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z930,Z5966,Z930,Z930⟩,⟨(R u102 (R u98 Z1755 98) 102),(R (R Z7139 u46 46) u110 110),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z5039,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1180,Z6294,Z1180,Z1180⟩,⟨(R u44 Z2230 44),(R (R (R Z7385 u46 46) u110 110) u118 118),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3247⟩,⟨⟨Z593,(R Z5315 u22 22),Z593,Z593⟩,⟨Z1357,(R Z6614 u104 104),Z1357,Z1357⟩,⟨Z2571,(R (R Z7637 u46 46) u110 110),Z2571,Z2571⟩,Z3380⟩,⟨⟨Z760,(R Z5487 u22 22),Z760,Z760⟩,⟨Z1531,(R (R Z6924 u70 70) u104 104),Z1531,Z1531⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7836 u46 46) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4822 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),(R Z6046 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z7170 u118 118),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z443 65),Z5084,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1223 u22 22),(R (R Z6378 u46 46) u110 110),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u37 Z2294 37),(R (R (R Z7462 u46 46) u104 104) u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3271⟩,⟨⟨Z631,Z5350,Z631,Z631⟩,⟨(R u91 Z1393 91),(R (R Z6670 u46 46) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2630,Z7683,Z2630,Z2630⟩,Z3470⟩,⟨⟨(R Z798 u8 8),Z5636,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1554 27),(R Z6973 u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2850,Z3817⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4902 u8 8),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1027,(R Z6094 u70 70),Z1027,Z1027⟩,⟨(R u37 Z1969 37),(R (R Z7259 u46 46) u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3100⟩,⟨⟨Z495,Z5127,Z495,Z495⟩,⟨Z1242,Z6458,Z1242,Z1242⟩,⟨(R (R Z2430 u103 103) u109 109),Z7535,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3293⟩,⟨⟨Z677,Z5400,Z677,Z677⟩,⟨(R u91 Z1426 91),(R (R Z6810 u85 85) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u36 Z2655 36),(R (R Z7773 u104 104) u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3564⟩,⟨⟨Z820,Z5747,Z820,Z820⟩,⟨(R u91 Z1596 91),(R (R Z7012 u70 70) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2871,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4744 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z910,Z5852,Z910,Z910⟩,⟨Z1648,(R (R Z7076 u46 46) u110 110),Z1648,Z1648⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5005,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z6222 u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z2214,(R Z7362 u104 104),Z2214,Z2214⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R u91 Z554 91),Z5192,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1328,Z6584,Z1328,Z1328⟩,⟨(R u57 Z2490 57),(R (R (R Z7609 u85 85) u104 104) u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3321⟩,⟨⟨Z739,(R Z5456 u22 22),Z739,Z739⟩,⟨Z1504,(R (R Z6872 u46 46) u110 110),Z1504,Z1504⟩,⟨Z2688,(R (R Z7809 u104 104) u118 118),Z2688,Z2688⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4799 u8 8) u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,Z5982,Z934,Z934⟩,⟨Z1765,(R Z7148 u104 104),Z1765,Z1765⟩,(R u57 Z2951 57)⟩,⟨⟨Z387,Z5051,Z387,Z387⟩,⟨Z1184,(R Z6318 u104 104),Z1184,Z1184⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z7405 u46 46) u110 110),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,Z3258⟩,⟨⟨Z605,(R Z5321 u22 22),Z605,Z605⟩,⟨(R u91 Z1379 91),(R (R Z6620 u104 104) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u98 Z2583 98),(R (R (R Z7661 u46 46) u104 104) u110 110),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3390⟩,⟨⟨Z768,(R Z5493 u22 22),Z768,Z768⟩,⟨Z1536,(R (R Z6938 u70 70) u104 104),Z1536,Z1536⟩,⟨Z2806,(R (R (R Z7840 u46 46) u110 110) u118 118),Z2806,Z2806⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4855 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1001,(R Z6056 u70 70),Z1001,Z1001⟩,⟨(R u36 Z1837 36),Z7193,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z471,(R Z5090 u22 22),Z471,Z471⟩,⟨Z1228,Z6394,Z1228,Z1228⟩,⟨Z2389,(R (R Z7475 u46 46) u110 110),Z2389,Z2389⟩,Z3275⟩,⟨⟨Z643,Z5361,Z643,Z643⟩,⟨(R u27 Z1397 27),(R Z6702 u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2639,(R Z7702 u118 118),Z2639,Z2639⟩,Z3496⟩,⟨⟨(R Z803 u8 8),Z5656,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1564 27),(R Z6983 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2857 u103 103),Z3824⟩⟩,⟨⟨⟨Z175,Z4917,Z175,Z175⟩,⟨Z1031,Z6114,Z1031,Z1031⟩,⟨(R u37 Z1973 37),(R Z7270 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3105⟩,⟨⟨Z499,Z5144,Z499,Z499⟩,⟨Z1249,Z6478,Z1249,Z1249⟩,⟨Z2435,(R (R Z7552 u46 46) u110 110),Z2435,Z2435⟩,Z3298⟩,⟨⟨Z685,Z5404,Z685,Z685⟩,⟨(R u91 Z1430 91),(R Z6831 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u36 Z2659 36),(R (R Z7783 u46 46) u110 110),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3572⟩,⟨⟨Z824,Z5751,Z824,Z824⟩,⟨Z1606,(R (R (R Z7022 u46 46) u70 70) u110 110),Z1606,Z1606⟩,Z2875,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4757 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,Z5863,Z916,Z916⟩,⟨Z1653,(R (R Z7104 u85 85) u118 118),Z1653,Z1653⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z323 u8 8),Z5021,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,(R Z6242 u85 85),Z1148,Z1148⟩,⟨(R Z2221 u108 108),(R Z7367 u118 118),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3232⟩,⟨⟨Z560,(R Z5215 u22 22),Z560,Z560⟩,⟨Z1345,Z6594,Z1345,Z1345⟩,⟨(R u121 Z2529 121),(R (R (R (R Z7620 u46 46) u85 85) u110 110) u118 118),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3339⟩,⟨⟨Z751,(R Z5462 u22 22),Z751,Z751⟩,⟨Z1512,(R (R (R Z6895 u46 46) u70 70) u110 110),Z1512,Z1512⟩,⟨(R Z2696 u100 100),(R Z7813 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4806 u8 8) u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z954 27),(R (R Z6006 u46 46) u110 110),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R Z7158 u46 46) u110 110),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z5058 u22 22),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R Z1196 u85 85),Z6346,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z7428 u46 46) u110 110),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,Z3263⟩,⟨⟨(R Z614 u108 108),Z5327,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1384 91),(R Z6626 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2600,(R (R Z7673 u46 46) u110 110),Z2600,Z2600⟩,Z3441⟩,⟨⟨Z777,(R Z5505 u22 22),Z777,Z777⟩,⟨Z1544,(R (R Z6956 u70 70) u118 118),Z1544,Z1544⟩,⟨Z2827,(R Z7849 u118 118),Z2827,Z2827⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4882 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,(R (R Z6070 u70 70) u104 104),Z1008,Z1008⟩,⟨(R u37 Z1880 37),(R Z7218 u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z481,(R Z5098 u22 22),Z481,Z481⟩,⟨Z1233,(R Z6416 u85 85),Z1233,Z1233⟩,⟨Z2403,(R Z7483 u118 118),Z2403,Z2403⟩,Z3279⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5370,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1401 27),(R Z6727 u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2645,(R (R Z7719 u46 46) u110 110),Z2645,Z2645⟩,Z3519⟩,⟨⟨Z808,Z5725,Z808,Z808⟩,⟨(R u27 Z1572 27),(R (R (R Z7003 u46 46) u70 70) u110 110),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2861,Z3854⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4933,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1035,(R Z6138 u104 104),Z1035,Z1035⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7282 u46 46) u110 110),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨Z507,Z5174,Z507,Z507⟩,⟨Z1254,(R (R Z6512 u46 46) u110 110),Z1254,Z1254⟩,⟨Z2443,(R (R Z7570 u85 85) u104 104),Z2443,Z2443⟩,Z3305⟩,⟨⟨Z700,Z5412,Z700,Z700⟩,⟨Z1469,Z6851,Z1469,Z1469⟩,⟨Z2665,Z7787,Z2665,Z2665⟩,Z3589⟩,⟨⟨Z830,Z5798,Z830,Z830⟩,⟨Z1624,(R (R (R Z7026 u46 46) u70 70) u110 110),Z1624,Z1624⟩,Z2890,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4766 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z5872,Z922,Z922⟩,⟨Z1657,(R Z7120 u104 104),Z1657,Z1657⟩,(R u121 Z2941 121)⟩,⟨⟨Z334,Z5029,Z334,Z334⟩,⟨Z1158,(R Z6262 u104 104),Z1158,Z1158⟩,⟨(R u44 Z2226 44),(R (R Z7374 u104 104) u118 118),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3239⟩,⟨⟨(R u44 Z580 44),Z5307,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1351,(R (R (R Z6606 u46 46) u104 104) u110 110),Z1351,Z1351⟩,⟨Z2559,(R Z7628 u85 85),Z2559,Z2559⟩,Z3373⟩,⟨⟨Z755,(R Z5478 u22 22),Z755,Z755⟩,⟨(R Z1524 u22 22),(R (R Z6909 u70 70) u104 104),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u37 Z2703 37),(R Z7817 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3690⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4813 u8 8),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z971 91),Z6022,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z7162 u46 46) u110 110),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z417 1),Z5077,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1208,Z6366,Z1208,Z1208⟩,⟨(R u44 Z2242 44),(R (R Z7455 u46 46) u110 110),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3267⟩,⟨⟨Z618,Z5340,Z618,Z618⟩,⟨(R u91 Z1389 91),(R (R (R Z6664 u46 46) u110 110) u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2621,(R (R Z7677 u46 46) u110 110),Z2621,Z2621⟩,Z3456⟩,⟨⟨Z783,Z5568,Z783,Z783⟩,⟨Z1549,(R (R (R (R Z6965 u46 46) u70 70) u85 85) u110 110),Z1549,Z1549⟩,Z2832,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4888 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,(R Z6086 u70 70),Z1021,Z1021⟩,⟨(R u37 Z1959 37),(R Z7225 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3089⟩,⟨⟨Z486,Z5115,Z486,Z486⟩,⟨Z1237,(R Z6436 u85 85),Z1237,Z1237⟩,⟨Z2414,(R (R Z7506 u46 46) u110 110),Z2414,Z2414⟩,Z3283⟩,⟨⟨Z672,Z5383,Z672,Z672⟩,⟨(R u91 Z1422 91),(R (R Z6773 u46 46) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2651,Z7728,Z2651,Z2651⟩,Z3539⟩,⟨⟨Z814,Z5736,Z814,Z814⟩,⟨(R u91 Z1586 91),(R Z7007 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2867,Z3861⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z4957 u22 22),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1040,Z6162,Z1040,Z1040⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7314 u46 46) u110 110),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3158⟩,⟨⟨Z511,Z5180,Z511,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6570 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2453 44),(R (R Z7597 u85 85) u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3310⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5417,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1489,(R (R (R Z6857 u46 46) u104 104) u110 110),Z1489,Z1489⟩,⟨Z2674,(R Z7794 u118 118),Z2674,Z2674⟩,Z3596⟩,⟨⟨(R u65 Z866 65),Z5820,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1635,(R Z7033 u70 70),Z1635,Z1635⟩,(R (R Z2906 u104 104) u118 118),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4733 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z904 u22 22),Z5849,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1645,Z7049,Z1645,Z1645⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4964 u22 22),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1067 u22 22),(R Z6202 u104 104),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2170,(R (R Z7337 u46 46) u110 110),Z2170,Z2170⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨(R u91 Z546 91),Z5189,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1318,(R (R Z6579 u46 46) u110 110),Z1318,Z1318⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R (R Z7606 u46 46) u85 85) u104 104) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,Z3315⟩,⟨⟨Z728,(R Z5441 u22 22),Z728,Z728⟩,⟨Z1500,(R (R Z6869 u46 46) u110 110),Z1500,Z1500⟩,⟨Z2682,(R (R (R Z7806 u46 46) u104 104) u110 110),Z2682,Z2682⟩,Z3615⟩⟩,⟨⟨⟨Z35,(R Z4783 u8 8),Z35,Z35⟩,⟨Z931,Z5970,Z931,Z931⟩,⟨(R u102 (R u98 Z1756 98) 102),Z7140,(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,Z2946⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5040,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1181,(R Z6298 u85 85),Z1181,Z1181⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z7386 u46 46) u110 110),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z3251⟩,⟨⟨Z596,(R Z5316 u22 22),Z596,Z596⟩,⟨Z1358,(R Z6616 u104 104),Z1358,Z1358⟩,⟨(R u98 Z2577 98),(R Z7652 u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3382⟩,⟨⟨Z761,(R Z5490 u22 22),Z761,Z761⟩,⟨Z1532,(R (R (R Z6926 u46 46) u70 70) u110 110),Z1532,Z1532⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7837 u46 46) u110 110) u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4823 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z982 91),(R (R Z6050 u70 70) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1828 36),(R Z7171 u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z450 65),Z5085,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z6386,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u37 Z2296 37),(R Z7464 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3272⟩,⟨⟨Z639,Z5351,Z639,Z639⟩,⟨Z1394,(R Z6690 u118 118),Z1394,Z1394⟩,⟨Z2632,(R Z7685 u118 118),Z2632,Z2632⟩,Z3472⟩,⟨⟨(R Z799 u8 8),Z5647,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1558 27),(R (R Z6974 u70 70) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2853 u103 103) u117 117),Z3818⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4906 u22 22),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1028,(R Z6098 u70 70),Z1028,Z1028⟩,⟨(R u37 Z1970 37),Z7261,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z3101 u108 108)⟩,⟨⟨Z496,Z5131,Z496,Z496⟩,⟨Z1243,(R Z6462 u104 104),Z1243,Z1243⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R (R Z7540 u46 46) u104 104) u110 110),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3295⟩,⟨⟨Z679,Z5401,Z679,Z679⟩,⟨(R u91 Z1427 91),(R (R (R Z6812 u46 46) u85 85) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2656,(R Z7774 u104 104),Z2656,Z2656⟩,Z3566⟩,⟨⟨Z821,Z5748,Z821,Z821⟩,⟨(R u91 Z1597 91),(R (R (R Z7013 u70 70) u104 104) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2872,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4747 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z911,Z5853,Z911,Z911⟩,⟨Z1650,(R (R Z7089 u46 46) u110 110),Z1650,Z1650⟩,(R u121 Z2934 121)⟩,⟨⟨Z300,Z5008,Z300,Z300⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z6224 u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R Z2217 u108 108),(R (R Z7364 u46 46) u110 110),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨(R u91 Z555 91),Z5206,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1329,Z6586,Z1329,Z1329⟩,⟨Z2511,(R (R Z7610 u85 85) u104 104),Z2511,Z2511⟩,Z3325⟩,⟨⟨Z748,(R Z5457 u22 22),Z748,Z748⟩,⟨Z1506,Z6874,Z1506,Z1506⟩,⟨Z2691,(R Z7810 u104 104),Z2691,Z2691⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4800 u8 8) u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,Z5986,Z935,Z935⟩,⟨(R u36 Z1773 36),(R (R Z7149 u104 104) u118 118),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z2953 57)⟩,⟨⟨Z396,Z5052,Z396,Z396⟩,⟨Z1193,Z6334,Z1193,Z1193⟩,⟨(R u44 Z2235 44),(R Z7414 u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3259⟩,⟨⟨Z608,(R Z5323 u22 22),Z608,Z608⟩,⟨(R u91 Z1380 91),(R Z6622 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u98 Z2587 98),(R Z7662 u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3415⟩,⟨⟨Z770,(R Z5499 u22 22),Z770,Z770⟩,⟨Z1540,(R (R (R Z6940 u46 46) u70 70) u110 110),Z1540,Z1540⟩,⟨Z2808,(R (R (R Z7841 u46 46) u110 110) u118 118),Z2808,Z2808⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4876 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1002,(R Z6058 u70 70),Z1002,Z1002⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z7196 u46 46) u110 110),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z475,(R Z5091 u22 22),Z475,Z475⟩,⟨Z1230,(R Z6402 u85 85),Z1230,Z1230⟩,⟨Z2392,(R (R (R Z7476 u46 46) u110 110) u118 118),Z2392,Z2392⟩,Z3276⟩,⟨⟨Z644,Z5362,Z644,Z644⟩,⟨(R u27 Z1398 27),(R Z6706 u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2641,(R (R (R Z7706 u46 46) u104 104) u110 110),Z2641,Z2641⟩,Z3508⟩,⟨⟨Z804,Z5661,Z804,Z804⟩,⟨(R u27 Z1565 27),(R (R (R Z6986 u46 46) u70 70) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2858 u103 103) u117 117),Z3825⟩⟩,⟨⟨⟨Z181,Z4918,Z181,Z181⟩,⟨Z1032,(R Z6118 u85 85),Z1032,Z1032⟩,⟨(R u37 Z1974 37),(R (R Z7279 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z500,Z5145,Z500,Z500⟩,⟨Z1250,(R Z6484 u118 118),Z1250,Z1250⟩,⟨(R u44 Z2440 44),(R (R Z7553 u46 46) u110 110),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3299⟩,⟨⟨Z688,Z5405,Z688,Z688⟩,⟨Z1446,(R (R Z6833 u46 46) u110 110),Z1446,Z1446⟩,⟨(R u36 Z2661 36),(R (R (R Z7784 u46 46) u110 110) u118 118),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3575⟩,⟨⟨Z826,Z5752,Z826,Z826⟩,⟨Z1614,(R (R (R Z7023 u46 46) u70 70) u110 110),Z1614,Z1614⟩,Z2877,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4761 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z918,Z5869,Z918,Z918⟩,⟨Z1654,Z7109,Z1654,Z1654⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z324 u8 8),Z5022,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1150,Z6250,Z1150,Z1150⟩,⟨Z2222,(R (R (R Z7371 u46 46) u104 104) u110 110),Z2222,Z2222⟩,Z3233⟩,⟨⟨Z565,(R Z5219 u22 22),Z565,Z565⟩,⟨Z1346,Z6596,Z1346,Z1346⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R (R Z7621 u46 46) u85 85) u110 110),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3341⟩,⟨⟨Z752,(R Z5463 u22 22),Z752,Z752⟩,⟨Z1513,(R Z6897 u70 70),Z1513,Z1513⟩,⟨(R Z2697 u100 100),(R Z7814 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4807 u8 8) u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z964 91),Z6014,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z7159 u46 46) u110 110),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z5073 u22 22),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1199,(R Z6350 u85 85),Z1199,Z1199⟩,⟨(R u44 Z2239 44),Z7435,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3264⟩,⟨⟨(R Z615 u108 108),Z5328,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1385 91),(R Z6627 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2613,(R (R Z7674 u46 46) u110 110),Z2613,Z2613⟩,Z3443⟩,⟨⟨Z778,(R Z5506 u22 22),Z778,Z778⟩,⟨Z1546,(R Z6958 u70 70),Z1546,Z1546⟩,⟨Z2829,(R Z7850 u118 118),Z2829,Z2829⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4884 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1014,(R (R Z6071 u70 70) u104 104),Z1014,Z1014⟩,⟨(R u37 Z1881 37),(R (R Z7219 u85 85) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z3052⟩,⟨⟨Z482,(R Z5099 u22 22),Z482,Z482⟩,⟨Z1234,(R (R Z6418 u85 85) u104 104),Z1234,Z1234⟩,⟨Z2404,(R (R (R Z7495 u46 46) u85 85) u110 110),Z2404,Z2404⟩,Z3280⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5371,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1402 27),(R (R Z6742 u46 46) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2646,(R (R (R Z7720 u46 46) u110 110) u118 118),Z2646,Z2646⟩,Z3521⟩,⟨⟨Z810,Z5729,Z810,Z810⟩,⟨(R u91 Z1580 91),(R Z7004 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2862,Z3858⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4937 u22 22),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1036,(R Z6140 u104 104),Z1036,Z1036⟩,⟨(R u121 Z2093 121),Z7292,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3138 121)⟩,⟨⟨Z508,Z5175,Z508,Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6518,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2444,(R (R (R Z7572 u46 46) u85 85) u110 110),Z2444,Z2444⟩,Z3307⟩,⟨⟨Z703,Z5414,Z703,Z703⟩,⟨Z1470,(R Z6853 u118 118),Z1470,Z1470⟩,⟨(R u36 Z2666 36),(R Z7788 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3591⟩,⟨⟨(R u1 Z836 1),Z5799,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1626,(R Z7027 u70 70),Z1626,Z1626⟩,Z2892,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4767 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z5954 u70 70),Z924,Z924⟩,⟨Z1658,(R (R Z7122 u46 46) u110 110),Z1658,Z1658⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z347 u69 69),Z5032,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1160,(R (R Z6269 u46 46) u110 110),Z1160,Z1160⟩,⟨(R u44 Z2227 44),(R Z7375 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3240⟩,⟨⟨(R u44 Z583 44),Z5308,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1354,(R (R (R Z6607 u46 46) u104 104) u110 110),Z1354,Z1354⟩,⟨Z2563,(R Z7629 u85 85),Z2563,Z2563⟩,Z3375⟩,⟨⟨Z757,(R Z5481 u22 22),Z757,Z757⟩,⟨(R Z1526 u22 22),(R (R (R Z6911 u46 46) u70 70) u110 110),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u37 Z2710 37),(R (R Z7833 u46 46) u110 110),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3691⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4814 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z973 91),Z6026,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1824 36),Z7163,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z434 65),Z5081,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1210,Z6368,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2243 36) 44),Z7456,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3268⟩,⟨⟨Z621,Z5341,Z621,Z621⟩,⟨(R u91 Z1390 91),(R (R Z6665 u46 46) u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2623,Z7678,Z2623,Z2623⟩,Z3463⟩,⟨⟨Z787,Z5581,Z787,Z787⟩,⟨Z1550,(R (R Z6967 u70 70) u85 85),Z1550,Z1550⟩,Z2837,Z3813⟩⟩,⟨⟨⟨Z141,(R Z4898 u8 8),Z141,Z141⟩,⟨Z1022,(R Z6088 u70 70),Z1022,Z1022⟩,⟨(R u37 Z1960 37),(R (R Z7232 u46 46) u110 110),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3093⟩,⟨⟨Z488,Z5116,Z488,Z488⟩,⟨Z1239,(R (R Z6438 u85 85) u118 118),Z1239,Z1239⟩,⟨Z2415,(R (R Z7516 u46 46) u110 110),Z2415,Z2415⟩,Z3284⟩,⟨⟨Z673,Z5387,Z673,Z673⟩,⟨(R u91 Z1423 91),(R (R Z6787 u46 46) u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2652,(R (R (R Z7770 u46 46) u104 104) u110 110),Z2652,Z2652⟩,Z3545⟩,⟨⟨Z816,Z5737,Z816,Z816⟩,⟨(R u91 Z1590 91),(R Z7008 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2868,Z3863⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4958 u22 22),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1041,Z6166,Z1041,Z1041⟩,⟨Z2117,(R (R Z7324 u85 85) u104 104),Z2117,Z2117⟩,Z3173⟩,⟨⟨Z512,Z5183,Z512,Z512⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6571 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2454 44),(R (R (R Z7599 u46 46) u85 85) u110 110),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3311⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z5418 u22 22),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1494 u85 85),(R Z6858 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2675,(R Z7795 u118 118),Z2675,Z2675⟩,Z3602⟩,⟨⟨(R u65 Z872 65),Z5832,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1640,(R (R Z7034 u70 70) u118 118),Z1640,Z1640⟩,(R (R Z2908 u104 104) u118 118),Z4269⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23965 ok23965)
