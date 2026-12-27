import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s42675 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105067180253) (lf 9445624756539425865742) (lf 57349)) (node (lf 15100797081) (lf 878300893584719896) (lf 15100797081) (lf 15100797081)) (node (lf 139101174472885) (lf 8265105201110486532124) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025195679) (lf 1044938475629772860) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7379382255801213173892) (lf 3227907) (lf 8560136011600552755226) (lf 7379382255801213173892)) (node (lf 12416524425) (lf 900827139535339566) (lf 12416524425) (lf 12416524425)) (node (lf 1613893) (lf 9371846805035894243374) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1071978769118249054) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801187861) (lf 3359035) (lf 8781695117560772362300) (lf 46732801187861)) (node (lf 1369129474381414440) (lf 1135032463510175844) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832738501) (lf 1112466082901360648) (lf 14832738501) (lf 14832738501)) (node (lf 16980484331) (lf 8781496930589865377800) (lf 16980484331) (lf 16980484331))) (node (node (lf 981886983818403986) (lf 3260781) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543145) (lf 1008911879311720512) (lf 4362543145) (lf 4362543145)) (node (lf 1098999269653250196) (lf 1112497969141694478) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389566565) (lf 9445615748240659480588) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1089541) (lf 9335178535360133824700) (lf 8781713106670514438158) (lf 1089541)) (node (lf 1008911880251736216) (lf 878304192388087836) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 4362592287) (lf 6641611585233067819048) (lf 4362592287) (lf 4362592287)) (node (lf 1585337444088922204) (lf 1153029268759904324) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 918828892453707908) (lf 3326221) (lf 129752707727386) (lf 918828892453707908)) (node (lf 33538393350157) (lf 1135014320561684532) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821735768226848834) (lf 9298167918430513791028) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500738633) (lf 5460866824533992112136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230218758660702340) (lf 3260741) (lf 9445723865418042146884) (lf 7822230218758660702340)) (node (lf 7084346957107568115856) (lf 1116978479159509020) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1695887) (lf 9127223304) (lf 1695887) (lf 1695887)) (node (lf 17114718439) (lf 8560289124092278980616) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537361549) (lf 3408249) (lf 10537361549) (lf 10537361549)) (node (lf 9150449853405299277976) (lf 1035945571703898198) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376087579) (lf 9932529684) (lf 6376087579) (lf 6376087579)) (node (lf 9298276040562678857908) (lf 8560289126291302236172) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1613957) (lf 9408965512754617893054) (lf 8560136008302017871892) (lf 1613957)) (node (lf 125356406571140) (lf 954870333990141982) (lf 125356406571140) (lf 125356406571140)) (node (lf 17114325167) (lf 8486529186987256873000) (lf 17114325167) (lf 17114325167)) (node (lf 15772475619) (lf 14899634270) (lf 15772475619) (lf 15772475619))) (node (node (lf 9731956877) (lf 3195163) (lf 108863462883376) (lf 9731956877)) (node (lf 12684992653) (lf 1035935129564659776) (lf 12684992653) (lf 12684992653)) (node (lf 13490512069) (lf 9150593972437638709312) (lf 13490512069) (lf 13490512069)) (node (lf 15638241449) (lf 7305550239107557474312) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671546503) (lf 3424597) (lf 8707854103567829532742) (lf 10671546503)) (node (lf 16443187381) (lf 1134999474738790440) (lf 16443187381) (lf 16443187381)) (node (lf 1843345) (lf 1071955126732570632) (lf 1843345) (lf 1843345)) (node (lf 17248886961) (lf 7305577262904345001996) (lf 17248886961) (lf 17248886961))) (node (node (lf 121508719730837) (lf 3539327) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 7379535382582227583000) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 10335182874) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284712) (lf 9445399576558056931342) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 7305658333200028598407) (lf 141304359002337) (lf 140747421515796) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 1116999921246863400) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953559225) (lf 9372062976718496792620) (lf 12953559225) (lf 12953559225)) (node (lf 130307766132933) (lf 17181335680) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11879456905) (lf 3178801) (lf 8707746011679214305340) (lf 11879456905)) (node (lf 11745419407) (lf 1117009268907638868) (lf 11745419407) (lf 11745419407)) (node (lf 12175328519692063621130) (lf 9371972920119112007752) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040943843) (lf 8117261021547782684680) (lf 16040943843) (lf 16040943843))) (node (node (lf 12416393353) (lf 3490145) (lf 140753327095916) (lf 12416393353)) (node (lf 2023609) (lf 954858788178526254) (lf 2023609) (lf 2023609)) (node (lf 12544200348022960848916) (lf 990890333708189708) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056439) (lf 96766418878476) (lf 2056439) (lf 2056439))) (node (node (lf 14966579351) (lf 109960827043907) (lf 14966579351) (lf 14966579351)) (node (lf 68723570745373) (lf 6862972507520915324956) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811278492) (lf 12013928496) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816699) (lf 7231970431693979353102) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 155655) (lf 141304224719069) (lf 129751902421006) (lf 155655)) (node (lf 10537345169) (lf 954870333587488792) (lf 10537345169) (lf 10537345169)) (node (lf 139100905971885) (lf 9371954881531346681884) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245099679) (lf 891820490371940420) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7379454317793767399556) (lf 3514795) (lf 8191237158922709663770) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 1026927929101942830) (lf 128104984289417) (lf 128104984289417)) (node (lf 11953868501719538221060) (lf 9298194936729743179822) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266394310) (lf 1112519965414375528) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 99516071190675) (lf 3309885) (lf 8560181070686570725444) (lf 99516071190675)) (node (lf 106114751783081) (lf 1144040762276560998) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832738445) (lf 1112470480947937288) (lf 14832738445) (lf 14832738445)) (node (lf 16980484269) (lf 8117459179931387346952) (lf 16980484269) (lf 16980484269))) (node (node (lf 33537051025429) (lf 3211631) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639529) (lf 1144019868133081152) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856248672278) (lf 1044933529370951694) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564533) (lf 8781541968785162420236) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1409392645) (lf 115457138711704186634747998) (lf 7231817312605183361044) (lf 1409392645)) (node (lf 1306097771362959395) (lf 963877533110681628) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 8523341883) (lf 9297942731852075089960) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490653) (lf 13288529990) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 9961593097067773902854) (lf 3260687) (lf 8707854079378573721626) (lf 9961593097067773902854)) (node (lf 1450157) (lf 954870335869190202) (lf 1450157) (lf 1450157)) (node (lf 127008023044231) (lf 9371810782835944980538) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196222757368004680) (lf 7305541231908302716936) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2080579607) (lf 3211591) (lf 8707908145663846449220) (lf 2080579607)) (node (lf 417827) (lf 900806796556959774) (lf 417827) (lf 417827)) (node (lf 16040845519) (lf 990866690986631176) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 8781695088973470040072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914386186389) (lf 3506553) (lf 103914386186389) (lf 103914386186389)) (node (lf 11585104751532957909018) (lf 1117015862554853472) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853147) (lf 990890334245060628) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 9445777877827245113356) (lf 974935) (lf 974935)))) (node (node (node (lf 1543626759) (lf 70927023841345) (lf 8117450179329202356244) (lf 1543626759)) (node (lf 6912548903) (lf 1035935127282958366) (lf 6912548903) (lf 6912548903)) (node (lf 35738222010417) (lf 9372080988917983051816) (lf 35738222010417) (lf 35738222010417)) (node (lf 59930162520133) (lf 15570722920) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 97316511015049) (lf 3359007) (lf 127555160834096) (lf 97316511015049)) (node (lf 1433647) (lf 954873085252239432) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 9150620994035402981440) (lf 13490512009) (lf 13490512009)) (node (lf 16712016041) (lf 8707502788712033533960) (lf 16712016041) (lf 16712016041))) (node (node (lf 1253401) (lf 3424599) (lf 127558113624156) (lf 1253401)) (node (lf 16443154581) (lf 900814493138354220) (lf 16443154581) (lf 16443154581)) (node (lf 14698586323) (lf 1112467182681440268) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 9445399575458545303564) (lf 1007733) (lf 1007733))) (node (node (lf 17044242358287) (lf 116561319460875) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860085) (lf 8486340027006813945880) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441861148) (lf 1112510064575086618) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315186360) (lf 84671925010446) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 9740205143286557491204) (lf 17249067201) (lf 8781695095570539806740) (lf 9740205143286557491204)) (node (lf 10920940896786848227366) (lf 878304193461829676) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12953526449) (lf 9150395804158429397038) (lf 12953526449) (lf 12953526449)) (node (lf 15638241477) (lf 1112511168515915868) (lf 15638241477) (lf 15638241477))) (node (node (lf 1812127763) (lf 3375413) (lf 8117459208518689669180) (lf 1812127763)) (node (lf 16040452239) (lf 1026938375871692886) (lf 16040452239) (lf 16040452239)) (node (lf 1925325) (lf 9298167936022699835476) (lf 1925325) (lf 1925325)) (node (lf 2056427) (lf 9445426594857286320136) (lf 2056427) (lf 2056427))) (node (node (lf 50029859676187) (lf 3391845) (lf 8781650099156684619868) (lf 50029859676187)) (node (lf 1564839) (lf 1144009972528431150) (lf 1564839) (lf 1564839)) (node (lf 121510330785989) (lf 1044933529236733964) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056419) (lf 7305757406889440149516) (lf 2056419) (lf 2056419))) (node (node (lf 87421577519247) (lf 123154966773827) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 7379508363183486566428) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701915) (lf 1062947930162167856) (lf 69825498701915) (lf 69825498701915)) (node (lf 2072701) (lf 8560136005003482988558) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527069) (lf 8560280120191559106574) (lf 77978150488493595035746308)) (node (lf 15100780689) (lf 1035935126880305176) (lf 15100780689) (lf 15100780689)) (node (lf 9298023808194401697964) (lf 9372080982320913285148) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8265145767599913156766) (lf 13154312260) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1155085) (lf 3211529) (lf 9445615755937240875034) (lf 1155085)) (node (lf 15772016813) (lf 878307492533633076) (lf 15772016813) (lf 15772016813)) (node (lf 125908377247941) (lf 8486340042399976734772) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 1153057309863182440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516339658901) (lf 3408193) (lf 127556503011396) (lf 99516339658901)) (node (lf 106114751766697) (lf 702645114417414168) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449731143) (lf 1112485874110955528) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 127552476479496) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51131384569883) (lf 3309935) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622745) (lf 1026930675867746376) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951430) (lf 1071955127135223822) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 127552744914956) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 10000343173) (lf 141304358985951) (lf 8559982885914686996500) (lf 10000343173)) (node (lf 12148088965) (lf 1116999920441557020) (lf 12148088965) (lf 12148088965)) (node (lf 12953575611) (lf 7084387486198430908456) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 1044943977214443590) (lf 1843421) (lf 1843421))) (node (node (lf 96216999387271) (lf 3227925) (lf 9445795899922336022554) (lf 96216999387271)) (node (lf 1417357) (lf 1116999922454822970) (lf 1417357) (lf 1417357)) (node (lf 8486466154191170060422) (lf 9298167921729048674362) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257893) (lf 8559919828922833928200) (lf 15638257893) (lf 15638257893))) (node (node (lf 2080563207) (lf 3375433) (lf 9445804930211334963268) (lf 2080563207)) (node (lf 1466515) (lf 1134993977180651550) (lf 1466515) (lf 1466515)) (node (lf 1695945) (lf 999873890375589896) (lf 1695945) (lf 1695945)) (node (lf 17248936169) (lf 7231763265011608305676) (lf 17248936169) (lf 17248936169))) (node (node (lf 10537312397) (lf 3391869) (lf 10537312397) (lf 10537312397)) (node (lf 16845873339) (lf 1117019161089736806) (lf 16845873339) (lf 16845873339)) (node (lf 14698569883) (lf 1062930883168067604) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 6936642382528994508814) (lf 2023639) (lf 2023639)))) (node (node (node (lf 10134560903) (lf 70926889590881) (lf 8117459186528457113620) (lf 10134560903)) (node (lf 11342766215) (lf 878296496611885096) (lf 11342766215) (lf 11342766215)) (node (lf 11806492703664705601592) (lf 9150449846254446313516) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13134604255219359170628) (lf 15839158380) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 11879456911) (lf 3359011) (lf 8191345257408394657840) (lf 11879456911)) (node (lf 61026049777679) (lf 1035937878545055816) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 9372062987713613070400) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 81372987424776) (lf 1925227) (lf 1925227))) (node (node (lf 1261038683667218452) (lf 3277149) (lf 127558247841886) (lf 1261038683667218452)) (node (lf 516135) (lf 1026915282704957484) (lf 516135) (lf 516135)) (node (lf 14698569875) (lf 882803942651101196) (lf 14698569875) (lf 14698569875)) (node (lf 1007699) (lf 7305604284502109274124) (lf 1007699) (lf 1007699))) (node (node (lf 10551960982613777399830) (lf 107212988088350) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738221977645) (lf 6862900449926877265948) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510733455517) (lf 1112516661644951578) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615675) (lf 8781343811501069385742) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 92919001325703) (lf 17249050849) (lf 96767358402586) (lf 92919001325703)) (node (lf 11879653543) (lf 1008913530458210348) (lf 11879653543) (lf 11879653543)) (node (lf 1597507) (lf 8412553062806469427246) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1112516666074136668) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403111059) (lf 3506485) (lf 127555966140476) (lf 10403111059)) (node (lf 1450033) (lf 1144031966183538774) (lf 1450033) (lf 1450033)) (node (lf 1794243) (lf 9372081019704308629600) (lf 1794243) (lf 1794243)) (node (lf 68726792478765) (lf 8191147077034557440008) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 85232590957989897410068490) (lf 3408231) (lf 8781695136252470034526) (lf 85232590957989897410068490)) (node (lf 2023591) (lf 1035926880006225972) (lf 2023591) (lf 2023591)) (node (lf 121510330671253) (lf 1112519959240359948) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859763) (lf 8781496932788888633356) (lf 1859763) (lf 1859763))) (node (node (lf 122608365592719) (lf 136349106503747) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399665325) (lf 8486340029205837201436) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701855) (lf 891816085010481203) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492541) (lf 8117450176030667472910) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 1204359) (lf 9445872513900345131228) (lf 8560289127390813863950) (lf 1204359)) (node (lf 15101075609) (lf 878288799225069596) (lf 15101075609) (lf 15101075609)) (node (lf 9298023808193998979228) (lf 8486340030305348829214) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371950412022486253726) (lf 1112516664463523908) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 9887652997285959254020) (lf 3195149) (lf 9445624763136495632410) (lf 9887652997285959254020)) (node (lf 128655344124076) (lf 1008913530995081268) (lf 128655344124076) (lf 128655344124076)) (node (lf 8412670170696942895236) (lf 8412580087702768582708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498665) (lf 1153051258992459884) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136348821) (lf 3547567) (lf 8191345268403510935620) (lf 117110136348821)) (node (lf 11879686289) (lf 864776900026302492) (lf 11879686289) (lf 11879686289)) (node (lf 7449731087) (lf 882803942382665736) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538181550126) (lf 8191345235418162102280) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 51131384569869) (lf 3424627) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 1144024266179592264) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 882803943187972116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 8560280119092047478796) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1155205) (lf 9445881521099734106334) (lf 8560081965106489327636) (lf 1155205)) (node (lf 98967590600836) (lf 878300893987373086) (lf 98967590600836) (lf 98967590600836)) (node (lf 12819325103) (lf 9298023796645367906344) (lf 12819325103) (lf 12819325103)) (node (lf 6778806307) (lf 14764703795) (lf 6778806307) (lf 6778806307))) (node (node (lf 927828394321764486) (lf 3424537) (lf 107763951239216) (lf 927828394321764486)) (node (lf 15906218125) (lf 954870336271843392) (lf 15906218125) (lf 15906218125)) (node (lf 40136939708425) (lf 9150485886046581620800) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 5460875831733246869512) (lf 15638257833) (lf 15638257833))) (node (node (lf 10268893319) (lf 3260747) (lf 129755660517446) (lf 10268893319)) (node (lf 11363716797751741530132) (lf 1008898685172187176) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1679505) (lf 1044933528968298504) (lf 1679505) (lf 1679505)) (node (lf 1941737) (lf 5682263784414951669772) (lf 1941737) (lf 1941737))) (node (node (lf 14832345229) (lf 3359103) (lf 14832345229) (lf 14832345229)) (node (lf 9224227824150620029082) (lf 1144050654458658936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 1153019920830693396) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872528070710259515448) (lf 8117234003248553295886) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 11208351879) (lf 14167680482238421467232) (lf 122055723565076) (lf 11208351879)) (node (lf 15503515783) (lf 954870334661230632) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421873) (lf 9371846803936382615596) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497681093) (lf 15973376110) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1187981) (lf 3408169) (lf 7305793462074738245692) (lf 1187981)) (node (lf 16040468655) (lf 963886881576763476) (lf 16040468655) (lf 16040468655)) (node (lf 876623) (lf 9371909869724328706120) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 8781316786604770230280) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893321) (lf 3277151) (lf 129757942218856) (lf 10268893321)) (node (lf 1515699) (lf 1144008873016803372) (lf 1515699) (lf 1515699)) (node (lf 51132995510293) (lf 9395658764) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056437) (lf 8781343810401557757964) (lf 2056437) (lf 2056437))) (node (node (lf 10671579279) (lf 107214464483380) (lf 10671579279) (lf 10671579279)) (node (lf 68723839311917) (lf 7379454319987958022172) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053717661) (lf 846775148047990832) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 8191147080333092323342) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 92919001391241) (lf 17248821441) (lf 8781442897289941483546) (lf 92919001391241)) (node (lf 128104447402121) (lf 1135014320024813612) (lf 128104447402121) (lf 128104447402121)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 61029942616103) (lf 1153042462899437660) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 46730922074131) (lf 3424567) (lf 8560280145480326545468) (lf 46730922074131)) (node (lf 35737416605737) (lf 1135030264486920288) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679557) (lf 135798813253640) (lf 1679557) (lf 1679557)) (node (lf 1639378441399517228) (lf 103363220307976) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 120409073901723) (lf 3309929) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543157) (lf 1116994971833925690) (lf 4362543157) (lf 4362543157)) (node (lf 990909030104334484) (lf 1112485874513608718) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389599349) (lf 8191237151226128269324) (lf 8389599349) (lf 8389599349))) (node (node (lf 12953313437) (lf 139651064135806) (lf 12953313437) (lf 12953313437)) (node (lf 139100906021037) (lf 9150485866255372320796) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424664186958) (lf 990895284127760444) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658288700) (lf 9445615749340171108366) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))) (node (node (node (node (node (lf 90117) (lf 139105067180221) (lf 120955809267726) (lf 90117)) (node (lf 12953313425) (lf 878304192119652376) (lf 12953313425) (lf 12953313425)) (node (lf 106115557073053) (lf 9371909845535072895004) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862871) (lf 1112516663926652988) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 7379454313395251101828) (lf 3252619) (lf 8707709964190497603610) (lf 7379454313395251101828)) (node (lf 15637881001) (lf 954870335063883822) (lf 15637881001) (lf 15637881001)) (node (lf 55531042054213) (lf 8486529190285791756334) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 1153057309192093790) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980732527781374738436) (lf 3391803) (lf 8781713131959281877052) (lf 83418980732527781374738436)) (node (lf 97318524526761) (lf 1144039662764933220) (lf 97318524526761) (lf 97318524526761)) (node (lf 15906480325) (lf 806222407751811080) (lf 15906480325) (lf 15906480325)) (node (lf 15906726061) (lf 107761266884616) (lf 15906726061) (lf 15906726061))) (node (node (lf 981886983952621714) (lf 3309933) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543129) (lf 1035933477075992640) (lf 4362543129) (lf 4362543129)) (node (lf 1761367) (lf 12013649934) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 108861046964236) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 872488965) (lf 9445872510601273245884) (lf 9445804900524521013262) (lf 872488965)) (node (lf 1008911880251736208) (lf 878307490923020316) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8523358271) (lf 7084333443002902364200) (lf 8523358271) (lf 8523358271)) (node (lf 193522637217886) (lf 1153057307447263300) (lf 193522637217886) (lf 193522637217886))) (node (node (lf 1171471) (lf 3162383) (lf 130852219371546) (lf 1171471)) (node (lf 59927477755949) (lf 1144021519816441908) (lf 59927477755949) (lf 59927477755949)) (node (lf 98530627489893313900199942) (lf 8265006138411358617658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 5682227753418909384712) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7822230220957683957892) (lf 3293509) (lf 8560289157077627813956) (lf 7822230220957683957892)) (node (lf 1466419) (lf 1134992877669023772) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 12013600776) (lf 14966972615) (lf 14966972615)) (node (lf 16040911023) (lf 8707863076682223829000) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684861595) (lf 3424633) (lf 12684861595) (lf 12684861595)) (node (lf 1531963) (lf 1135024763506229334) (lf 1531963) (lf 1531963)) (node (lf 14967087323) (lf 12013699092) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 8781650055176219508748) (lf 991351) (lf 991351)))) (node (node (node (lf 1105927) (lf 2105473) (lf 8707709960891962720276) (lf 1105927)) (node (lf 1368103) (lf 963877533244899358) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 9150611973642008690728) (lf 17114325151) (lf 17114325151)) (node (lf 1053968771944571074) (lf 14899142750) (lf 1053968771944571074) (lf 1053968771944571074))) (node (node (lf 97316511015053) (lf 3277083) (lf 8560181059691454447664) (lf 97316511015053)) (node (lf 15906349229) (lf 1116999922857476160) (lf 15906349229) (lf 15906349229)) (node (lf 128106595147973) (lf 9298167925027583557696) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 78074452492296) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429708439) (lf 3473749) (lf 9445723866517553774662) (lf 14429708439)) (node (lf 12685058197) (lf 1144006673993547816) (lf 12685058197) (lf 12685058197)) (node (lf 1008919579920498832) (lf 1112519958971924488) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1908913) (lf 81373255860236) (lf 1908913) (lf 1908913))) (node (node (lf 121508719730829) (lf 3178881) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 7822257240352062128152) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 12013748250) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 6493947546356924235790) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1122313) (lf 141304359002305) (lf 8560280123490093989908) (lf 1122313)) (node (lf 31339370061833) (lf 1135014319756378152) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197728441) (lf 9372080991117006307372) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906709733) (lf 17180917879) (lf 15906709733) (lf 15906709733))) (node (node (lf 1450129) (lf 3211569) (lf 8781532987974186729532) (lf 1450129)) (node (lf 16040452263) (lf 1135023667417153620) (lf 16040452263) (lf 16040452263)) (node (lf 1695949) (lf 9371981927318366765128) (lf 1695949) (lf 1695949)) (node (lf 16846282987) (lf 8191047997842755108872) (lf 16846282987) (lf 16846282987))) (node (node (lf 828746454143238280) (lf 3514795) (lf 140753461313646) (lf 828746454143238280)) (node (lf 1564851) (lf 1008901983707070510) (lf 1564851) (lf 1564851)) (node (lf 12544308438262509879316) (lf 1112510063635562508) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023651) (lf 8117360102938608271372) (lf 2023651) (lf 2023651))) (node (node (lf 12819095695) (lf 109964250185800) (lf 12819095695) (lf 12819095695)) (node (lf 95509714830349899919622172) (lf 7084333436405832597532) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298154428528259072156) (lf 11812134960) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16846250171) (lf 7305757407988951777294) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 548871) (lf 141304224719037) (lf 130851414065166) (lf 548871)) (node (lf 12953297049) (lf 963877532842246168) (lf 12953297049) (lf 12953297049)) (node (lf 139100905971869) (lf 9150620974244193681436) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699612319) (lf 1112497972765573188) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 106507) (lf 3547567) (lf 8560172040397571784730) (lf 106507)) (node (lf 128105521160329) (lf 1116999921649516590) (lf 128105521160329) (lf 128105521160329)) (node (lf 11953940559313576148996) (lf 9298276001523035996206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 1153049056546455603) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117108525670547) (lf 3326269) (lf 9445624786226239815748) (lf 117108525670547)) (node (lf 97318524493969) (lf 1135043458626453624) (lf 97318524493969) (lf 97318524493969)) (node (lf 15906480269) (lf 693629112828510216) (lf 15906480269) (lf 15906480269)) (node (lf 9298226494919463764140) (lf 8191246156226359771144) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51129237069845) (lf 3244399) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120639513) (lf 954873081829687368) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856248573974) (lf 1112516660839645198) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852433461) (lf 9445624755439914237964) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630618117) (lf 115457138711704186634747966) (lf 7305604288900155785236) (lf 4630618117)) (node (lf 12148121769) (lf 1008913529384468508) (lf 12148121769) (lf 12148121769)) (node (lf 4228243487) (lf 6862999535715749363752) (lf 4228243487) (lf 4228243487)) (node (lf 15101321437) (lf 16577511494) (lf 15101321437) (lf 15101321437))) (node (node (lf 9961593105863866925062) (lf 3293455) (lf 9445723842328297963546) (lf 9961593105863866925062)) (node (lf 12685025453) (lf 1008913531397734458) (lf 12685025453) (lf 12685025453)) (node (lf 8486466157489772093634) (lf 9371846811632964010042) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282128667113555558440) (lf 76974940848136) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1677910023) (lf 3227975) (lf 8781695121958818873412) (lf 1677910023)) (node (lf 417811) (lf 963857191340261406) (lf 417811) (lf 417811)) (node (lf 14966972559) (lf 990890333439754248) (lf 14966972559) (lf 14966972559)) (node (lf 9372022478413690945710) (lf 9445777875628221857800) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506572230805) (lf 3539321) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819341499) (lf 1135030261064368224) (lf 12819341499) (lf 12819341499)) (node (lf 14967070931) (lf 1044933529773604884) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 9445804899425009385484) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2617368583) (lf 70927023808609) (lf 8707745989688981749780) (lf 2617368583)) (node (lf 3154436131) (lf 1116999920575774750) (lf 3154436131) (lf 3154436131)) (node (lf 70922862567473) (lf 7379481350381815316524) (lf 70922862567473) (lf 70922862567473)) (node (lf 59930430971973) (lf 15570231400) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 9731956873) (lf 3440927) (lf 129754184122416) (lf 9731956873)) (node (lf 26941189316623) (lf 963880284506996808) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 9298194946625347829824) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 8781289765007005958152) (lf 15638012073) (lf 15638012073))) (node (node (lf 13745439023113) (lf 3490135) (lf 129757136912476) (lf 13745439023113)) (node (lf 9002857885867424759956) (lf 954857688666898476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 806241099718197260) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 6493947545257412608012) (lf 958547) (lf 958547))) (node (node (lf 34636696870927) (lf 107212585435160) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064438813) (lf 9150422813661565763608) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492372788973043740) (lf 999897533902471194) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056315) (lf 8117261024846317568014) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9740205152082650513412) (lf 17249050873) (lf 8781713109969049321492) (lf 9740205152082650513412)) (node (lf 10920940896786378440712) (lf 878307491996762156) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 17248559289) (lf 9297969756748374245422) (lf 17248559289) (lf 17248559289)) (node (lf 134706081079493) (lf 1044956066809086003) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 10134659219) (lf 3391797) (lf 8707755018878469062716) (lf 10134659219)) (node (lf 131403384938639) (lf 1035945575126450262) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695939) (lf 9298276022413756923988) (lf 1695939) (lf 1695939)) (node (lf 1941613) (lf 7305703361494888349704) (lf 1941613) (lf 1941613))) (node (node (lf 85232590831888008332066826) (lf 3457381) (lf 8781695135152958406748) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 837768496401563700) (lf 1564823) (lf 1564823)) (node (lf 121510330785941) (lf 1112516660705427468) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 103363488743436) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076303) (lf 123158389719136) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 7379535384781250838556) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701911) (lf 1071955129416925232) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889607277) (lf 8781496933888400261134) (lf 70926889607277) (lf 70926889607277))))) (node (node (node (node (lf 1106053) (lf 139104664527037) (lf 8707854072781503954958) (lf 1106053)) (node (lf 15101075613) (lf 1116999920173121560) (lf 15101075613) (lf 15101075613)) (node (lf 9298023808194401697948) (lf 6862999530218191224862) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161194654) (lf 16577495108) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1206980094170578948) (lf 3227913) (lf 108861986488346) (lf 1206980094170578948)) (node (lf 15772115119) (lf 900827139937992756) (lf 15772115119) (lf 15772115119)) (node (lf 8412670172896167502018) (lf 9150422829054728552500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 1071986465699643500) (lf 1908841) (lf 1908841))) (node (node (lf 117108525703317) (lf 3440961) (lf 129755526299716) (lf 117108525703317)) (node (lf 11879686313) (lf 774702708455473176) (lf 11879686313) (lf 11879686313)) (node (lf 5302181903) (lf 846751500763291656) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538450182222) (lf 129751499767816) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 33537050976269) (lf 3342703) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622837) (lf 1035937875122503752) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951382) (lf 1112519959374577678) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 129751768203276) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1122437) (lf 141304358887647) (lf 96766955749396) (lf 1122437)) (node (lf 15369412777) (lf 1135014318951071772) (lf 15369412777) (lf 15369412777)) (node (lf 12953575599) (lf 9297996775047603634216) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 1112516664597741638) (lf 17248821469) (lf 17248821469))) (node (node (lf 96217938927759) (lf 3277077) (lf 7231970450385677025328) (lf 96217938927759)) (node (lf 1941677) (lf 1135014320964337722) (lf 1941677) (lf 1941677)) (node (lf 8486466157489704943750) (lf 9150620990736868098106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608659625) (lf 8707493781512778776584) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5838725143) (lf 3162443) (lf 120959567364166) (lf 5838725143)) (node (lf 1482805) (lf 1144001176435408926) (lf 1482805) (lf 1482805)) (node (lf 1695889) (lf 999897532694511624) (lf 1695889) (lf 1695889)) (node (lf 1958121) (lf 7305550241306580729868) (lf 1958121) (lf 1958121))) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (node (lf 138001394393243) (lf 1135033559599251558) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846119067) (lf 1062947928283119636) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 7231790287708884205582) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208302727) (lf 70926889590849) (lf 8560181044298291658772) (lf 11208302727)) (node (lf 15503532199) (lf 878300894658461736) (lf 15503532199) (lf 15503532199)) (node (lf 11806492703664705601584) (lf 9298023798844391161900) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 130307766132963) (lf 15838666860) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 9731940489) (lf 3391779) (lf 8560280138883256778800) (lf 9731940489)) (node (lf 11879702695) (lf 1117002671837872200) (lf 11879702695) (lf 11879702695)) (node (lf 15638012041) (lf 9372081002112122585152) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 8117233999950018412552) (lf 7449976939) (lf 7449976939))) (node (node (lf 1261038683667218440) (lf 3293533) (lf 129757271130206) (lf 1261038683667218440)) (node (lf 516119) (lf 1035922481959714860) (lf 516119) (lf 516119)) (node (lf 8043744303020015894674) (lf 1112496869495832588) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811091) (lf 84671790792716) (lf 811091) (lf 811091))) (node (node (lf 10551960982613777399822) (lf 107213659177000) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738221977629) (lf 7895918118056491204636) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218709) (lf 1153019921233346586) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 9445426598155821203470) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 110512261111943) (lf 17249050817) (lf 8117360110635189665818) (lf 110512261111943)) (node (lf 11342766217) (lf 1026927928967725100) (lf 11342766217) (lf 11342766217)) (node (lf 565315) (lf 9150422825756193669166) (lf 565315) (lf 565315)) (node (lf 9003074085041039229124) (lf 1062970470351863900) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14161240211) (lf 3522869) (lf 129754989428796) (lf 14161240211)) (node (lf 26941189365801) (lf 1026943873429831776) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925315) (lf 9150621013826612281444) (lf 1925315) (lf 1925315)) (node (lf 68726792429613) (lf 8560081958509419560968) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 87421711769747) (lf 3424615) (lf 9445804950002544263272) (lf 87421711769747)) (node (lf 2023575) (lf 1135006071808557108) (lf 2023575) (lf 2023575)) (node (lf 134705007206549) (lf 1153019920293822476) (lf 134705007206549) (lf 134705007206549)) (node (lf 1728691) (lf 7305793435686459179020) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140077751713934) (lf 136352529252472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665309) (lf 9150422815860589019164) (lf 103916399665309) (lf 103916399665309)) (node (lf 52232909938719) (lf 12616958003) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889361469) (lf 8560172033800502018062) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 1597575) (lf 9445872513900345131196) (lf 8707863079980758712334) (lf 1597575)) (node (lf 15101075601) (lf 878296495806578716) (lf 15101075601) (lf 15101075601)) (node (lf 1564735) (lf 9150422816960100646942) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1112518863486812228) (lf 1843297) (lf 1843297))) (node (node (lf 918820095555379332) (lf 3244301) (lf 120956614574106) (lf 918820095555379332)) (node (lf 15704998060) (lf 1026927929504596020) (lf 15704998060) (lf 15704998060)) (node (lf 8412670172895966150788) (lf 9150449850652492824628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 1153052358504087662) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 6641530511650192507012) (lf 3178821) (lf 8560280149878373056580) (lf 6641530511650192507012)) (node (lf 12953460905) (lf 900805697045331996) (lf 12953460905) (lf 12953460905)) (node (lf 1695943) (lf 891787497708085256) (lf 1695943) (lf 1695943)) (node (lf 16040943847) (lf 8560280116893024223240) (lf 16040943847) (lf 16040943847))) (node (node (lf 10478164998020038606868) (lf 3506547) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12416524441) (lf 1035944472192270420) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 1112496870032703508) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 8707854071681992327180) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221601413) (lf 9445881521099734106302) (lf 7231970434992514236436) (lf 13221601413)) (node (lf 125356406571176) (lf 878304192522305566) (lf 125356406571176) (lf 125356406571176)) (node (lf 12819325087) (lf 9371810772940340330536) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 14765416540) (lf 7181492323) (lf 7181492323))) (node (node (lf 927837190414786694) (lf 3490073) (lf 8117450194722365145136) (lf 927837190414786694)) (node (lf 12685025453) (lf 963877535526600768) (lf 12685025453) (lf 12685025453)) (node (lf 57729259986953) (lf 9371846814931498893376) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 5682236760618164142088) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14429659287) (lf 3293515) (lf 130855172161606) (lf 14429659287)) (node (lf 12685090997) (lf 1026913083681701928) (lf 12685090997) (lf 12685090997)) (node (lf 1843401) (lf 1112516660436992008) (lf 1843401) (lf 1843401)) (node (lf 2105581) (lf 6493920523659648335884) (lf 2105581) (lf 2105581))) (node (node (lf 14832607389) (lf 3383707) (lf 14832607389) (lf 14832607389)) (node (lf 1548349) (lf 1144052853481914492) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 882803943590625306) (lf 51133398294557) (lf 51133398294557)) (node (lf 13872496543863466164280) (lf 8559955861018387841038) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13355835527) (lf 14167680482238421270592) (lf 127553281785876) (lf 13355835527)) (node (lf 1035923583082487942) (lf 1008913530189774888) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12953575613) (lf 8486529189186280128556) (lf 12953575613) (lf 12953575613)) (node (lf 15906676963) (lf 15972884590) (lf 15906676963) (lf 15906676963))) (node (node (lf 11879456909) (lf 3424553) (lf 107764756545596) (lf 11879456909)) (node (lf 97318524477583) (lf 1008922877850550356) (lf 97318524477583) (lf 97318524477583)) (node (lf 647179) (lf 9150593976835685220424) (lf 647179) (lf 647179)) (node (lf 15906726115) (lf 6936669400828223897608) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268876937) (lf 3318163) (lf 130857453863016) (lf 10268876937)) (node (lf 1564857) (lf 810743600102408238) (lf 1564857) (lf 1564857)) (node (lf 64327672045589) (lf 12013633548) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007267) (lf 9445426597056309575692) (lf 2007267) (lf 2007267))) (node (node (lf 12819095707) (lf 107214867136570) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311901) (lf 8486258964412544385052) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976811344076) (lf 882803945067020336) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980598971) (lf 8560081961807954444302) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 110511187435657) (lf 9482770506747171569856) (lf 7231970438291049119770) (lf 110511187435657)) (node (lf 12416589993) (lf 878300895061114926) (lf 12416589993) (lf 12416589993)) (node (lf 1630403) (lf 8412616113201252728878) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798886) (lf 1153057309057876060) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 29139004497941) (lf 3473719) (lf 8707854098070271393852) (lf 29139004497941)) (node (lf 1369121227842879528) (lf 1144037463741677664) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1810637) (lf 135802974158899) (lf 1810637) (lf 1810637)) (node (lf 13429788191944845590572) (lf 8117414143935113560072) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 837756402579759250) (lf 3178861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 1135009370343440442) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269653364884) (lf 846775145766289422) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131109) (lf 8560172032700990390284) (lf 8121131109) (lf 8121131109))) (node (node (lf 15100797085) (lf 878287699444989976) (lf 15100797085) (lf 15100797085)) (node (lf 139100906021021) (lf 9371846795140289593372) (lf 139100906021021) (lf 139100906021021)) (node (lf 105784551419033653416149022) (lf 1112510066856788028) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224768237) (lf 108861181181966) (lf 141304224768237) (lf 141304224768237)))))) (node (node (node (node (node (lf 155653) (lf 139105067049149) (lf 122055320911886) (lf 155653)) (node (lf 15100797073) (lf 878307490654584856) (lf 15100797073) (lf 15100797073)) (node (lf 139101174472877) (lf 9150593952646429409308) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025162911) (lf 1071960077420576828) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 107762474844186) (lf 7379454317793297612932)) (node (lf 15637749897) (lf 963877534318641198) (lf 15637749897) (lf 15637749897)) (node (lf 55530236715013) (lf 9150611976940543574062) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407143526599) (lf 1062977067421630568) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840616371454885892) (lf 3440955) (lf 108864805060676) (lf 83418980840616371454885892)) (node (lf 106114751783085) (lf 1117019164512288870) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758931085) (lf 1112467182413004808) (lf 13758931085) (lf 13758931085)) (node (lf 16980484325) (lf 8117450172732132589576) (lf 16980484325) (lf 16980484325))) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 1116998270368809024) (lf 8120705081) (lf 8120705081)) (node (lf 52232641470535) (lf 16577052686) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 8117459182130410602508) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1409359877) (lf 2089087) (lf 6493947549655459119124) (lf 1409359877)) (node (lf 1008911880251703440) (lf 900827138327379996) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 4228341807) (lf 8486285992607378423848) (lf 4228341807) (lf 4228341807)) (node (lf 193522637217884) (lf 13288128563) (lf 193522637217884) (lf 193522637217884))) (node (node (lf 25840603750407) (lf 3211535) (lf 140747824168986) (lf 25840603750407)) (node (lf 59926672416781) (lf 878307492936286266) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217785703672605851654) (lf 9150449853951027707962) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139051561) (lf 6493884492663606050824) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7822230220957885309060) (lf 3342661) (lf 8707863109667572662340) (lf 7822230220957885309060)) (node (lf 434227) (lf 1144000076923781148) (lf 434227) (lf 434227)) (node (lf 16040714439) (lf 9127780360) (lf 16040714439) (lf 16040714439)) (node (lf 17114718415) (lf 8781650052977196253192) (lf 17114718415) (lf 17114718415))) (node (node (lf 14832345243) (lf 3449251) (lf 14832345243) (lf 14832345243)) (node (lf 11585104751533025091634) (lf 1144031962760986710) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853203) (lf 9933086740) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 8707908114877520871436) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1006706695) (lf 70927023841401) (lf 8781496937186935144468) (lf 1006706695)) (node (lf 2751782947) (lf 1008913529518686238) (lf 2751782947) (lf 2751782947)) (node (lf 1581121) (lf 9150620980841263448104) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 16577708126) (lf 1876069) (lf 1876069))) (node (node (lf 9731956877) (lf 3326235) (lf 120958090969136) (lf 9731956877)) (node (lf 15906218125) (lf 1135014321366990912) (lf 15906218125) (lf 15906218125)) (node (lf 110514274869385) (lf 9371954901322555981888) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899561) (lf 8190993954647226564616) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642887) (lf 3490133) (lf 9445732873716808532038) (lf 14429642887)) (node (lf 16443220149) (lf 810742500590780460) (lf 16443220149) (lf 16443220149)) (node (lf 5839167571) (lf 1153019920025387016) (lf 5839167571) (lf 5839167571)) (node (lf 2105521) (lf 8117234002149041668108) (lf 2105521) (lf 2105521))) (node (node (lf 8117414155484147122316) (lf 3211649) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 33539064504365) (lf 8264979098121896673304) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492374438441861204) (lf 10335739930) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315284664) (lf 6936669404126758780942) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 40134926082057) (lf 17249067257) (lf 8707854076080038838292) (lf 40134926082057)) (node (lf 57727649128457) (lf 1144021519011135528) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953559217) (lf 6862999539014284247086) (lf 12953559217) (lf 12953559217)) (node (lf 134705812644037) (lf 17181892736) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1204243) (lf 3309873) (lf 9445615774628938547260) (lf 1204243)) (node (lf 12819226767) (lf 1144030866671910996) (lf 12819226767) (lf 12819226767)) (node (lf 1679555) (lf 9372062992111659581512) (lf 1679555) (lf 1679555)) (node (lf 1958123) (lf 8559982879317617229832) (lf 1958123) (lf 1958123))) (node (node (lf 1269787) (lf 3539297) (lf 8560289170271767347292) (lf 1269787)) (node (lf 1466535) (lf 1035923581471342638) (lf 1466535) (lf 1466535)) (node (lf 12544308434414017740820) (lf 999897532962947084) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023635) (lf 8707655913298387664908) (lf 2023635) (lf 2023635))) (node (node (lf 14966579343) (lf 116561319952468) (lf 14966579343) (lf 14966579343)) (node (lf 95509714816837451367415836) (lf 7822203199355556839452) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298167940976408625308) (lf 16577331248) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846119099) (lf 103363622961166) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 155659) (lf 141304224653533) (lf 140747018862606) (lf 155659)) (node (lf 15100780697) (lf 1008913529116033048) (lf 15100780697) (lf 15100780697)) (node (lf 139100905906333) (lf 9298275991627431346204) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699579551) (lf 13153894451) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 122891) (lf 3383707) (lf 8707745992987516633114) (lf 122891)) (node (lf 8560118009301034123400) (lf 1135014320159031342) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11953940565910645915652) (lf 7822257255745224917044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076843046387410583718) (lf 1153049059969204328) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117110136283283) (lf 3350935) (lf 120959433146436) (lf 117110136283283)) (node (lf 11879702697) (lf 1144050657881211000) (lf 11879702697) (lf 11879702697)) (node (lf 1695823) (lf 1112473779482869768) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999))) (node (node (lf 33537051025421) (lf 3260783) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526453) (lf 963880281084444744) (lf 12953526453) (lf 12953526453)) (node (lf 122609976631495) (lf 1062947927880466446) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980582645) (lf 120955675049996) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630683653) (lf 115457138711704186634616894) (lf 84672327663636) (lf 4630683653)) (node (lf 11611218053) (lf 1026927927893983260) (lf 11611218053) (lf 11611218053)) (node (lf 8523341871) (lf 7084360464600666636328) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 1112510067527876678) (lf 1843423) (lf 1843423))) (node (node (lf 9961593105864873598986) (lf 3326223) (lf 8560289133987883630618) (lf 9961593105864873598986)) (node (lf 11879686285) (lf 1026927929907249210) (lf 11879686285) (lf 11879686285)) (node (lf 7896134315035445444742) (lf 8412670162993851039802) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757367775272) (lf 8117197971152999383048) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5838675991) (lf 3293511) (lf 8781713136357328388164) (lf 5838675991)) (node (lf 1482931) (lf 1008893187614048286) (lf 1482931) (lf 1482931)) (node (lf 16040714383) (lf 990866692798906376) (lf 16040714383) (lf 16040714383)) (node (lf 17248936173) (lf 9445804897225986129928) (lf 17248936173) (lf 17248936173))) (node (node (lf 121506572230797) (lf 3187075) (lf 121506572230797) (lf 121506572230797)) (node (lf 105016045559963) (lf 1144037460319125600) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846151899) (lf 1044916485397217300) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 5682263785514463297550) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4764852231) (lf 70927023808577) (lf 9445615752638705991700) (lf 4764852231)) (node (lf 6912598055) (lf 1135014319085289502) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238779568176) (lf 8486285994806401679404) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 64328745918533) (lf 16577790056) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 11879456911) (lf 3490079) (lf 130853695766576) (lf 11879456911)) (node (lf 34637904994319) (lf 1008916280780783688) (lf 34637904994319) (lf 34637904994319)) (node (lf 15638012101) (lf 9371981922920320254016) (lf 15638012101) (lf 15638012101)) (node (lf 136904835670185) (lf 6936642379230459625480) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 31337759285257) (lf 3178845) (lf 130856648556636) (lf 31337759285257)) (node (lf 516153) (lf 963864887921655852) (lf 516153) (lf 516153)) (node (lf 14698602707) (lf 1112485874379390988) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 6936669403027247153164) (lf 958515) (lf 958515))) (node (node (lf 52228882915343) (lf 85771571191836) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860077) (lf 9297996766251510611992) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890978005) (lf 1112511164086730778) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523849851) (lf 8559982882616152113166) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9740205152083657170950) (lf 141304224751841) (lf 9445804903823055896596) (lf 9740205152083657170950)) (node (lf 89464347826477860678582280) (lf 900827139401121836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 17248559281) (lf 7084387489496965791790) (lf 17248559281) (lf 17248559281)) (node (lf 16443613413) (lf 1044956071842349148) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403094675) (lf 3424565) (lf 120958896275516) (lf 10403094675)) (node (lf 131404458745999) (lf 1117010368419266646) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794255) (lf 9298276029010826690656) (lf 1794255) (lf 1794255)) (node (lf 68726792478821) (lf 96766150443016) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 85232590957989897477251082) (lf 3539301) (lf 8781713149551467921500) (lf 85232590957989897477251082)) (node (lf 2023615) (lf 864790094165835828) (lf 2023615) (lf 2023615)) (node (lf 117112149942421) (lf 1062947927746248716) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056371) (lf 8117414146134136815628) (lf 2056371) (lf 2056371))) (node (node (lf 122608365592731) (lf 125357412974692) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187741) (lf 7822257242551085383708) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690001951) (lf 1112519961656279088) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889558109) (lf 7305793436785970806798) (lf 70926889558109) (lf 70926889558109))))) (node (node (node (node (lf 1204357) (lf 139104664395965) (lf 8781641049076476379150) (lf 1204357)) (node (lf 12953264273) (lf 1135014318682636312) (lf 12953264273) (lf 12953264273)) (node (lf 9298023808194401632412) (lf 7379535385880762466334) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918371161129118) (lf 1112510067393658948) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1206988890263601156) (lf 3326217) (lf 8117459189826991996954) (lf 1206988890263601156)) (node (lf 12483674284) (lf 954870335466537012) (lf 12483674284) (lf 12483674284)) (node (lf 7822338331541218279556) (lf 9297996781644673400884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755045) (lf 1112519965682810988) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190661) (lf 3506497) (lf 130855037943876) (lf 99516071190661)) (node (lf 106114751766673) (lf 1035911486843437080) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449862223) (lf 846775145363636232) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 130851011411976) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 51129237020685) (lf 3482023) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526441) (lf 1117002668415320136) (lf 12953526441) (lf 12953526441)) (node (lf 1108003719927611542) (lf 1153019920428040206) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 130851279847436) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221568645) (lf 141304358756543) (lf 8117360107336654782484) (lf 13221568645)) (node (lf 15369314437) (lf 1144021518205829148) (lf 15369314437) (lf 15369314437)) (node (lf 12953575583) (lf 8265006128515753967656) (lf 12953575583) (lf 12953575583)) (node (lf 2105569) (lf 1062958375723958342) (lf 2105569) (lf 2105569))) (node (node (lf 96217938911367) (lf 3375385) (lf 103365904662576) (lf 96217938911367)) (node (lf 12684992653) (lf 1144021520219095098) (lf 12684992653) (lf 12684992653)) (node (lf 1646665) (lf 9298276008120105762874) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 8781280757807751200776) (lf 16712016103) (lf 16712016103))) (node (node (lf 10268893331) (lf 3195211) (lf 122059079008326) (lf 10268893331)) (node (lf 11363716799950966136882) (lf 900812294115098664) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1679561) (lf 999873892053663752) (lf 1679561) (lf 1679561)) (node (lf 2105583) (lf 78074720927756) (lf 2105583) (lf 2105583))) (node (node (lf 14832345237) (lf 3441021) (lf 14832345237) (lf 14832345237)) (node (lf 12819325083) (lf 1144040758854008934) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029675162) (lf 1062930883906732052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515496) (lf 7305577264003856629774) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 13355786375) (lf 70926889394241) (lf 9445624759837960749076) (lf 13355786375)) (node (lf 11745419399) (lf 878307491728326696) (lf 11745419399) (lf 11745419399)) (node (lf 11806492703664705568816) (lf 9371810775139363586092) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 128108474425541) (lf 16577822828) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 9731940489) (lf 3457315) (lf 8707854091473201627184) (lf 9731940489)) (node (lf 12819243183) (lf 1135017070347386952) (lf 12819243183) (lf 12819243183)) (node (lf 1044945627757707400) (lf 9371900862525073948744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742819) (lf 8191020976244990836744) (lf 7315742819) (lf 7315742819))) (node (node (lf 10268893333) (lf 3342685) (lf 130856782774366) (lf 10268893333)) (node (lf 319511) (lf 1116987275252531244) (lf 319511) (lf 319511)) (node (lf 1744981) (lf 891811141905858572) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 8117261023746805940236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10551960982613777367054) (lf 107213927612460) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723839311925) (lf 8264852999531353325596) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928797) (lf 1153057304628690970) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114833147) (lf 96766553096206) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 92919001325701) (lf 17249018081) (lf 8560081968405024210970) (lf 92919001325701)) (node (lf 15637749927) (lf 1035935128222482476) (lf 15637749927) (lf 15637749927)) (node (lf 581699) (lf 9297996778346138517550) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1112518865097424988) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3359031) (lf 130854501072956) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 1035951072684589152) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925339) (lf 9298276032309361573990) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517284) (lf 8707655911099364409352) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 102815008792731) (lf 3457383) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361316282518) (lf 864793392700719162) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 134704470204565) (lf 1153057303689166860) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056518695862450) (lf 107761535320076) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671595673) (lf 138548129792067) (lf 10671595673) (lf 10671595673)) (node (lf 139100906021045) (lf 9297996768450533867548) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451359) (lf 12617932860) (lf 69825364451359) (lf 69825364451359)) (node (lf 68726792364093) (lf 8707745986390446866446) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1597587) (lf 9445872513900345000124) (lf 8781695092272004923406) (lf 1597587)) (node (lf 864778000343957648) (lf 878297595318222876) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 4362592315) (lf 9297996769550045495326) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329693) (lf 1071964475467087940) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 918828891648401540) (lf 3260685) (lf 122056126218266) (lf 918828891648401540)) (node (lf 15704998062) (lf 1035935128759353396) (lf 15704998062) (lf 15704998062)) (node (lf 1630279) (lf 9371810779537410097204) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1153057310265835630) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7822122132367603810436) (lf 3195205) (lf 8707854102468317904964) (lf 7822122132367603810436)) (node (lf 11879653521) (lf 954848892573876252) (lf 11879653521) (lf 11879653521)) (node (lf 1827023) (lf 891811141637423112) (lf 1827023) (lf 1827023)) (node (lf 17114718443) (lf 8707854069482969071624) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478164998020038606860) (lf 3252619) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16711622825) (lf 1135023663994601556) (lf 16711622825) (lf 16711622825)) (node (lf 6376104027) (lf 891794094777851924) (lf 6376104027) (lf 6376104027)) (node (lf 16443547829) (lf 8781641047976964751372) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1220741) (lf 9445881521099733975230) (lf 103364025614356) (lf 1220741)) (node (lf 125355869667460) (lf 878307491057238046) (lf 125355869667460) (lf 125355869667460)) (node (lf 17114325179) (lf 9371846801737359360040) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 16577691740) (lf 15504023779) (lf 15504023779))) (node (node (lf 927837191354318991) (lf 3522841) (lf 8560172052492199690288) (lf 927837191354318991)) (node (lf 11879686285) (lf 1008913531800387648) (lf 11879686285) (lf 11879686285)) (node (lf 57729259970569) (lf 9298113881832055013440) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 6493893499862860808200) (lf 16712016101) (lf 16712016101))) (node (node (lf 10671546515) (lf 3342667) (lf 140750776959046) (lf 10671546515)) (node (lf 103916265447573) (lf 1035920282936459304) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101141137) (lf 1062947927477813256) (lf 15101141137) (lf 15101141137)) (node (lf 1941681) (lf 6936642381429482881036) (lf 1941681) (lf 1941681))) (node (node (lf 103914386137229) (lf 3408255) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026805) (lf 6862891440528599253016) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 1112496870435356698) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710259417144) (lf 8707529813608332689422) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 13355901063) (lf 141304359002361) (lf 129752305074196) (lf 13355901063)) (node (lf 1384489) (lf 1026927928699289640) (lf 1384489) (lf 1384489)) (node (lf 12953575601) (lf 9150611975841031946284) (lf 12953575601) (lf 12953575601)) (node (lf 15369789637) (lf 16577839214) (lf 15369789637) (lf 15369789637))) (node (node (lf 11879456905) (lf 3457321) (lf 8117450201319434911804) (lf 11879456905)) (node (lf 105015240155279) (lf 1026937276360065108) (lf 105015240155279) (lf 105015240155279)) (node (lf 745539) (lf 9298167929425630068808) (lf 745539) (lf 745539)) (node (lf 16846266603) (lf 7305604282303086018568) (lf 16846266603) (lf 16846266603))) (node (node (lf 12416393365) (lf 3342687) (lf 140753058660456) (lf 12416393365)) (node (lf 1515687) (lf 837765197866680366) (lf 1515687) (lf 1515687)) (node (lf 64327135043605) (lf 9396215820) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007251) (lf 7231916387398939181068) (lf 2007251) (lf 2007251))) (node (node (lf 14966579355) (lf 105562780491840) (lf 14966579355) (lf 14966579355)) (node (lf 68723570810925) (lf 9150341751067296202780) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265136760400524181660) (lf 891811144321777712) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114816747) (lf 8707655914397899292686) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 110512261243017) (lf 3162371) (lf 103364428267546) (lf 110512261243017)) (node (lf 11879653513) (lf 878304193596047406) (lf 11879653513) (lf 11879653513)) (node (lf 1728707) (lf 8486403089496225153070) (lf 1728707) (lf 1728707)) (node (lf 108203214755541699262988326) (lf 1044957171353976926) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46731190542357) (lf 3506487) (lf 8781641074365243818044) (lf 46731190542357)) (node (lf 1369129474381430828) (lf 1035953271707844708) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1941709) (lf 2023475) (lf 1941709) (lf 1941709)) (node (lf 1639378441399468076) (lf 8560136001704948105224) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 981871590655615122) (lf 3195245) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 900825488254632000) (lf 3825639449) (lf 3825639449)) (node (lf 1098995421161226388) (lf 882803942785318926) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131093) (lf 8707745985290935238668) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671562897) (lf 878288798956634136) (lf 10671562897) (lf 10671562897)) (node (lf 106115557138605) (lf 9298113862040845713436) (lf 106115557138605) (lf 106115557138605)) (node (lf 105785658228184424664121374) (lf 1044938474622779443) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768221) (lf 8117459183229922230286) (lf 141304224768221) (lf 141304224768221)))))) (node (node (node (node (node (lf 548869) (lf 141304224719085) (lf 127552879132686) (lf 548869)) (node (lf 15101075615) (lf 900827138058944536) (lf 15101075615) (lf 15101075615)) (node (lf 103915996946589) (lf 9298167905236374257692) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202833862815) (lf 1112519962461585468) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 7379454317793767399558) (lf 3326211) (lf 8117450182627737239578) (lf 7379454317793767399558)) (node (lf 101716705222793) (lf 1008913530592428078) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940565910847266882) (lf 9150620984139798331438) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 131407143297191) (lf 1071984266676387944) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 86321931657363) (lf 3506491) (lf 8117459212916736180292) (lf 86321931657363)) (node (lf 11879702701) (lf 1135033563021803622) (lf 11879702701) (lf 11879702701)) (node (lf 15906611405) (lf 666607515064238088) (lf 15906611405) (lf 15906611405)) (node (lf 15906676909) (lf 108860778528776) (lf 15906676909) (lf 15906676909))) (node (node (lf 15944730714125) (lf 3162479) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825541145) (lf 1135012668878323776) (lf 3825541145) (lf 3825541145)) (node (lf 52232641372183) (lf 1112510063769780238) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 8560181039900245147660) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630585349) (lf 70927023726687) (lf 6936669407425293664276) (lf 4630585349)) (node (lf 1008911880117485712) (lf 954870333855924252) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 4228341791) (lf 9150368779262130241576) (lf 4228341791) (lf 4228341791)) (node (lf 15101321437) (lf 13289021510) (lf 15101321437) (lf 15101321437))) (node (node (lf 9961448981879698046982) (lf 3244303) (lf 8560280126788628873242) (lf 9961448981879698046982)) (node (lf 59927477723149) (lf 900827140340645946) (lf 59927477723149) (lf 59927477723149)) (node (lf 98531217821735768159698950) (lf 9298023806540972556346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 6936606350433440595976) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1237015) (lf 3162439) (lf 8781650085962545086532) (lf 1237015)) (node (lf 483379) (lf 774706006990356510) (lf 483379) (lf 483379)) (node (lf 13893165199) (lf 16577003528) (lf 13893165199) (lf 13893165199)) (node (lf 17114718383) (lf 9445732839631948070920) (lf 17114718383) (lf 17114718383))) (node (node (lf 86322065875085) (lf 3473785) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 1035951069262037088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846135515) (lf 16577101844) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 8781695091172493295628) (lf 974951) (lf 974951)))) (node (node (node (lf 4764803079) (lf 70927023841377) (lf 107762072190996) (lf 4764803079)) (node (lf 3154452519) (lf 1026927928028200990) (lf 3154452519) (lf 3154452519)) (node (lf 35738356260913) (lf 9298275998224501112872) (lf 35738356260913) (lf 35738356260913)) (node (lf 57731139264581) (lf 15570108467) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 9731956873) (lf 3490077) (lf 122057602613296) (lf 9731956873)) (node (lf 130304812884109) (lf 1144021520621748288) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638012103) (lf 9371972915721065496640) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 8559928836122088685576) (lf 16712016073) (lf 16712016073))) (node (node (lf 7895918115861830975622) (lf 3359063) (lf 122060555403356) (lf 7895918115861830975622)) (node (lf 134702859460757) (lf 864785696119324716) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 806222408020246540) (lf 14430150867) (lf 14430150867)) (node (lf 1153052362330144944) (lf 8559955859918876213260) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1302559) (lf 107214463729675) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 8412553050711841521688) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839366271999406669852) (lf 16577151002) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1121531563521933496) (lf 7231817309306648477710) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9740061028098481635332) (lf 141304358969537) (lf 8560289130689348747284) (lf 9740061028098481635332)) (node (lf 57728185999369) (lf 878300894926897196) (lf 57728185999369) (lf 57728185999369)) (node (lf 17248559293) (lf 7084360467899201519662) (lf 17248559293) (lf 17248559293)) (node (lf 16443580645) (lf 999920075568562268) (lf 16443580645) (lf 16443580645))) (node (node (lf 1812111379) (lf 3326257) (lf 108864268189756) (lf 1812111379)) (node (lf 16040583343) (lf 1008923977362178134) (lf 16040583343) (lf 16040583343)) (node (lf 1794253) (lf 9372081006510169096264) (lf 1794253) (lf 1794253)) (node (lf 1925347) (lf 8781343808202534502408) (lf 1925347) (lf 1925347))) (node (node (lf 32437673631771) (lf 3375461) (lf 8707863122861712195676) (lf 32437673631771)) (node (lf 1466519) (lf 1116988374764159022) (lf 1466519) (lf 1466519)) (node (lf 12544308438262509764628) (lf 1112511163147206668) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023603) (lf 7231970430594467725324) (lf 2023603) (lf 2023603))) (node (node (lf 14966841503) (lf 117660831580246) (lf 14966841503) (lf 14966841503)) (node (lf 95509714830349899516968988) (lf 6862999529118679597084) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1826911) (lf 1044933531652653104) (lf 1826911) (lf 1826911)) (node (lf 9372081034554964132026) (lf 8117414147233648443406) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 548883) (lf 141304224522429) (lf 8191345238716696985614) (lf 548883)) (node (lf 12953297041) (lf 1026927927625547800) (lf 12953297041) (lf 12953297041)) (node (lf 7084401006900703232156) (lf 9372062967922403770396) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918371161194702) (lf 13154803780) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 221195) (lf 3178761) (lf 8781532969282489057306) (lf 221195)) (node (lf 12550791341) (lf 878304193998700596) (lf 12550791341) (lf 12550791341)) (node (lf 125908377215173) (lf 8264979113515059462196) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 1153049056546578536) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657349) (lf 3375425) (lf 122058944790596) (lf 86321931657349)) (node (lf 12953460911) (lf 1144052856904466556) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 806241099449761800) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833839) (lf 122054918258696) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 51129237069837) (lf 3285391) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622761) (lf 1008916277358231624) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 1112518859862933518) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 122055186694156) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 9463472261) (lf 115457138711701987074490430) (lf 8117261028144852451348) (lf 9463472261)) (node (lf 15369347241) (lf 1035935127148740636) (lf 15369347241) (lf 15369347241)) (node (lf 8523341855) (lf 9297969753449839362088) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 1112511167039520838) (lf 17248821471) (lf 17248821471))) (node (node (lf 81605370723245044522893318) (lf 3195157) (lf 9445777885523826507802) (lf 81605370723245044522893318)) (node (lf 1548461) (lf 1035935129162006586) (lf 1548461) (lf 1548461)) (node (lf 8486430125394151096454) (lf 8486457139288823463994) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757233557544) (lf 8190984947447971807240) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 2080563219) (lf 3342663) (lf 9445795923012080205892) (lf 2080563219)) (node (lf 1532083) (lf 1116979578671136798) (lf 1532083) (lf 1532083)) (node (lf 15101190345) (lf 1112510063367127048) (lf 15101190345) (lf 15101190345)) (node (lf 1958125) (lf 6493893502061884063756) (lf 1958125) (lf 1958125))) (node (node (lf 121508719730843) (lf 3219847) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107355) (lf 1135032460087623780) (lf 12685107355) (lf 12685107355)) (node (lf 14967070875) (lf 1112516661242298388) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 6493920524759159963662) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9597689991) (lf 70927023611969) (lf 108861583835156) (lf 9597689991)) (node (lf 11745435815) (lf 1144021518340046878) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288241712) (lf 9150368781461153497132) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13134604257418583777378) (lf 15838576691) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1187983) (lf 3522847) (lf 140749300564016) (lf 1187983)) (node (lf 61026184060943) (lf 1026930679290298440) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490495625) (lf 9298276011418640646208) (lf 13490495625) (lf 13490495625)) (node (lf 9150634525732254580904) (lf 7305577260705321746440) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10330428896601853558792) (lf 3195229) (lf 140752253354076) (lf 10330428896601853558792)) (node (lf 466967) (lf 1008900884195442732) (lf 466967) (lf 466967)) (node (lf 14430134419) (lf 846775145632071692) (lf 14430134419) (lf 14430134419)) (node (lf 1007715) (lf 7231817308207136849932) (lf 1007715) (lf 1007715))) (node (node (lf 10551816850382935736334) (lf 107212853870620) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723570860061) (lf 9371846792941266337816) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 1044933530176258074) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615707) (lf 8707556835206096961550) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 9740205152083657170948) (lf 141304224751809) (lf 7231916395095520575514) (lf 9740205152083657170948)) (node (lf 10920940896786848227336) (lf 954870334929666092) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 9445602264933595545776) (lf 7822257252446690033710) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 1044956067815817308) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 3473717) (lf 122058407919676) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 1135024766928781398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925327) (lf 9372063005305799114848) (lf 1925327) (lf 1925327)) (node (lf 59930565189677) (lf 8117360100739585015816) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 85232590957988797898440714) (lf 3359079) (lf 9445795936206219739228) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 900818891184865332) (lf 1368215) (lf 1368215)) (node (lf 134705007206597) (lf 1071955127001006092) (lf 134705007206597) (lf 134705007206597)) (node (lf 1859795) (lf 8560136003903971360780) (lf 1859795) (lf 1859795))) (node (node (lf 122606218043535) (lf 126456924602470) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472891) (lf 8264979100320919928860) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701903) (lf 882808893070671932) (lf 69825498701903) (lf 69825498701903)) (node (lf 70926889492573) (lf 107761669537806) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 1597573) (lf 139104127525053) (lf 9445723835731228196878) (lf 1597573)) (node (lf 15100747921) (lf 1144021517937393688) (lf 15100747921) (lf 15100747921)) (node (lf 9298010295745849426076) (lf 8264979101420431556638) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918370892693662) (lf 999906881429028932) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1206988891270258698) (lf 3178765) (lf 8560181047596826542106) (lf 1206988891270258698)) (node (lf 15704899756) (lf 963877534721294388) (lf 15704899756) (lf 15704899756)) (node (lf 8412634141899923931268) (lf 8265006135112823734324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 1153051255569743923) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117110136316053) (lf 3522881) (lf 140750642741316) (lf 117110136316053)) (node (lf 12953460909) (lf 756690508969213980) (lf 12953460909) (lf 12953460909)) (node (lf 6375989263) (lf 1112492471180820488) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538449985582) (lf 140746616209416) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 51131384569877) (lf 3391859) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526425) (lf 1135017066924834888) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553853078) (lf 1153057303823384590) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 140746884644876) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10000375941) (lf 140203773386943) (lf 8191147083631627206676) (lf 10000375941)) (node (lf 15369412781) (lf 878297595452440606) (lf 15369412781) (lf 15369412781)) (node (lf 17114341567) (lf 9150449844055423057960) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 1071965574978715718) (lf 6913040483) (lf 6913040483))) (node (node (lf 783713206245908614) (lf 3408153) (lf 7305793455477668479024) (lf 783713206245908614)) (node (lf 15906349229) (lf 900827140743299136) (lf 15906349229) (lf 15906349229)) (node (lf 57729259987013) (lf 8265042170506912530496) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 9445363544462503018504) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671562903) (lf 3244363) (lf 127556637229126) (lf 10671562903)) (node (lf 93091568025198314593337364) (lf 963862688898400296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843405) (lf 1112511162878771208) (lf 1843405) (lf 1843405)) (node (lf 1958065) (lf 8117206980551277395980) (lf 1958065) (lf 1958065))) (node (node (lf 12684861581) (lf 3539325) (lf 12684861581) (lf 12684861581)) (node (lf 16845856923) (lf 1135043455203901560) (lf 16845856923) (lf 16845856923)) (node (lf 1810525) (lf 1071955127537877012) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 81373390077966) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 10134610055) (lf 70926620958785) (lf 120956211920916) (lf 10134610055)) (node (lf 15503581351) (lf 900827139132686376) (lf 15503581351) (lf 15503581351)) (node (lf 11806492703664571351088) (lf 8412616112101741101100) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15638241507) (lf 15972810803) (lf 15638241507) (lf 15638241507))) (node (node (lf 11879456909) (lf 3375401) (lf 8781713125362212110384) (lf 11879456909)) (node (lf 11879702671) (lf 1144024269602144328) (lf 11879702671) (lf 11879702671)) (node (lf 745551) (lf 8486466154184659615816) (lf 745551) (lf 745551)) (node (lf 8255283307) (lf 8559955857719852957704) (lf 8255283307) (lf 8255283307))) (node (node (lf 84122774184073) (lf 3162463) (lf 140752387571806) (lf 84122774184073)) (node (lf 93696104730989123072213014) (lf 1135001673762045996) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 51132995624981) (lf 1112497969007476748) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023669) (lf 8559982881516640485388) (lf 2023669) (lf 2023669))) (node (node (lf 10671579287) (lf 107214061830190) (lf 10671579287) (lf 10671579287)) (node (lf 35738221912093) (lf 9371657643955939688476) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218653) (lf 846773490995847216) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 8117360104038119899150) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 110512261111941) (lf 17249018049) (lf 8707655920994969059354) (lf 110512261111941)) (node (lf 97318121824393) (lf 1116999921515298860) (lf 97318121824393) (lf 97318121824393)) (node (lf 680003) (lf 8486367060699206123566) (lf 680003) (lf 680003)) (node (lf 61029942616135) (lf 1071977669606621276) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1220629) (lf 3408183) (lf 140750105870396) (lf 1220629)) (node (lf 35737416622121) (lf 1117015865977405536) (lf 35737416622121) (lf 35737416622121)) (node (lf 1053962173398220994) (lf 9372081032898448162936) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639370194860933164) (lf 8781442887394336833544) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 120409073885339) (lf 3539303) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 1008908580776837178) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364932) (lf 806241099852414990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 8117450174931155845132) (lf 2007157) (lf 2007157))) (node (node (lf 10671595665) (lf 138551552508028) (lf 10671595665) (lf 10671595665)) (node (lf 103916399599773) (lf 8486403079600620503068) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825364418591) (lf 16577429564) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419772) (lf 8781532962685419290638) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 106662426886276) (lf 9445872513899808129212) (lf 9445777878926756741134) (lf 106662426886276)) (node (lf 1008893188419813520) (lf 878300893853155356) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 4362592303) (lf 9371846796239801221150) (lf 4362592303) (lf 4362592303)) (node (lf 193520556818524) (lf 1112519962998456388) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 918828892453732493) (lf 3293453) (lf 127553684439066) (lf 918828892453732493)) (node (lf 1417261) (lf 1116999922052169780) (lf 1417261) (lf 1417261)) (node (lf 56630687899719) (lf 9371846808334429126708) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 5239505895649074839560) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7822230220957885309074) (lf 3227973) (lf 8781641078763290329156) (lf 7822230220957885309074)) (node (lf 12953460881) (lf 1008892088102420508) (lf 12953460881) (lf 12953460881)) (node (lf 1958095) (lf 1112497968739041288) (lf 1958095) (lf 1958095)) (node (lf 16040943791) (lf 8781641045777941495816) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537361557) (lf 3375481) (lf 10537361557) (lf 10537361557)) (node (lf 16711622809) (lf 1008923973939626070) (lf 16711622809) (lf 16711622809)) (node (lf 6241869851) (lf 891811142442729492) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 9445723834631716569100) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221666949) (lf 9445881518900173848766) (lf 8117414150532183326740) (lf 13221666949)) (node (lf 125356406538372) (lf 900827138461597726) (lf 125356406538372) (lf 125356406538372)) (node (lf 12819226783) (lf 9298167911833444024360) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 14898937907) (lf 15772459235) (lf 15772459235))) (node (node (lf 927837191354310790) (lf 3162395) (lf 8781532981377116962864) (lf 927837191354310790)) (node (lf 103915728511117) (lf 1026927930309902400) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477220814650114056) (lf 8486511185782886891584) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15638241481) (lf 6936615357632695353352) (lf 15638241481) (lf 15638241481))) (node (node (lf 14429642899) (lf 3391829) (lf 8191345269503022563398) (lf 14429642899)) (node (lf 12416622741) (lf 1116985076229275688) (lf 12416622741) (lf 12416622741)) (node (lf 1646737) (lf 1112518859460280328) (lf 1646737) (lf 1646737)) (node (lf 2105577) (lf 7231790286609372577804) (lf 2105577) (lf 2105577))) (node (node (lf 121506572181645) (lf 3441023) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026797) (lf 6862999526919656341528) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 891797393312735258) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238713) (lf 8781316789903305113614) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13356032135) (lf 17249067261) (lf 130851816718356) (lf 13356032135)) (node (lf 26940786663433) (lf 1035935127954047016) (lf 26940786663433) (lf 26940786663433)) (node (lf 17248559295) (lf 9298276000423524368428) (lf 17248559295) (lf 17248559295)) (node (lf 134706081112293) (lf 17180917811) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1187977) (lf 3522857) (lf 8560172059089269456956) (lf 1187977)) (node (lf 131403519221903) (lf 1035944475614822484) (lf 131403519221903) (lf 131403519221903)) (node (lf 876635) (lf 9371954905720602493000) (lf 876635) (lf 876635)) (node (lf 1941739) (lf 84671522357256) (lf 1941739) (lf 1941739))) (node (node (lf 101715094446217) (lf 3440993) (lf 130857722298476) (lf 101715094446217)) (node (lf 1515671) (lf 900815592649981998) (lf 1515671) (lf 1515671)) (node (lf 12544308438262509879364) (lf 16577036300) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007219) (lf 7305703363693911605260) (lf 2007219) (lf 2007219))) (node (node (lf 10671546511) (lf 107215269789760) (lf 10671546511) (lf 10671546511)) (node (lf 68723570810909) (lf 9371720694350722990108) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 11811577904) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816731) (lf 8781442890692871716878) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 6198790635083801870468) (lf 3195139) (lf 8117414153830718210074) (lf 6198790635083801870468)) (node (lf 15637815465) (lf 878307492130979886) (lf 15637815465) (lf 15637815465)) (node (lf 1859779) (lf 9150485876150976970798) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 1112516666208354398) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46732801155093) (lf 3522871) (lf 8560289152679581302844) (lf 46732801155093)) (node (lf 1369129474381430824) (lf 1117018065000661092) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1679501) (lf 806221308240166920) (lf 1679501) (lf 1679501)) (node (lf 15906726117) (lf 8707709954294892953608) (lf 15906726117) (lf 15906726117))) (node (node (lf 981886983952629915) (lf 3244397) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639541) (lf 954868683783176256) (lf 8120639541) (lf 8120639541)) (node (lf 9003002017000365523092) (lf 891811142040076302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131061) (lf 8781532961585907662860) (lf 8121131061) (lf 8121131061))) (node (node (lf 12953313433) (lf 878297595049787416) (lf 12953313433) (lf 12953313433)) (node (lf 106115557138589) (lf 9371900838335818137628) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025195735) (lf 1044938479656304700) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768189) (lf 8707754993589701623822) (lf 141304224768189) (lf 141304224768189)))))))
set_option maxRecDepth 524288 in
private def p42675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6e009809aa6330a7c8ff5317818a4c5615891fea5fb00e497e5313818a47fa988c04f01964642450c90d11414c3e0a48068a61b0ba4977530b85620282984c8e305f9253e4d7894ea60f0ba4978530580ae1652981c973134a26fa980c01301714bfe37284f6a5fb0ac411c52fb85d24be63728296a5ef1e5c40d52f581da208a979c04f018e02e2978c3a325df1b9414e52ed8b5e05f2975c1b901354ba60118094a5cf136496446198f621eb430c52e58f621eb430752e38c963e9a970c3650ee21a2a4bcc97909154b7e0498897113226b44d788bf112205ac004806aa5bb06ec11352db85be02ea96cc02300d54b5e19d823ea5ab0ebc0bf48c3931e230a969c1e50c2920ce41986148fff1ffc4058774a5a30104967c2af04794b3616c8296a5970a94964d2bd01294b1e15d8320a58b1fd415381990df2465404b49538c2e254a961c45f08d60dd2960c4e5257f0cc400f52bda32a1be28eac02304ca475295dc72710f54ae617480ba91cb256c472527f805649fa95bc47b230a12bc2588523003e153c2c952b5807e14042b88494a567141c8e252b183be078c1ba52af849245d24c1c0290132465437b461792b6260a24cc0410931184e30b84ed0c254ab627784f50c211c96392871d09ed4aae09f8592a4671eb421e9232907b1eb441e52a987f21f6c40d52a7865a04441c8834aa54b06ec0d9857aa54701a4451c8a3135a223a950c35f06b607ca94fc62b0bc124f649e84e0a53b10dc23751eb8f5647aa94dc045012a226c0358893933a224a3e4c7ab07321b1c3e4525d8f561f224dcd25d13714a664d7897ca36b1eac8da5297a46a0cda94ac39f23694a36364928c874f0c9c0b383a6a5270c9c1d35291921e4a3e4dd89b8a51b1eac1ce87c2a51716840e6816aa513039c0b55287a4fa025248ec9af12394a160b59283a332225a93fd27f012547ae36691eaa503151c2ca527f891249f6450890d124949ee495899d114d245e48b8919136d23b64d288eca4f303fc19b49019376240293bc18f205149d635c9270a4e71eb435c872123c949c6129868ca4df490c19b522d8f560e74916526d81f648ee91d83368d8b1eac36287c2a4d71e543828818a48b1e8c1bf9244a4d31eac1ce878d0d921f0a933c76b103949263ca9248a4cb1b041205263872a10dc18d846ea3e3045c2ee4947a4ba251a8d4c26906ae46a446b48cb83a20d5c8f888ca91e7065c7aa488b911623ca19bc325066d49863d687d5107124fe4d9893ea4bf0cb4200838d0f320d2a47ac3570f7623d492ec9bb133d23764ca88dca4b71c2440f5259820216fc0b3902ea4af244c4d1c9a5134549563ca881ca4a7054c928c8891351493e3ea881aa49b23744ca89a6a4970cb41c6834aa4931c1440d524787121e8c192877f248b1eec19a924391d62682813d027031e40fa920c799103948fe44589169173269445c4975932a25d291ec7ab0f260e4c3e1523b916e054291cc8b502a122de47588b6a46f18f43465235922223ae4d988eaa4671f8441e488d911a23d41ab48db934a236a4b7c9bb12dd48c60a88357235222d2917c2570e461a3a916c78d0f8522ee3b683749113222445d522b865e1eb43f08774a4471e9c31b9222884b1094914c7d1074b0c9c1d252279376251a912c7d51075488e24f867ca4431b7c14b521f836a089a90ec39b0276058a459c98f1165486e2a3857c904716a40be481f90461d6440f52198f6204ec2a38592a41f1eac90752178f2e208290ac41f08aa484e1ab91a9121d47763d591dca4231d643b5857a986b30ec61a884b186d483e1ce87910f8d48360da85710bb9482e0ee920981da05f2903c1b9240b00ec04d52038f3619ca900c39b051947fe01c9192836306c401b809aa3fb473c325897992461aac442c88512f147ee162850b007202728fcc97f123f267448f51f786d211ba2c5c7a90b1547d62848037037e026a8f9c3990f91460601d9180a3e3269447c44af88f612ba8f7c7ab23d547b601d8505013947ae1ce87c88b030e541cd82248af315e43ae8580a3d31d643b58576857b0af404e51e787360cc409a9184a3cb094c34751e3873a1f1a8f0c1170af9477e1cf87c8a3bb0e7c3e351db84ae18f434551d98f1e1f028ebc1430c1a110c2c9876b1079475604a91d385f6474644c89af11c546de25d91b6a39f11cc32580270915220e04a889b1106247c24551cd8c961bda8e5c5c9239322748e3c98f12a1471636f84f6a387056c08d51c1875a076c0bd51bf809a46f616791b2a37716bc27b51b98fea1bea04ac08b012946de023806aa36b1e343e251b3811a02aa8d8c2ad232546be16b80baa35b26cc4cb4927935a249a8d5c35711d246a64dd88f4a34f12e489e51a584fa020a8d1c04d015546861428082a30f110c3ea9186a33f225c8cec9ad1145466e0ac8374a33326b445f5197918226bc45251959306256c44f519389fe02728c8c5210175463e27484ef0a850d3e1a7835308a146362de87830ff125864b18960a317107419383bf074946262a28588a30f1eb43038861107946163d7825306e9460e21e87e1077108d611a801ea303141424b517f88421152394c7ad0e5245f612b869099330dfc1c28c98a2f7094c345517986f20c941e88334a2ef04ec2c951758c6e19ea116c4f3045a007a3dac7a30f69) (q (ReplayFast.packedGroup 6 0x19f233dc7a70cf512262398488891b11cc246448788e6121a245c47309150ea619383a88b131ea42c449198f5246223dcc7a30f711ef63d187bc8f6f1e8c3db47bb8f461eea416c7a5105920be3d2882e90531e94414482b8f4a20aa253c475094d05c6047817082df023c0b7416d811e05b2250c4750941129623a84a482d7023c0b540ad811a02b219ac32506690ce61928338814f023405340af811a02ba054c08d0151128e23a84a28127022c04940978116025a04cc08b0131237e48c88de919f246446748bd923222f249ac9a51269234e4d288d2921b26944a04887921a221a485c90d1215231648688c4915b243445648fd935e23f2008c9af0021252e4b1894a928b258c4a248c792c6231a114c995045125a64ca896a92b726cc4cb487f936621fa4abc9b3136124ee4d98968920726cc48148d193762342464c9bb119124264ad890891032674440492b933a24aa47cc9ad11f121f64d6887c927326b44c34937935a255a3aac99b0ea924d64cc875489c324e42704933926e138247ec93509c123ee49d84e091f324cc270435791fa0d5a46ac8fb06ad234e47c83568453235411448d191a208a243fc8d30451004643f8010910f221c00848819102004243ec87d00214fb623984bd0c96009c9da51a38a2602348d153eb806a125a94ac7ab25291f2643b87c8a4e31ebc93852758f5e49d2955c54f255548963d692248d8b0e74362449988f21262917c7af245d48de3d79236a4c721a493151d78f5a475a8efc7ab23bd47663d591d8a3e71eac8f951e38f56478a8edc7af23b547963d791e4a39f12f48e744b388f612ca255c47b095520e63d6883890831eb4420483b8f5a20ea2a9c47d0aa51f1e3d587c68f871eac3e147c18f561f0224ac479092920fe3d6883e81eb0cc407a47c58f561f121a5c32d06951a363d7868ca2fb1ebc8be46918f5e1a42344c7af0d1145e63c49178a2f71ebc8bd468b8f5e1a2a347c7af0d1d12c623d84b0895b11ec256464388fe190a249c4790925126e23c849a892f11e424b51778f6245da2c8c7b10b2116663d885988b271ec42c945978f62165a9eac47927a90bae29682eaa5c31d9c97052b588f24ad29f4c52125e549a64359268a7cf0acc910518188f246029f2c0cd05ae076405e93e389de0a5a9f0c5550bb9263e066898d80b6149c8d74959931a263c4ac52858116061c073928501314f7e1548296a7bb0dd40ae833f02354f6e48e8890a7b30aa411e53d784721e7492553d5808214042b7867109354f4e29284f6a743169c9d053d184ba191411e53cf8066007a9e6c4e309da17729e5c2db06e926464ad8990a79319543328774a78f0aa416b8295052e13bc37483b901794f164138716a5b714b496d53c385aa4eea9dbc15b276d4f0623493ba81570134046847511222294494806900d602a405584a3025a10ac12391a8a77f023444888a500d202a40a481c7043d4eee02893baa77b00cc13e823ca763034c9d853bb80a60dd29dbd3b702394bae28492eaa7731b4c38b51a9a5b201a41c391a8a40f140406b9206a76f006403f53b589164ece8fc86f6a76314240dc93af805e026a44ac90d11294eb62809206a757069441140898512021e043801301114ea63ca881aa59b1b9496653a78fea17228d6c04725b123de1ab8755235a23da9d2c28306e90bae02c82eb01754e8e2a485b4a74316943ba428b85160dd29cfc96511ff0d5c48c88fe918326bc460539d8dce0a729cdc47909f212526fdc891113326bc44c4df99bf237ec1ba539988fa13da9cbc4790082125a9cac0232611439686e87ef21c94e4e14e9183865e460a9c8cabd158e212c561495192a2263c490538f88de08929c6c72725dd4e2e16492eea7130e541135387803202e29c2c7df10794b7e3fa86f89893008c132809523a20c02623c02325bd30fe6238c3f109631229c1d1d105f94e06322823ea6ff0b941ba537d809e4dee018807ea6f31ec402b8596a6c717842ee87db0f2e4d8a1dcc32f08760ee29bbc7f322954dd63b486e30d1a1caa9b9cb891702212c5c25371865e0ee29b7c7f10fea405a2cac7b10b294db6374877487c7112c1f1536b85620a6a4b9c9a512e5239e48688e6a6d3088c10f839708dd4d9e0098238a6cb151c3ba530984ca46da4cbc9970ea923364b188cc92fb25f44d79308a6c715ac9b0d3530ee94d7e32286f6a69700ac3258882915f14049a5406f935e22ba036c06f000201b29aec2c923a94d6e0a48224a69711e42ed856f0ad24d2a9acc60f26af1ec40a18594a6ab0414458c99d11614c8e4d1895e917f22fc4d6891a929326944a4530591ce4c8c8e646198c32184405c854726094d4e23f86e709ed4d46374934ca69f11fc00f534d8dce1dd294fc5a3253d4d2e9a484f6a5031ec494053498dc61b843ba5347847e0cfc1ba534583ba4bb29a1c4fb0c62150a9a0c0d926294cfe225913ca67b036427f81b90072026a99dc01d09ed4ce60a4811ca66f16bc0bf48338c5e20ca99ac8370c294cce019816105020222998ca190406288a906c50124194cbe27f932d80724c2a995c47f0ee94ca6372932785620a5a944c2c907460a72619c1a12512026a617cc33077a30ba992c61d0b914c8e4868984a513139c0be44db89b6135c9445321896a01aa98fc15b01014c7623c84cf2569) (ReplayFast.packedGroup 6 0x4c92a97c08d039a1684a9780a8aacb168c29484f6aa8711d4aa15045832a4112ab1c6770d571aac442892ca78f265c9e35561855213d42d485a7052e0a6c16a9370aabf110c420555d8bba17942cd87e92ab723e44bd86f8857b00e415e555989de4ab430784431075542e46e88eea413542c904555584d2555432755418b465502aabc1a50b521772aaac93b11b1554e27a85dc837f00dc0df80a0a81f15d4a075551a86e223aaa7c4e12a9b471c2e2520b833e482aaa5c881113555160d29544aa9314ac0f280b8aa8f0b2405e554583ba088aaa1d3f50da65472aa0c52b0c2154fe94c86f6aa7b008c37b9195012954ee2cf88fca89b039ca26553980520252a9bd19d11c112c623d863d003e12c42578523255554d631485e0a76b11cc32593b4aa674674a8f5531923a1222a97c8ad127954b6075837491f74ffc47d552b8fb64dc2a94c89500d507be0f780b8aa4f0064090552589d20a5aa84c5ad2a11548e2d685ab0cb1548630b88faaa3f013428980a8aa3b24ac4995339804e122403485552671546e16780aca37b14648de55198a1206b404d551786fe1edaa8ac9371299544e2f085dd0f2e1f5c3ba4887910e249424555118bba543e2aa8488aa1b1f8421e883aaa1710ec0c05479805a51e232cc6590cd61dd2a84c6e909ed541e38a9505932222aaa81c669047d540648f8488a9ff228404c54fd8286165aa7dc6d30ded53ae02794ea851709e414554f98a2a23e29e5c0b9279602eaa7bc391069553d6a568098a9e7120c55f54f18ad652a29bfc2e126fd4f2e21f93caa9df153c2ca54ed8b3613daa75c0c9235d53a60d580ed0301539e2d185daa9cb224444c93eea9c703bc2c68552a9c3010427385b30b62501424d53f58a224fd23aac9450ea9537ea5484f6928725a44a148d7911a235c136527f835649faa6ec05f06e9136e26d80a8a9b712dca6954d98152467c04954d78cde4f92a6ac04500d1534e015864b29a352b404954cf894a49ec05451bb8dca46eaa66c29729970a6c12794c988720bba143c525050d531e30e85c4a987142ca6140d3805e034c04d54c58a160b1401c80a0a9870ae405054c1a4fa500aa4bc793292d52fe0e689a4a95752ac8d1408981ba0222a5ec517039a02b2a5dc0ed003d52e608d879f023952de3ed83b8a96b079429592f2a57314b495c54b38b4250d2a58c5110cee1282a57c309043952b693e848aa957229444c8094a9531b7436d8774a94f039c0c38986a94b08e411e866d0695528e9d087750dba13daa50c68b293f1dbc2c9549d8b660edc0c0549b8a2e4a2aa4cc25d00d504962818124a907145ca41467f8cfe190aa4bc3930f8904963379396823f049400a811ea92b0acc11e54938b4e16a49b854918b621dd2a47c2e927cd52364b8893b0c9d522e408939990024e849cc8774a9130764a0c5487a90e4e52a1ac1872869521e6fd92e8a90b06542ac89aca907073405454818ab2040aa25c2b3289551fe8cf91a2a8fb226404c547b84ee01faa3cc559091151de1c7879f069551d644b8098a8e70104337849aa8e310f43f08840a8df18f4345546d92ea2352a35d2b1017202f402b82dd06e951a605c805706e9519e25994658a8e164aa0ec5192839518e46184e0a8c3099425e806b27b61222a2fc2d727cd51362d0893d118a05aaa25c0410a0619bc24d86df289a090411e838f289551762cf816ea33705848cd545b9142024aa2cc8970125515e25194558912514e493891aa8a30b249f3544f88724dc2a26c5030cd61c2c3cb849aa89704641a554499252226404954478f2e2072a22c927111d50860169420a887152c07a544180aa0202a1fc0e7031605aaa1ec7e5077150ee1ba9439827a050400f5437a33a02a2454c8c3115202a2a1ac0e702d550ce3f486faa8631fbc37e51fd8c9247f2a17c6ed0b9550b62ac802d0de21bbc2e58951280550ae15692cca853246c2cf88f8a37714a48dd542780aa007a9afd35f092d50963f786f8a6b711149ad541f8972122206bc0d7283d508e9dd807ea8431bdc8fc9402a40b1414902541f855a47b2a0ec0452379506e4ad8970a833067c904490392062442a0bc72b0c2619d42c184a6a82b167449e5413833e4f72a08c59f02d9503e2b68774a81b06540148098a81700fc24d54098d0a190aa03c19f24fd501632e86710ee920ce2d78832a8071564246540182b209da9eec03d27b94ffe4c88714a7f746642cf93fb02d54ff68cc859f02de4fee00788f8a7f3167c9fbc0e702dd4fd633b84a4a7e7264449653f1806609f403f53c188ba4f029f7c02301254dee0ad937aa7cb140401f857109354dd62d089a4a6c70b4c1ba534b808a02a299ac2a525d14abe0aa815d06e94a2e02291b2a50b149c02d92b8922f245c3fc527f81da0472922c5a50b4e19743ba51fd845223528f0c2cf234546a60e68987001202a2340c6d3059e1c5a143c681095d09de13b828706e94626293805b017145d60228897233a46ca4ddc05508f64f3a125c24b048a0bea4d9c023235126c619793628c3314ac30c497988e625e24d7c76126e926b6045927e9307022c4c148838056220a4d2c02925092676239934a93371dfc9224999897a47f24cbc2a927c920ce2948832932b14a499a4987811e4a2a4b5c7a7255d258e3cf91e092831e9c8ba467d8f4e))) (q (ReplayFast.packedGroup 6 0x4dfc1d58294ae0b0ebc0bd5703838e029a074c0e9025205aaad9c1a92b655c061a1803d04715bfe2f085dd09ee2054402856b26555bf619d828304715bee3138614adf3033caf056f7a83a0b3cb7a56cdad9a4bbab2dc5172cb55bd6a9b82faade700e4b75530b89fe4c2ab78c4ff036303640d856ef80720b0404e56ed89e61caab75c2c1014126c64d88180add318b42a1508d90e6089a825d11d209650fc84656e78dca1caa38bc71723655b9602a8082adc70ed414a56e1809a4fd2156c4e90535030e15680c2adbf01140a481c72aa3554403456dd81da50642d888232db752e42bb811c9973213c65c56d9802608f238bc8ab13221c5a65fc84b109a32fab6bc6a716795b5601993d8a363038401791b0ada7146c26496d180aa12bab67c63d0d115b36919872aad97052430d8224a88b00bc8c951b7808e12ec8db944527e95b268e98096ad8f229444c95bca5bb119496e56c583b60872078c0f103ae05f2143c05b050d5b0e1398238ad83063c0b556bfa392025ab5ec2c30dbe56fab5dc66d0cb61dd2354c7b3247a1ab4354825d0c8a08eab5cc21103f64622b5bc37f06715ad63fa96b38da64af2b58c2490cf95abe01e8343047d19f631b867cad5b101440f55f3830a5342a92c3af05314cee2d983b326754f8e28995f2a72f13f440b863103761c2c2f0866d0cb64e8215ec4f9272d030e06182d7057a027400993e301750af616b952481b713fc06d82bcad5700ac24453eb89a24faab54c4f90982124aa0dc6370c961b5ca0d8940abe7249c8ce804d094602a42c195f2ad4f141c27a87010bc55a9602384a4ad47189c2a156a1854a02529f0c18527c14b9e15292e6ad3f12244a885c4ad3b02e4112805700b24b0ab4dc9230c2e1bd2b4cc1430b255a5e35891daad2b13e42608494ad2713fc264945b81aa150a4aac5c928b62552b48c149044d5a3e0798552ad1b1e5c2bd568b83ca4622b44d2830125159eaf680968ac3159c3a58560aae70df4ab9568782662462414c7cd10515a161bf87b8a75f13fc9d754dd80ba5372b41c50509295a068d48896acff50748af567d8b46148c307567b831a46a2b3cc03b093559de134924d0f7559d601e8240ace71a843dd56718a8a158ab37d50b06714f4e23d93d291eb1a8c12f88f491ef18dc47b566d80b6149c256566b82761652b34c93b13414cee99d8180accf004c11f5665a4860ce2b31c5010935598601e823eaa4f00c4a93807eacbf144c251565d859e0beab2dc1cd269559660c98092acaf0ac404e56558a4202e2b29c5090372027ab28c13501e9593e40b88150ce559360e0811eac971df43dc56498ba61e5c40c56478c0e5916221883eac871e8c1c5812911a55906a02963f8082126ab1ec0452aa201aab0bc0e70052585c0b7563b83761052b1cd113227212e47895637826e07cab1ac2b5083158ce1578296ac634bbc8c1872aac5f04e409a801eac5b4eec00f562b80560252951c045254646cab14c723095d589e361823eac4b0b8c1738374ac4706ec40785deac430acc33953cf89e24f3a8d4d199233a145c8d454bd85660a6aa3ed4bd2bfa2294002947ca7b74f6c8db54d180565342b0fc13f003d587634e8b94ac37164c2595619ac1e3c0ab0bc8c3113a0262b0ac7af0f5a1caa053c045014d485617b8247242902be0268513015d584e1578418ac230a84b0755178efe545ab07c02b250e1222b06c04d008a3baab05c04500d5582627a829aac0f063404b560580ba12bab01c03d02355806075811aa8c3009ca30488388e6220aaffc0e7031257f6a5e95fba32e261aafccd8d234638d2a96c03d023e0474196952cabef0114a1bd437112d57d615286f8abe7071c30855f1831e167c0b555ef832a56f4af6d1c90b8d57ae48e9478abd30a6c14b843905c60dd22f2c04d0949177e2ef84e70bc9579e27f80c50135579617e88e311c222648ce80950002029aaf1c141026e0202af0c5210a8517f641385fcabbf005404d55dd9142264a95ed2bd0131128e02684a2abb71474aecc5af03ba1842aebd3f9020a0f242e555d58fea172aa1fc59f287d574e36f829aaba31554a0f55cf92a2172aae6c4c90a85572e4628954ab9305742348226ab8f25442e355c583b202e2ae1c1d927d157060118045251602a496c8069085604a41798247136551ee06e947aab7f0ebc14d55bd8052065404955bb808e128aadcc18f2b6f00ac04955b588e600ac2ac81950126225c44d889d11f2247c8e3942fa85e1232ad9c0ed2b630ebc0c055af847208f435e923c8d9b1b348f155ad8ef61ed2ad5c7232b53095c34555a782a6188c45e8964ab4b04a40a947d98fae1f6427b55a3885a20aaad0c01304810bb6176959f83c602f2acec4cb00aa0a1aacdc4790a0213daaccc50903721772acbc6e527bd21863ea8861103156563bf87baab2710c49b8559180b6149c05d558f8f9a20aaac6c78307060f5493c558b90be11043939224ab131df40a892510f71561e3ed937108724f9aac2c8492b07108c22855818eb21d74301859306d620f2abfc721107d55f62108450aaf71c9441d557989f24faaabbc7570eca15f2953c40b254d55d6094957381fe0542ab8c175077155be210956d90a60e143dc925708a155ae3ea883caad3036c04f55678a36131c24984950d62004c25753258b3a) (q (ReplayFast.packedGroup 6 0x370406f931f2d8a010c42c8dde9b3b1554bea4d0788f6146c27e91c490b30234195832910b133ee9aa8da097d356cc1d782ab2c112dbe2ac97c8910318742fe48599102229c8de44a5894a3482342c03d2f811296beb93550022395c28c802b08e602341958329008a2204aa58da11b82229c0c28199015237cc0e3970487cb1554be741ed831e5172008c0110e66391a008c473011a0044aa580451a4211cc008808d2a9601340f684c91c4907b69aa808d08e60044aa580432b6e07b4a68889f12125f5c1f28859064a37046f981a906862fa20f6c0112b6e227c484808d08e6552c022804326aa12d40f68d2107cb1a1415083e5263e1292342cddf075b00cc8d241ed80220234239954b008a348425a8011011a11ccaa5804d00865f5c9aa851f06463684342815f02ae33f47128dc11be6500425680ed03521a1c1ba83ad2eda06040f697708d0b00c4342847b29763702342c0311b7e37c407681a92fa500469aa808d030a066400884b5096e12f46d08685263e3482342d7d7005611cc19583290032004c021887d12361a142468555024604741c8815b00320c8c68d8cf91a16344c8e094dc8d0b00ac239832b0652010c43e8897012a0a7c32286851a260d0cad0468580325f5c191805500a6014467d8dbf1be247049ee4011833206149aa802b08e60234195832900221a149e880190026010c43e891b2fba1222342c693090211cc046832b06520c946ce88590916246c43e80451a0e132406f94010e5e2e445b78685110f1e7433948598c9612963978db08023147c0158473011a0cac194804d0a26221c43e88810022246c4e188a71252122424591a3094a16fc2e185bb059219d434a89330da21cac3978735104a216474b53d183320614beb802b08e6023419583292fb65f4401e97df1a16011443e8897111e246c04a806b09160a7c9e857df81da06640c2802b08e60234195832306525da4bee96ab123621f40228cf91a260d0c8e092af02355f762aa8123068637cabe8c02b08e6023419583291a3636fc02280ed10fa223c48d97d0afb700c4bec8dbf1be203b40ad97d2afb3132498fc0df263d259e4b3864eafaf063cadc928328b95b16018931f02b6067c13b93c12d895f56be78dc0afa70d0c08d42d985b25492be8c03d26715f3e018815b280d5176195832728b9552e19583290056552cadb488788ea0cac194802b0c9612dc44357cd83b6117411157cb8a3613249a157c78c7a5f1abe4c32b064a00a40ca8104af8f1acc8bd570581da5c12be2c5a32f8718ac2ee535580560cac19295bd0ab24d52a60c02b298256f2be0c3432ed24abcb015355832a4d5444d57bfad564f84adb57bd88e626b297ac1ab25e955e6267957887cb0c9c19281990fea0f92436c86d25295eee2d38658a803146cb6851c18346470213bc27701025004041427780a601448cd8277010d5ede0ee97b6af730aac1d582d505295ede2d781a302f95ed636f83ab05315ece2ce95eea34b03848d257b1896e534298fc031263d49ee0ad93f0a37f0134289927b237d5ebe01982850cc608f2bd6d27d28195eae1cf87c4af5319dc4bc57a78a3612b2bd2c2cf2bf95e8e29184f6a75f03549d757a182fa13b405c579f808a4efabcec109003d5e6e152899caf3313dc995c47d26555e5e25e82652a52473abcac509056206fabc9c7910f815e46266866905795e3e01193951bf65a82bc6c4750b3a143c47c578b8c0e20f2bc4c4bb2a855e1e3228492a41716bc90557858a0613343308496af0716742e5578181b2594abbfc51b256551ce2819472a87b05e4a1e44a38972128abbec51701515dee2aa96aaaef300dc0505529aa522492bbbc0d927595dd62a38590aee713e402793e9006a133caf08201010153e62ce94f8a5b712ec9fa40c9809e032496d57718b6245dab74c51d2dd1261e0738986aedf5d249219516aedb03b40bd576b833e05540eb96dcaed311ec02f801eaecf06540c98efaab2f0b64acb57658fa21fe2bacc7812eb15d8e2f69686aec31e7c08b94f6aebf1dec351975d87121edabadc3dd06695d6637987d1079a1fdababc38b2c955c962149724aeab1de43dc5753828607caba8c12d02a1409648092289e7740940c78f3aae9f019413646cd8f221b32ba6c785066d5d2e36491eeae931dfc19a574790de0e648da574583765cbab42c77f2d095d0e3c687c0ae831f44949573f888220fab9ec8492e771f3441655f7abee4fbab9cc8eb06695cde3dc87f92e6b255c4d047178a321c5ab99c18d032640b2ab6c7792ad95cc6220956aad83167cb609283012d5cbe40785e0ae5b1f4c41654e580460114a72806aae571e7c90d5729897a4322b93c64529a15c963e985f11059135e3c984d6ae470e4c1a544d787261f1a095c12b025203a426b80a8a4971e7c08c924aae4318c42ee571f83163d4ab8ec9eb003d5c6e1cc8867253930ce0ec81a11866026c00c84e30171474617e91d10131511606a9444ae331e448ee571784ae0bbab8ac83503ce185293dd27b27e95c4e8ef91ef010d261e0e68987232e02bab88d1eb23be01faa9bc0ad2a6e0bf242dc44b0fe6216ab87c03306760a0411c50e185f60e0417e4f7da1c20a847be41c383865bcab86c5a92b615c2e40a8774adf7168c28e96faa5ab16a40d792d4ae13033c9a1570786ea) (ReplayFast.packedGroup 6 0x5adac53c02b096e5ea2c01c1a5300557562ac859d2ba9629615781bb052e13a42f058a3836a177ac23c1950fde4af28d6c4b92359259ec23806891a3143cbea46398c7223444b358a184ca46dac4fc33b0741474e8e996a0b13b1914b9e589b8376177ac4cc6e9052d625e0ec9886b12b0e341ba58938c8a220ac48c32f25dd468601991a0af43623c48d4c33af4230cac47c5152fa9612e151984ab11b03bc2bb588b836a4f72c44c5152ab5621e9e883af310b068c27a817eb1071b4ca3c91f930214f6e01391cf04ca4f6a47dc6d311f56206c3c95cb287d254e4a986fc971715645c5587f8a8e0472bd0c013002a03040ec81a12f4161f69618226b0f702e400c811b071a0872c3cc59f0ab2062c2e35877867e047ac3ad3b1229561ce3d887ad0c2561c615187f50df90a2e145919b010d61be14f944eac630ba4b1892fab0db25a43274919825a2462c35d18325dd61a61f583f7044d48964319224b0cf07649d5586588320a3c209586389da138cbb08dd70bb56186bb0834b0f32177ac2fc54b0af95dfe01981612efd6176219846eb0b71684aa158598eca03d2c2bc48b23f21beac2ac6d329f1614e3f485de919f233c4b2416f874605bac28c6d30a2223e2c27c6d30a2223f2c26c2a30fea556a485c437107d0f9e48583e6ac630abcb18584b8c8a4712b38c463082154d62d195348eab15143aa9670b0931b4c37c584781f221f2a46c637291a19ea4bac975134d611619f823eb0870cfcb30584192b625c44b5583f855e0cec1204fa584ca3e92c1ec52d0f5a1ebcb73c2e92dcd4ffe28893feb04b057cc1253ff8cee4ffac1dc407047d4ffe32586d3091647144bc892305e64ffac1cc6170df95136047944cb06f10741de956cb06b0f54b3c524da49a1edac19d24d04d560c6196823eb05f0cb43af87710ce608fac16c03102ae03ac08e582b81d6580ac14c28104e60dd20d4c1a90301609e09b8374b04b0cfcb0158238876104ac10c92727e9607e00f80eb26fd60760ab80eb028d606e1579700b03307042ee5817855e4beac0ac6d32389601601982813009604e157973cafc7149cbf1581185464b7a9c3c52b03d64e1c0c1580f8906172ac06cdb1003d602ea1e829cb013185ca18555b8da6556a485c90b13094e9613a93a4b00f0ebc1578294b00b0cfc11c58038b5205fabeac08f2fa960061d78414afff199c3ba57fdaa2613dabfdcdb113755fe649c897aa9d316a4a7457f7809e00cc95f57f5809e016c26a57f3865a0902a4cc04329325b62bf8d17d098e1a2abf7d1c9013107be02b81eeafdb167c0c785c8afd70d0c0d997e988ca1062a35c03d04820334196833f28d60dbcbf3c059279551ae066946aafcb033402d918903be4f2abf1c7af0f625f8602d84b2afbf07640bf56a78a0e5a9c38555c78ab2571ca3c57dd813249f42444ee38b3e167477148bfa8f222fca1f57db88ca11b487b537d82b64df2bd6d7ad28f15f5e3d784b2a947141ca5157d58b4223e2be9c23b2b420c7418680baafa3011c68557cb84f65b72be4c32d065e105abe0c331065e0602bdad32b003d5ebe2d495b2904706940ec938710455dfe140807eaee703b40d4803d0686048aa48c5b32921513e14d944f052d5dc612092ab0e155dbe278801eaeb71b7c385574989ce13d4385573d807a0d0c120572d8a56079405e5715802e08e2b82c82719c55b7619d823aa8d34ac4a3456c58f62050c1ba56c3882205d420c56c183664abc10e53c58a2a4f12b5bc4b709155ad629094ea84ef037413b56b1833e5b72b49c2a72d6948561c0921489631d8c258552f8a2e54ba9fec08f27f94fee04793fa8c33462430c5683831e5b02a5fc5a1297d585e0c39616ab130e2cac4557586fa55d2ab7c7792add50b626f942ca58b022c96244a38a26128ab3cc37f2edd59ce3c0975aacb318bcb8a5623805a5962b04c77b2ce5581e1539606a78f03349e3556789f2559aa42c473290908a6194822891a30ca4468487f865221faa01c02d2805266e192899aab7f0adcbda559581be5dcaac3c37f2e9155a601996c29867030461954bd88465cf22f2c5130bc952ee214972ca8f7146cb4954018d325ac29fcc77f2d6d4f4615795bea76718ccb11535589fe55a2955c3f52b0d4a9e1bf959485db14b4176483383ba20ca925c18b27f125ae34c896aa38b4ecc24541bf8a1206fa0e1c509038546961ff924a9d2f1b7ca5e4df380765a0a282c5052cf137c637386429baf1e649534dbf82764a026d8c7b125551b163c786c49b3b1dd41a282409a372ee45c488531775344e15997ae9a1712dc9fa4cfd80aa13241d64cf98b5211ecbbf4b6f8b5206942f0468583b64b52252c03301010c8e21982ee815b037cbe540118022129449088b316de3682008c4a5123646640f68dc10d0a00c42528925114256dc0c2891b233a004472b851909020c8c16780ad038e056cb6e43238d0a129449288a12b6e06640c28473005602341958329123621f402185b7090203b4018832302b65f3ca5c96dd0aee076c0eb87650a9251ec0c083af1bad1a162528925114256dc0cc818508e600ac046832b0652246c43e8045009a46640f683231a16346c67c8d1301da47043424cfb850a021a2fdc59d0bf521663698714894b12940088e57005611ccbeb8cfb1b3a5aac25a832319fa)))) (q (q (ReplayFast.packedGroup 6 0x23e43f497c92fd2105419d83af1a5e1fbc2cf8ee89a5f34bc7708375311e63243168f189b5711940718d932f72565c3a184810c62403cc6487e91b5600cc13e93bd2e1e08e4b27832d0ec60dd26d5c64b0056122c491861730563c52008c46502de0a7c0b487430e8a00acacb97b90022122c48e80e31b2636ac8b98e911d1a3a2c74785191cd657047954e6b806609f4c664dab8e8605a40b780112be60a7c232874302d205bc0718d93005600442458925112a246c8ce89230c2e5ee4acb89b31b5639acc159069253645aa735c7e90fde5f24bf48f1b1ce20cec019827d317136ae0718631201e4b743f4982b1d123a1c8cd8f288023565c14f82f10c8a5f2c9de8dab030a06ec0084dada85251e26d5c29f08ca038c6c997b92b2e0bc49b18dab00230044834948522d5004601585191cd600440158093290a226476b8dad2b8139ae78d8e6f1cd6540616880929b576274a42818f1b5636bc818950106e962768318e6d1ce2061c1ba90a72a03075cc43536381c6119431898c902c64b7269dcd3b1a720dd20b7c2a702d21d0c3a2802b02de3ec47f490f70c96565c2458feb12461b4c30b86f525361fa47f3956131dd05be14f81690e8a00ac232989d0c96122c491891b1242185c8cc88b302de3f04acb902330561fa49b181850376068c80b8fd30ab2039c92581050746632a9b1c465082a403c1d183af202e492c7e9529b8fde0654c73500f81c61194318822309f61054c58843b253505bec4e802b0c96122c48d91991246185c153829f02d211cc0b786f10fde63b46c3c7e92f72565c23297e9082a5f2419d83af01c64a6c6c98d87202a3f2c1ba988f319218b4807529b81c618c427d98c904464a7c0f9416fab2e1bd4c1584df0da2631c7df98e3030e039c0b74d9384e2362e169832092675ee46c58d89030a06540c390111f9a601c2d480f126c505a63a1874502d2364c4ce9597126549ee13e96d924f524ce44198f505e200ac322893322e63a2c74798d31e5609f4c6d927a92671914015808b08e64a6c3f486ed0fe21fbc88090f90a3206d431898f73146166c2aa9501126549ee06e927aa53700f4154802b047a4ef412e98eb25363ca2c75c02b0da61464c248985257a228497498eb2a1f18c427d950eb1eb624cc60c2bb2e79364e0b487450056364cc4e864b0916248c30b98a92b2e6302c79c7e931ed63067f598f3204562763a19006a7e306645914d9382d21d0c01583bb08ca0aec0d983432fd2103c3f498f50c96615c3698d9282d31d0c3a2829f054e6304c4e90f731f6565c0b44e07a7824fc20b4d0f731fe63b4234845d0056192c24580e31246185c48d803d011611cc0b499011c0a381c780815b04fa508ac80d82b0fd264020b4c45d0056192c24580e3124a22544918617123a246c01e86eb01161204239804525b2534c12e81691c0a381c11c823d069219cc3b4863f289e4f7c076976b05a64f720b4c045233a1b4c28c982b11f24efc05487ef0b36081c3188169283241fac7fc02b0c96122c49288951236248c30b90f708e663b4071919d011626ccc7f99011e02056c13e82270a76021ac80c9270da61464c1588f90fde166cc7b8efb19fa5b8487458ff8dd61fa440f982b0c62487c78058fb854e00ac04584732b2e4404369851931f6191424589231236185c47c86f50b361fa43f798e921f163ee6fe8e01053e00f404593bd047a3bf412e95c129ca58f447e81c702d2166ca0c9080b13b6304c4e95970c960a7c1a181b32fd200ac24589230c2e246c8ce87e930561bd426c86d131f563f601e827d047163eec0d93df04fa0b249458f14b13b565c0158743313a122c4918617053e06cc1a197e90fd21bd4369915ab13b0a7cc4e58f981c6088ac60c2a731823f92c7bc63109f61782c60c02b0e860a9cc7a864b0916248c30b829f08ca06cc1a197e9081e1fa4c158d93ab2e364ac15c6d30de9364e1978343036663046c9827b04e20eacc1558f59b12362c7f4981b03660d0cbdc827b04e260ae957982b06e963ce3f886fcb1e341a40c99100b1df18c427d85e131db0614a6949b3808a535496c814904ba08744d98320aaa30114aa858eb9dfa066478d58e98c6213ec0da85e0b1cf50b437a55c191222294ae055318aaa54c49df58e5865a0cbc207550f8056022c23986d30df24af44bf8185123e543caae58e385520a6a9f1c5a327c5638636998df8fe2064c95e58dd80564b22c6dc2a92db163660c98098b1af4ba46fd94d4b1ab119415d928b05920c82c69c2d125d163463f8818d2579633e3b18672b19b5c3cc5c42d18a32011444b889b233a224c05491b305a201a2c64d8c9044d632e1998410b19304dc11158c78da21b4c7f593d11fa1631636993ecb1870aecbf558c1b0363faac5fd491030562f60ee9886b177138c308521f82b6487ac5cd19b28455a4e0cc9692b16f1b4c38b49b3838e0b2405342d1825210ac16889b2ae07226448e97bea85f0b24b818224a84300ac0ca8559284250bca0658b580b612b2a17c4df113a471c44d891f285d62ce01585db0bc215540c297dc8f4b1e943d38712b16316a40d785e0b15f12dc8ad4e2dafc638b29b6c29d273a4db2a73c4fb0c4e539ac3fd87f0b2551d60c3988f28e962b602780c7234162ae3229812b1531b4c8e658a78c96629ab5bc02b0c96) (q (ReplayFast.packedGroup 6 0x5644834430380221484a758737002200ac3578303060a192c93e4305802214843a180cd1d0e3a249f09191017a0164958827b201d0c0e35780110a421d0c066802b0da66054325830323225644b9680bd0032016402b81d903c60c1415d85bb0fe25a4cc689097214e1444a8745bb8056605432586d308e6380c6d78dff311616ea182c8430022033435783032e5a148405e81e3107e464402c80132b2200acc0a864b0c8a1d0c24096d92fe609eca348e7f104e135462c4303805660543258645002214843a1847320820c0c18382c9019a022c71980b903b20c146e887f128d6331a719c30d2db10c1616486d3011607640ef80b51ba251ac1828dae9ba31b4c7198e7f1ba24f142d0984f13110c16be58465019a51ac9e58cc7065a0cbc3f4841086070b7416d8521019a55240f2862d002661cc182827b06065fcca345041859200acc0a864b0c8a0044290874308e60c1c82045bb8056605432590ff21f214542dd5041819a46240ec97e32d161b4ca358cc70fd241043f88daea0835f8c23297cb2fca0cb419784109b5f43fc84094752081331e3699849257a25ec49c93c520ce061c85646af853e0044290874310860334375802b0902331c325848b1246185c44282d723225cb405e805900ae078c41f86eb27be1abc36886f4998f0b5c12246afa78e4f7c3eb829508ca1b9c12e827b065e1abcb83884510a61d5c3398cc6848b033429080bd03b2071c8c8805700b2004c24093c7048a4f7c3eb829509ea1b9c13d832f2e0e1d5c6d78dd10ce622fc1208e7107ea18c4c5253e185ae00429b1c7e931654b363f89848a58f0aecbe5529b871259da4bfcf0f097244d22ddc7ef0056022c23986d330924af44bd897f11f2247c2dd8488860b1484066954903ca18b4b9681ef00260164b6c82dd306208fc1ba83050722089293ed1c50da20b5c9ef500fa78e236623292c68faf03349e3846505ae0c82008c7370e8a004446c874324fa458c07187d7096a00ac807969321ee0aec13e83ad010e5b640ad86452842418293ed15d097a3c5a807c74311b21d14807914ea2e7469c78b50fda81a49f4a0148d9ab2e00443eb8743201e43f43f7917301c612d401588d904fa33f4043815b2536192c25b9421209d4a6e8ad905b0da6611a46cc7ef00563c5446c86d3308e4af40c78ed124163b7a8b9c4bd22b64ba48ca9848a1fb43f47868cfd22d74524880c4b7226543f625e9148a01f038c3eb8011096a18c427d934309da146c834803304fa0eb4999808702b643f43229101201e1bda880c02b12fe261448f88a1091a4f8404c50fd847e5b6415d986330c141a683490fd096e3c1a87ecf1120d312f425c9136a08b146428b915491b33c5446c8f0ea03b1fbcc6e4d8b8556362a807c6d3315e44ea794c51711f1236628a88d89db31fbcc244e8fa47a08fa745c199264939be15592cc9a5f60e444f47d781c61f5c349829f002212d437584811cde00cc13e83ad1b0e4ccc11c808700a61e740ad834b2f7234ba737c0e300221f5c25b84bd0c961a4c153829f096a1d1437584811df23c5c78382450a363b449a18f0d280647e494d47d7ab2e0a9c3eb874321e139ae3ce94f68faf1f5c3a1829f01c6119437584811b265ee46978f108faf00443eb80e30e8612d425c808b0902401c82d915b226e146428d93430af245242ac81952b6a2c742cf81a3213d38062708dfda38e172a499c08b0b42518ca5348d98fde1b4c04584730c3a1674a7c954f12f6120cc15487f8ed620623ebc29f0e8a1bac2408743048b5fac0d984650686103c3ed832f01c6606cc098d93075609ec3ca867310321d8c31898c906e905be413871682d30fd414d40118022267439b816f002205a43a1874500561f5c8ae893311b21914178802b048a21fc6c3c27d2da92366015848b302a2494c7894fe90ff3bf4c708f28848b00ac0458473008a4ba4c6b88832c1e225c07c814d0c9203f443e94e5048a21fc46c8268926700ac83490410a321fc4b49950f20c51f5e80f8fbb203a63847f4416f8022267415d8465002205a43a186eb00561204bdc816f01c6364c69787d7030a06ec6c38099112e467415d846531ae53945a4814904ba0c8429d942e8faf12043758743057600ac008816f01c65ee42328d931a5e05a43eb89331b0f3b5cbd68f1a92674ba444b889b233a224c4d947d789021bac3a182bb00560044acb816f01c65ee42328d931a5e05a4318900f26c64b743f497cb02921914c6b98570da63ca20b7d597057600440b48743005611cc7dd901d2f5a1b4cc0a90110c8a06ecbe5893301324af46c38896802305a43a1874502de00443eb98ed2b2e0a9c87b86eb082a534c6fe904521f937f6015864b0916248c30b982b1b571fbc87647d7854e0a7c17886eb0056022c24084731c0237f4acb91010da6146407187d7030a540477e803304fa4ef411c86450f3a53dc2458673010e246c23f863f0a6214d4a7688f88faf41043758415290a43e220ad5610c6213ecc7b85dd0f2e206c3eb87db31c5004600898ed09021bac3a1829f2f721d140b4816f0022038c2328d931a5e00ac325848b124a225448d919d1246185c4d98dab082934be019827d277a08e41968345319e39aa20ad5970c960a7c0458473082a3c7c796929b1db1105623280e31b265ee436985193056) (ReplayFast.packedGroup 6 0xef46504ca3865e0cb41e183d5191d325e197832d192e328c1e48cc28cbf197ca51543380b6149c23d980d31690ece32294330bb506a607683b303515e2615392ccaed700540c1570d8c8a58fab85c6410d155b8e3ce8774adbf19a4a7643418682199c11d561b85b662a4000982112f53bfe77f892caa6303bc09154ff84ba5c02854d0a9113553b60208501092d528601180691bf654e2739c5071ce5518e2d297baa5b7011c96d5455808e50862889788a82753fc4c253d7a39e514cbe853bf8fde60aa3ebc2a90fad4b1ea549428a4fb11e401a92bea4f717ac3895267838e4dd24aec7090bc12316462895ca2db1dac40d45b98b72121a881c98913162474495848b00024fd20f7c52b03dd43ee7c184b71f2143ae0199040976b209c5da50a9923e123284bc67716a541fe0c3907e9d2b3a4c74a8374a10726b49e6876b0eb215f2182c1d9060941ae3ae9266a0871dcc970961aa04f409c0c68199205d3bfe4c887129d3b16fc82b4e73902e62c26dac6050b252016402970a93670aac14b48bb8ec222ea4d6c4ed09c64f3497b85e091ab060c0e246a98ad603bc08e46478686518a114c229212e5084114965100223c4c01580951136247c071848b1126227c442960b0d321a8c154869316aa1d14354441584fa00cc9eb8d86879715648a5434583ba18b4111426789f64f8c313889712365efa114c22924fa508411483cb2ca2004401581852cee52140c9818704ce43ec84180ad09f618c439b85a921d6440c2ee804d0aaa51549fa4267aca208a406e829f0d2612041a2422987965944a1080111e2600ac20a80931136224c44b919d29a2191c3228473053e0044045804529ca552c12e826704c208ec6da94852296038c01580931136224ca6a814b08e6022c4d68045112e259caa59199233a155414f80110c6226cc0d282291ca6428446a81cb09b526ce4d9925f0bbd36d601594d5002236d4acb906b0a3253e220ad4ed00223a748218045030a004401584150326061c84180e30c621cdc27d85a92206177428c9530882b00440158e7308da105274ec0111d3a59dca42914a9d3b061414f8465002200ac739818721423a74322848b123624948ce889501c626ca74ec5a901e2119496380e30c62058c1134e7381c618c439b822704465b7c8354dd184f609c41ba4ca785aa5b8a1e5c03d053e59443498481079603740ad827d24f663f482080870c8a0d24a688673030a1d8c70394a087970a7ca108e9d00225c341e58f1329a2191401e8dd129c90f2e00883cb1e3a066477f43cb802243cc02280e3030a00f414f8011005612040cc83e107ae0f2c0c68e731cea42a4acb80ed2ed645b4a4e8519194e1914245891d277e1d14924853b172d329e076803d047a090413883492826208422e83b5194d5c36a10829f1d3a06d43a284149d3b00f400881b308ca5fac1a1970d2e02103c12e82710fb63a74bd38f13229603b4a72818f21415e9e0918797285f1d1440c4e9d836611941a1840f31ca00440158e9d124a2254a178d3f01c618c411192dd08764ababd0c2232dbf1464b6f570d84fa5c02b65d4791242471c4598559117e039cc3c81c72d96040ab72c05509925e9ab6ac0f303015a9e00f825506e9410e8219485032643ea821d04303324192b3bc01120b958ee07e8488a69b16a40dd83af2c760604402881501e64d3414d567580aa5f628d4c18f2351594639e9500a7c7147431393e2a52b4a54ba38226a9f30e1c022928b0152091ca7c562d806260b4091833106e957ce2d181b52f85570601581992fde543aa92c1b308ca089aa87c7f326495406008874322b1381e0ad8e06a9f304a42159230a9db0044789527da4fa534213fc03d04fe4f62a75c0ed033e046aa50c53b044d4ede0c28555276d51ae0ab9422a8c7122c3229674a85f00acb80825d2c1550a640b85070e15509e3b28576a843004480453e1831e3b7a2fec5190b4207342fe53cb904e17e29a3c8172d4d49f63228d86a28b0aa413e80332082361c11c98050f3a19cc3b1847f0ed218fca27829701da0b54b1650ff88f6509a856d4970f8a1e3c11f5097b126361a833c75f0f8941061968238868b09f4c0d834488b30b5422c8320a01f1324b72434584fa00cc6c397b92e1e08e419683450ce61d8c3b7847f0c7e508c9dd801f27a2594274ec48b0c8a6302744c1af2e1939fe1558cc69c6746d43e287910bc5380e01e983100ae4d1a6e8c25d27b136be1969894998f56cc27a952497534a3c41645bb8c8a5b62122c8452cf103264129373109a213c5d44011802216ec00880cd27c2564412280c90e8a45ca357c5d9104116ee9f09310860b068c10e4245ab2e0324122874522c5091612280c90022033401582db27c21d0c2909191017a01642dd827b0e8a0c122ddc011019a403a182ce8d1d224ac2181c32f05390b6e36993b4848b032400880cd053e09149f0852123221d1405e805900ae3a6c74e81e30fae09ec1ba4245854e0a7c0648011019a00ac23986d327c25644b9682db0a4202f40ec874521ee236412e82450c96629c24590992f424512122c29f0e8a1bac12242df8a2a616a16dd7db04fe0c82064c011019a1d0c18182db05be032418242db80221484a758011019a0c0c3a18305096a41a416d8521019a5a2c8c4805b316a12bc0ef94a0860b))) (q (ReplayFast.packedGroup 6 0x654e3f28774b2a31e6411f594f8ada4f22a03c5a9007e15c497a920d0402501aca6c5ed21dd652e115811ab2930bac1769468b28f1b4c28a8714b0a311d4c28590388f213e497f48cb89f2037cc81465f80aa4682329c6530cbd0e1e2158387048e052c465594581de5012c9bc52d326d5486369952129f5650ea229579099e00d41178082b2830ac4a2255f58da657d2a3fc2cf28fd64fe3b7875b0af564f648d89271a1564ee25a9484b273146c2609342b26f4ae437282e9003613dc05e943d25dd64d62aa955cb26715c4c98c03f2d2964be26692b4aa371464a8d592d8e7a08a2a2dc4cf28b55a5e3919696b25703448c8592989565814a325927843e088c1cb8162904714840678822b24b1814a3242d985560b622dcc64b0da611cc94c891d11fa16e4c1558a78fea43dab65c02d2d9560ee157829aabdb15640ca95ed28194fce196838f25614ef60ad81b304394adec94822880eb14dc03a51cb832a472ca064b8ba92e046a3b1d6e127e6129633b86d30a221c521f6c40307da0a6a0acc2e91f2901d695b84fd09f613e427f84e501be14d4252815b02b20584c92876300ea0c3412e82c9277a2e2c88990b91eea411c15281952d912e2e9de825d0af260ecc938b8b1bca43248658f612182629cb1290cc971764ac5c58f42b2570a94a42905cb24f43ecc9382a53251649e86484b7218160ee9de825d05926484c148433087e088c0c2983b21f6649cb6490a92192192c62d591f9ff612dc803583b859260ec7c18f931f22586c1738f94b0775eb4b649032a77b43148868f8d229645248b5979a8ec7649401984f909f612940ad81610a6a13f427f84e909ce037c2718083009e014c9de991f0e6a00ccc17876330ba60ec9dd99211bca39541518df6b07710fc21c88d504451d8e1738033305e4eec3ab87630ce64b3a9e1d83b04794ef6019853501be020cc9284fd09f260bc2528161060e4ef411c879d0ce61d8c9e15929a27212dc8ac5925894a056c29a84fb09fe13a427380df050a46843a198ad0e66138c029991f85de10cc21f843904460a6c0c182af03896036393844110754e3e28c88270d01138e00a80190105129629a80df010e0a1406f980d0a6a021c18692b709f613e427384e3094a1cd4393991f263e00c400c804f00a24cccc92860f32525f3c08e81f303664e3ac94d427319e60a2c93d6c9219564963d88033010201449dd99238ee61652c8fc53501be021c252980d061a4adc27e84fb09f213fcc8f8033266602040289923053e5f0c9dd8de51caa0a946af5923b24258947138e491c76368c7078d5b096e5eb2c90cda71c26395471e8d5f1c9a192c87e591f85d2129606f980d0a6a021c186824f05de013c252591d81fe411ac06c433087e0892960c43905354adeb6987af0992138c02a84ad09ca037c8d080332666020404192c102b24adc21f8441323a18b4c06591d89ce138c30a95ab32371dbc8bb5919887e0bbac8bc43f2d89330e422884b198564568a791170ab24182854d0b9218a15648194c5d86ce1dcc2c9430986120e54c2e4c5b805642a404c4c5798b6315c34d8c5cadeb5bd48d9591380625ac2c88c06b321f53e4a6a495992b21c4aa4fd66d00b6148425791892322050ca4f95aab21b02e405e801304aa4abcc3d9468b21716a40d585dcb213186cb7c41a98b6606a2069c1a101a557560cb95d492cf00944b34983854e064c4c157a38b5e11ecbd154c3806e530ac83d19d2379641602a84af2f8e020ac80c02b08e6022c2cf9900b033189cc0c5903899e5ba2af9c5712be5640647c8897316163fe009805f28de125ac7ec4cf2d450b4644b919d283a0b42c7dc6d330215a8e28e96a2b1eb07749d558f1913262c2c77c645281563b6067968ab1d74624af086052cd9639e0118098b1cb0cdc0cd88c711e1638e43b86bd0f85637607d93f8b06b214cc1a58db866a542c13558d386fa03fc19c58d18d6a1f0492e875b06ba1a2ac20c6bd23b15ed63d386373081055e2bc80ed304a509cc6791e900664eecbda811702ae60a411f801f0f364caabdac57901da509cc6791e929725ed2a13c757284d633e3b9875f0aed510e33795789e9b06340c98fac827318747c64137826e04e405c4f3d9eda3cf40c58f4c8db721145c3464381922eb20b9c6db0c8504f61b7835d02c5042e09e81730216510ac66d59721e9632e25b91beb18f11e42809564b18302ec21f80b8b16b1f4c1d258b1831e024ac57c18d05420262c52c54f027e03d2bbec0452ef962763c887c4b12b155424c5893865e54cac48c05b0a4e12bac45c32f066207640cf817ab0c71d7c3b9832d066261862bb8122a38700c48e1585b902e626ab30c32d2cc15f9616197e4b0af069465057eb86ca0d8cbf5582d85920b3c74958158a066052c10d7d91ca1605633084c3092d5fce36f8302afdf0b24c4857eb8dbe0bbc18157e5865e0cb440b81bb082d5f6e197930c9d270cbc9778e9280eb0cc4038c07500e2007abecc32f1d2d5f4615b97cb865e574abe4c2b12f870d941b1832f052a0a6c37282ee96eb0cbc1968b6d96da2dd41e48b86af77137c2e557a7a33e56daa99c2a90529540ea998896a1d70aa48755387865a540a875c27d21d543fe19890fea4fb16bc9c34cb1809e49f2651c1af194316a4be04c97865e0cb464b8ca31962) (q (ReplayFast.packedGroup 6 0x669a6bbc32f1cfa36246bb8d469cfb0cbc7468d69266a227c44b8617233a39f437b4e8d808a0cbc132938b2dea0bec26c953f11c5328e6e78ca31cdb19141b2836306b20d9c69d864b33523462651c32f1cda35a499a889f112e185c8ce8ca31cfb13649c5928a9cdb011419782652cc21364ccd4dcf8c8a362432599a91af9328e8ce86f90fd2598474694250fe239b46ff84fb1946373cb2d8e7d0c4e168c0dd85e0acc31914196864b047660c4b3099a9004236646a88e2131be0abc6f74d77a71647525bdc35906ca1cdc399828d0e5e5f6c6bb8de91bce352ccce804525d2227c44b889b0c2e467448f91cf1bb62dec37b864533530104c184b7b865e13645bd4b3b967e2cf434a8b3aa76b356c7138e0f096e00ac9da59a7afb65f0acd2c69b15fd668e17897c8b34306dc902599f807260c2ccec7371a1d666e9c596f496f74e2c8d9497d8fe2112c4be86fc96e72dcc1de8b7ab0a736546bd8b7588962dd2943c89f250e185c2aa98530df918363068443028620f43b58598b33310ac094888c902319ac408598f80a6020a943c02b250e1232bf3c47d08f213942f0857e966716f45994ba796721a745d34bb38fce4caa58fc7ad163d2e8e5cb8bb3093e2e8ab9ac84516853d2e1c486a70f753a0e7a78f7703163cfa6e6c7650af52cbe0198b2e96f3062c7a5493fae6a5d923a9d98f2b59157e4d389a112d224fc32887530abd2dde27f809e966316a42d280f4965f09cc11e4b1fb0e62c7a499c51712652cb601996d901052c7e3d587b1165637347418b1f165d2c8e1b897e6963f2cb45988167163e21445914b3196f621445bb4b2d965a21445984b2f96422de40b38b2eae3f3d0cb8f8f8cb32f1394279870ab32b016405c43a7884e0e9a0e9c5e703a5664e4d187b8b32317c4217973ab31f26a44b08624b31b1ed4991d3230c41662e516801eaddb289400f568789d65bb288ec503281531164258c44a0ff2c8c592884516413ab61c4824704d536be1c4964a981f13fc0504bdd90a2211c6074bd997b22f72622c7b5182326e4a5d4b9f9dc23ab40c68efa966721448a74b2b973e2e9459985eb16552e962f685f11749302621982551b5d04261c881091889301e4258c10980b301460388451811409e0cc818d1b913cf627284f10bb923ce4798f3d204e065483f4f3d91e63cf279cc1952075302e2fb9686973f2eb45cf85f716592fe684590df031a3dea5fbcbf721ca43ca5fbc7f30fe244725eccbd90d361a9c5ed4bd997b21a745fb4beb97d61a6c5f84bdd97f22f7434f8c0a91e7662c4798f3903223d12479c18911e5662e0c9902699e72e543518b34988b0d2c3ae80f49887064c8244c4198821a5c35286a118893106620869b0d3e310a620cc410d4e33cac6bc4f30539300e2e185c115b5300601198d697af0c3c14b4bd397a62f565ea8c010bee30225eac5f10bda300a5e9cbd517a617ac5eb565580b25952bcec5bf21d93df67be82a3054a3d9a08ac1152f396466128801e8167093c05999189207107c48155a9ab5212cac87c0270a2e5394a4280931136224c44b919d0046643ac89c15b32255fb63f797eca7a71fbc99246e3895612b431e82590eea51bc2d986e327a558a602d851b2c52564230cc6270b46033c0f2972d2df61864ac594e6b31303648fd54ad804e52b497459878ef61ee2481c2f52316240c22759858fba20e29a3c1c1268d660e2aa81852f7966062ac95eeb2ff00ac0cc94f4b2fb093c17753df80824f7c154989909d21b9ca0296410eea1e7c120597bb026601c07a597989823c1aa09c02b282662a2cbbc59b30a15b2e0c596caaaa713a4aa95379a3124de405c59758fca513acb9c47b08f21352cb8c59f011e5152cb7c76f0ed216d2cb6cdfd13015e6623d851b09ed5e5e8349110895336c400f84a9028a165aa91c7450e864972163c1bd058d537e0139796900320048fd481188f2548ca6f48018a7e0492380c8010e022044bcc595da9f201a2cadc51d0c5a079406781ef017a656ccae8594a893008ca2485e4b2d7076497955c5819e5712cb4c03f0cb2125ac0ac03f3029659e487981d920260728cbc43508dd2316a5391972cb517eea1f88c50bf565960b18220a4371e5c90d596389fe5ba2adac08b0b3a145cada55cba7ee572cc3c59618dbe513abbcc54b0a920602163c50b058e5de2cafd8b1031e5a02caec76b0b56603430a595b8c22184c2d6980cb22f1e6c2bf876f240556ae12382f304d14dde1279916a4531ad4ad54457865a0e3c1ba4453884e48a21a6c457069a114a94bc379252e560a6d5d3771b5643ca9bbc7f126ed0ede1db936cb24b1dfc9379516b207224403555f38a0257ca262c035098a0154042545b89f2516a661c84d198563f61c1957cb1c71404c7e561b896e586a22cc2ab08b1364e1548d9291a311d446857f184ae5fc2340c5190d01634e28f9902b16b0e64c71520981da48229c3c041270d62b63c598d2b03b10a4c5a56a389f65a8a1a0c2830681538e2d594e2adff134cc5654ef80a260729bec0c726f90b6637282d8a837050cc92413f827e53ba055c5130155505e0e096fe91eb1e8c47a45298a52505a326c64d2835311e0478c46a72f0b0c9cb55438a22550aa89c4f52a2565663ee84f6b1e363c44525957896e08a2caac1a1261557f6073818b2bf9) (ReplayFast.packedGroup 6 0x404a8d548ee71bac349836506c60bbc1978b630066410414e86d10ee52d8e27f802f275e0354c1784cf092a021c0898d4e96bb0d941b182ef065e0b3cbe197f3053a3a4c36897c90ee71a4c6b780332a7e0abcc1786451c0a133c37b92c5130a39dc45092b52a7236da357c36506c62dec17786af0ee65fcc6c647738d5e029c122836506c62dec177835906ce1dcc13280452cc25fcc74a47738d5e029c122869306ca0d8c5bd82ef0eda1d7c1ac8d411a7a0b3c39d883b0f863514116c22d0a7614fc5b18b6710962da2357c0a7048a1a4c039836506c62dec17797c90d5e1dcc6a08e6d19fe239e36986f712f626148ce88a1237a000404a4773865e099402294df2cc238746b784f92f1e4ba471b889f0a36130430b84af053a004c368935e8d5f36446818dcf1a8e0b06974919529f5029e6c18b7b25c21ac4039953f16f64b8439c873f06ca0d8c17780a71a820b3c5ae40a786c62dec970873f0e7201cc1b282ef06b20d9c19780a71d2a3a6c1608d6f2f860a74368877285834b84358999e848b2dec1b2836306b20d9c12282c10e7e3a1c6c48d3b283a229444c92e92f9235a2160c24500e60d941b18b7b05de0d64473853f2fd6343c2378d830582350416786ae85831d7c3b6881b014e3a6c5ba8e04814f0b3c05382c105f9239e122807316f61d7c1ac88e71b22362468187391b1a1b4cbe48d470046025444f86170dee19143e286ce91cf0d8c5bd824506ca0bbc1ac8367065e239c16797c32fe60a7474a8e9b0da21dcc9c548e7848a0d941b18b7b05de239c69c873916bb343c35748e780e60d941b18b7b05de239c39c80a705fa0b0472c4b5b89fe0364b7742c1a83a229445588992532264497482c10da61a045ad8e8d1ae52d6e424984885833a646b6844b007243cc160904091cf2decbf987468ee7350401192c90fe20abc70246af9a7a35143b6875f06c60d6468a846f1036325a198cb7b1cb1029e02283630eda20ec1b2835906ce238c4709299233a507405391b31d2a3a6c0e384d90a2e509474096fb1ced0916031807306ca0d8c5bd82ef0ebe1dcc019953f20821c1c19882451d0e36243a3982f1bfe0b3c27c84cf092a239c357887310f2037c043854302b6082c27685e10af5239e197832d01be2d6c1de8b5c8d5f1db43af832f065a319c63683c9078e31e43578be2848b0d941b182ef0eda1d7c1ac832f065a1cfc35e846f103609146108c2318ce31b463b8c7906f61e144734c21865e0cb46108381184e31ac63a8c8b19120ef43bf86b8984f0e04197832d184e321c6398c6904920f0c3c298da984f0cbc1968853306a43dc1e18c649843308461398351851091612282f7185638141678d7a848b0d8c3b6883b065e0cb41228cd1193a334c6548ccd18760e243bc88e787921ae612498da848b091435c8b871996333c2a0871119863a6a35cc247065e0cb435c8c9b194a0dec3c283c931b51ae63bc8ead108a237c4d5975c848b0cbc1968c2d186230dc61c83c904890cc60398033055e4102039c32f1d2e01ca116c22d0662312c63f87070d2a31ea198c6970d36313c3838c84845b31f46268c870e0e1a84641407396f60d641b28331051a0d8c17786b900e608b235cc6b9045e5f0a35ccb7b04ba0cc41ac8365051a1ae4b698c2f2af2239c6f58ddb1bd2586c6ee48e7aaf2365470495f93152586c4c28d7f11ce59726cad57906ca0d8c1ac83671d2a387471b864b096e2e4444180d51add30be6f38e871b1230bc718433196f61db43af836506c60d641b386c90e7e1ce441d83311d2a37ac74d8d0f08de206c7028b7508961fc42a08cd31986333a687c2af2f85325e22587f118f10cc65bd86b90d821b2c39f8739050a5e4419683310a3612bcad08c971bb6343c01382af1bd21b4c8678dd90fe24b24be48d4a992f2dec35c86c10d921b2c39f8739065a0cc428d84af2b42010c1b1876d107609741ac96612fb61504157846f1b2a36343b6875f103635ec22587f1192e334c4258cceafb759841b1876d0ebe0d64157846f1036614ab30c2cf0a325bd2198cb7b050a0d941b182ef06ce0184116c32f06625f0c116829c9c1335f46178e08abf336346178e348d731ae497051ad9bf646b2a9fc03330614e2ebe48d6ea387112c17e4d4f9a9e37ca8c0c32d0662470a746c6f70c8a667a73ed851112d39e647683349b73244c4d187bc985f013428982cf2de917be2e087f88bd317a42f7955a98570cbc1968c2f065e0cb41e183d5185536ce260918096f72dec39b8de09b53275cb7a8043257d353e3af8773276215ea5bdcd4f16f535de42689f29a9f5f6ccd14b7b8e6e2dec6f04ca38dee1914abc4b7b96f61cd439787372fb61ccc28f8d4f04ba328a6a7c0df0a3e35dc1978d4f1ab639f46d48e791b6636e26d4c76d0ebe147c73e881901be3a3444f96a12a7200ac6d48d9919461fbcabc822f16ad3a3619788e527160bea6d9c1951b6539f606f9343099e392425a899d1c1d353e3b6875f06c60d6419683310062056c08d8185036a06cc40c846f1cfa35cc5ba8d4e9cfb0cbc6d9d38b2d9135de6b68d8d305a328c12e82fb11c6238444c919d2a7257e4b3a8db29947037c019875f0ee660bc267939b2686021c0ad857a96f71cd439b97db0e662decc10835906ca0a346518d771a8a5fbc4be8d15055e))))) (q (q (q (ReplayFast.packedGroup 6 0x239a5c1cd8719fa439c652870d19fa5b3c87890e70cee09f40708033055208e420a879d09ae53dc5c18bb1010e14ec3a28ba710ae43da652c031194a32a486d84cf256a4e6c2aa8125119643bc87695790c8a097402690f3196209f485a4cb1854a59844c090f50e6a43da654cca9050a43c2654c27d096e42d48df979b21ea1cbc8794ca582b600c49be8fe501be021c03f8ca500aa071c65490e6994b056c018808726fa3f9403f805521ce133cb58907d21b6134c87884b51bee37d465281cd21de18b410f8225030a4f04a6990b521e646fc39790f49953133c86d8ca582b6021c25a80312a3e229444c891d2b6e4edcb554ca3834e530a64ec6df0a1613da64dc7d1074d325e28e853909ed31a61278c690519321ebc88c8699175e4427c847900824b3cc1f963f2af2152cc8c828c99130104a028d9c990f146c26096950a8e15242a584ab31a65e64bb4970a990b606c075982899071ba41d8983a81df03bc01e81c1068615ac0914c7f809e4f3a63ec51d0b5613da63dc4bd290931e636f85031d2e19bc020977098ef13040924c7584ca5bda636c517059e209c38c4c6b808a537a634c35b05dd1a1e02f8687095d319e15c922098cb14b462b4c5d808a582c45191bc93031674a1887ef0c3a55344c04c578baa17442ec88ae989f13e42668496989b1fd44aa4c4b811a3ca2620d8eb293d30fe01e981e98770c942108c39a356309a61bc5c107be04042b14c3587161de4b9b4c31870a55f24a3c77d1816251c3dc4c2f870a1df4616d575116e49e21a9c0fd10a655b41a9958898570e643e149178b82245cac2443f887e50ea614c43f304d309e3c283d5066930963c897aa984762b445b9572984304b40a94be380ca053a5bdc7932e452dd63bd87ba828b0514b0f49458f1259bc135475187f654aa2b1c783066e23c44458945136e158c3a887f8851700540be427984f2014c028828a84f30204041827923352da62e9857696cf12e4b52493d8da6146449e4b63a1d637825aec15b04fa021a3b6d19f2ef91abe0dd996486630b5cc49407385de0a72010c6af0eda00846f3873f2fb237a4039829f065e0cb45ae823b04825684365833096bb1abc010876d1bce1cfcbec8de900e60a7c197832d0d821afc11c8013066300e46a582a7216a5f0c14d852109d20cc406796f90ee3081c05c402180e60a7cbe5807300420a94c1040218ee22d74039829f065a008436082410072356a010c77116ba1abc039829f065e0cb411c823b270e008401c86450d7a1afc3588d511ada33fccd397c3052a0a6c6b7989105921b4439f8d551ae6144425c848b1246185c4c893bf0dea4ee49e28d61108a211c6b2862719b52d763578073053e0d941ac8b5c8ee31db4039829f0066410414297d91d0a0a943b88d688edb1a4c3578073053e0d941ac832f2fb25f0c14d876d09e65fdc146477180e61abc14f836506b21dc25aec28d0ed91dc63b6944505191abe39e87430d5d1db63b8875f065a08e411d80410ce51abe039829f0ee21d7c197832d0d5e19cc5ae823a8d5f01cc14f832f0d5d01ce039982086631db43af832f065a104420781bb103101ce039874300e60aa437580730ee21d7c19783310ce61abe0208b628d574b6c33b84bb0d550cc603983310a420cb4be943318d5e0cc25b2c2c90ecf45d4974433186620104039832f0ece2d8e8208b5d861a0a523b3c2a900e50cc6039873d0e862d741988e8522261d9c6b68b5f897a08a2198c0730e8639245ae83310da601cc3a2832f16be4fb46a88d7d1c42008c9748519008a225c964919d0fe246cc6f782c905760a525afc75f00e61d0c39e87710ce60d643a287c316f64b845ae8d1919fe192c11484b518820c4c62b4b5d81b601ca3b3c73d1a791abe8758073afb201ca181cc35187e2124429885519dd08b601198a080e739440398b7b06061cfc357822d0606356c39f8b7b1cb2378403986d30ece32c49da8e488ee700ac16d47679c92389cbc78d228d5f14841b3805b31da410a181ce6100e6033c357876d16f637843af83030c3614ec316863110323174b3687731c763174b36808b06ca0d8c1ac8767065a1fbc72c95f512f626044c291c7114250345ae85c50b9261442aa81851a3a58b46cf4b5d8b3e167469995c31b951dce1b287710d22317499a889f0c2e38ec76c87ef174638da181c073019e2dec3a3832d0ee60c0c8c8918f00261afc365823e8ee71abc5bd87471cb20b2403980cf06c61db45bd883b1bc21484369877313124f145ae84c732b639025aec0cf0a42150c9a184e709f24b4c733901d1c2d1dce36988992532247497494252bea5e243f487730a864d0c03a8d2a8ee712d426984cd1a56345468c977b31351abe1168d5a848b25ec49c84a4845b4c5c03940a7804646b404a40739bc201cc1b2836316f60bbc3b6875f06b20d9c05382450d261abc6c18b5d0ee62d7c74a873b10761f0c1168e9a96bf1dcc5bd8073014e091435796d31b062d741b2836305de2d7c349875f06b219dc6128c4d1ca21cec38387c319061a8c6434b5fafe638d23b9cb7b00e6029c12286af2da6360c5ae869306ca0d8c17786eb0ee614645b1802f01aa2d946d4869f305e133c5af4b6581aa2d925b1c6eb0d261dc43af8b6316ce19cca9f4b678da6328a5b1c97b130a24e4c8388a1094a) (q (ReplayFast.packedGroup 6 0x2f064348727192e242a5dfd80d107631cc3908cb3136b1e9c4da4337977a0c7c21b8869042a14e4202840307d60eec6fa821b177e2f043bb87590f221e3cc06883b0bbe047c3868bc3066e2f9c64a8c8f191a17043b4c0fd20ad0cde29c840307d60eec3b48bc5066e23a4478896f11122504126957518dd0cde1be833724f203ec5f64bc590d21a4c8f9476986fa0c943d38cad18e249e4126876897871e442ef8c13182e2f4460e85c101f6415a5e0c86907321f125dfc39910d210dc3e287770eb21e4441d872119223064657837d18592ef629c83eb063e10dc43482151bea095c5e58403080a086c5e08bcd177a2f142e08bbf0bbe047c5e1810120ad2f061cc989c84af0c7c21b8869042a14e4202840307d637d412b883d301a20ec2f3872104362f1c5df8bbd179a2f245e288510b822f8429f8bc097c31a6c9919516978f1e8c1dd838b0a7e2f1c5f58be717e22f447108be0978f0e2c5e381291826306460a869b1c092f1e1c58e1d192a323c3bc88510b824c8c3dc49b5849a666212bc53907d60c7c21b88691bea095c1bf838b177d095e2a0853907760fac2018405063e10dc4348df504ae323c5f78c171c6e2f1212bc3bb04ae26d45f38bf510a25a144d088eb2b0d26d63e587590ed630d45df8bcd0efe21442e08c370ff22f0c4da88ed13465d34a8b80f70d361a542be8bc1091e2f1a3b4d99911d1095e3ee87df0f961da43ac876b07761eb40108dff186a2f2471a825726d930d661a8c1d192a38de0948e1d8efe49b26ffc7dd0fbe1da43d18be717ea2ef45f88bd1064a214471a96850486095c70e899e986b21442e08c348e3b04a40e84539863e10dc434846f0e3a1f7c3ee876b041e080c6ff835f04364e3448585390a66184427b847b0b2938d6390957f0d2211ec64b4e21849a3882718d2530f7538861928129254e385c4cf80fb1c3b66645f04e17a54e49440a8471d90d210dc107980d1076080c6ff871c9c13199c6b0471d8e3a0a72702c77f01f649bc9534dff8fc248cc8c1883b0dca4bb42d7801d192d37d61c683fd08dd37bea8493609bd7140ccb448d7883e091c1c088d69bd3320c6dc4de7a83a0b3c28c95069bbb08bc14b4c55806a4e6a628cc5118a9376e27684e70a8530a61278c289bb34f9490693d52489373e01596a09b970b0c9634db9a7ca03bca024db78b4e1f642f14d9d8cde352a6c4cc832d7518ce319972e9afb210443d4665a3b25e4cb3146558a0200d426893eb092a19543328569274220142f0406d830e065484d806d030e00a46be8d891dbe0a9405680df2126367425a84d3099e427c4ce90849b3b13ec31896f926863f2428f96a128fe428a6c4cd7d030e01b40c9818500423b7c83880111b8e41f484284cf1b1136368ce86d311f2002c8de4cd7ad9e335a6bec1870326061483e80211b8e35f485042598d1e48bc12c919080db061c0148193030a318c6c6907d1b3a13ec3188fc92142033cb7c8619213a01b483887370e8a263c3a190a3214a424c84f8da98da6209c28a8d9f8cee3bfc96d406d896a13ec318808b2d420a9444f889b11ca224c48f806d04ca427c2668733210a428c23984890da61454c9a406d860201b422296909b3b205cc7b84f51b8e370c9cb4d8d830e064c6c6907c9b2b0abc97c4d8d830a064c0c3802918c636340228dc71b8642146be90a1002241c4b5094df112e427c8ce91bd0e66428a6c6d7911b8e370c83e909f1b1212d426090931b1a35f4838978f2141363631880e30e6e119496e97a1214536269ea804129da4e6c32e856927422014c7b4d7d902e4e5c27a98f69af74e84bfe4d738f621ebc2554cf1a8c65d22677c817101e1d1a329c2b70dbe4acc32994288cff5a848cf91bc892714042d285a72792124c2b784f50cfe4e82662ccef19e2214c6624d6fa74215a49a4959a98c7061c0ca909a98c3415c0c7902c98bf040419b4c53820216fcc724c5198be314c4228c5098bf21344248c5e98ab318c62a885318c1194e2d284ed0ca535b60de96f29ad3146c26499049acb10c421992ee9ac30e341ca823e9aa30fcc14d4d4f90060b0cccb4d4b85865cf26a2c37f3249201e3cb85768ff71fec403932a9007200c409932a9a8324848e389230c2e065c3fa85cb09be1bd269ec59d0fde531a69dc2e1244134e617492209a571e641a54d1d81ce167c2ac9479123624848cc88b3238e575a68cc6df27a231e268ac7d925ed343e1b4835b051933fe941924a8c131824b4c4ccd849a1c444a041d1884e4a4c0e888cd919a241a134c24705ee09a2130c7a304c22234487899f08aa09943de426184be09846dc84549963107cab640b7819a619c0ec8019016d0fde1fb975a990f168cba24b838b3a312a183c013060e02ea4a9c7ef12a64f4a06bc0d71962436a06bc0d71df22e0c8d88f6a97071d0c06b8ef90e6e43d4b5a8b831fc9035e06b93c71fc92e9e27c8ccc81af63345d380d71ed52e9e27c80230e7a1d1487990f7174e1914643897b112e4efcc15809321da1fa40c2956131ed33362608c409963036c6588f6a999712d4c964cb180221cf48794ca982fa23ca643c0db1ed65e445c18ef921e2010428c8df71bea4674493928b25b60b248738c8727bd32962aa9786974f2e9cbc890f0974f55e477c802300820af49ec84c104ba46dc87348e7854a) (ReplayFast.packedGroup 6 0x158e094841b884222321a7c77910a21ee2130c785066a542cad5414f86fa03ec3c283df247501e60a78079197608545cc40798f26327c3c68ce706f2309c0a7807923be09843648c3c84c323a44b78261183e053c03c91df0f1a339c3c98c9f06f21e3c670875d0d6a338c3d394010492127461d966b02663362130c261029d01e60a78793193e1e4466a834f02022fec03c81f5183d01e61a780f710861e346738793193e0f541bc8445029e1e4466a842110ea337c228891311da25245f0976300f230f21a7c78d19ce1e4c64f83d506f2210c3c88cd50ac61e4466a878d19ce16f443a8cde829f1e4c64f879119aa1e346738bcf029e210c20d8cbb06fa03fc1ea958d11e223ac4448911069e05420a7c793193e1e4466a8bcf0f1a339c20d8cbb2b1a23bc4b4874d24ba053c3a8474d873a30f41af8793193e1e4466a878d19ce56344788961111223a44b7878f19c21d7445b8cd90b2616542f3849d2802338c47a8c1f0e9a337c2de88550c4123d63c98c9f0f2233543c68ce72b1a23ac48883d506fa1d6c210844d05ee48a464048b7825a55ca3a6c1431b69053e92e87930f222f3c3c6841b1976053c60f874d03ee2e623a6cc9f19aa2f3c6738cbb2b1a23ac48883d506fa03fc5fd811f0b861d34209903f0bbe08145cc414f8f26327c3c88cd50f1a339cac688eb122223c444483d506fa03fc0948421029e1134ba586b5187a338c12f87a718751d3665d828f1902107c22888551732081466f441b8f26327c3c8878d19ce1d3445b841b183d22de64f8cd5116e2f3a3a8c6930f1e33843c9878d19ce1ddc62c86f30c9e18dc67186bb04751d361ef8bcb17f51d2e812899e8463175c118463d9cf2244a179c0d7216908c6438925a82a7339465d838517d6327c31e89a711ba054c1188c5905e608dc670874d19ce0f0c655822b187a1a8c134874a8e9b08dc67083851bae08ac5fd8c3d07821a8c5e342f3846231645f58c9f02a6339465d8cdf10ae0bcc6eb822b08122fec61e9761046e335467085bf0d461d4a179c23118b233945f58c9f0c7a26844ab8cbb19be215c673887b0ef243dc1f8840719562fec2e097648463054c6728beb193e18f44d5923f1976337c42b8385046255f460f826183fa2e62118c3d907ae339c6eb8bfa82a733945f58c9f0c7a26ac91f8cbb19be215c1c28231187a1d340a98c5905f21d448bf8c1e82a71d341188c3d19be32ec5e78ce517d6327c31e89ab247e26a44448857070a054c22a841f083a252a0a9c385088e0bcc6408b99051e32ac19383c117f623d4130815291eb04a40fb8c1e8e9b08c461e8cdf197633945f58c9f0c7a26ac91f8857070a11441a6841f083a0be45e48c808463337c65d8bcf19ca2fac64f863d135648fc4d48889065a215c1c28ad7071e08ac1188c590e9a1144c7e834d069e107c60f82f102a632045cc8063049e10fc059828d0e6239923a6c38507760f643a88ce7183e1e640948bcd069518f665d8cdf10ae0e14b258cd512062f3c3dc877b19c218f41198c3c8c7b0e143dc877b19c21de467387bd0e9a1d243cf832d0f461a7467187af2d2e18f4640841f05ee485411b8455025a31644878cd91202151c8c588f50ee9240e65d838519be215cb258cd52ec22fb461e8bd118b25d7c67083bb070a1ee43de87490ef21a746738ce307ea5a5c655890319012fb665d838510ae08cccc38ce080f301e466c4beb99ca337c65d885717d65a1203cd21d00f22e625f5cce51976337c5f5877f070a5ce44d04beb90ae0eec1e883d307aa0ef462c8bfb19ce32ac3ed9685134223ac5cc870904122f3cc568cd517cf176490b4be199760e046138ce697a35d7c11b8ce08ea30f643a88ce6979b03dc0a84071873658bc038816291eb1f6c6554751877e0f5c6558bfb087705d421d875086230e54188846e8837080c5cc42f387120bc417982f718b22e6465d823719c21a8c3bd8bcd1bea106c2188435042a32ac60f8bcf064e04a447a8e30979b0bcc62c82f7197608dc6708b990436337c42182f7197621cc67386a31732083c5fd85c10ea52f2e1078b98979332ac1478c58978f09a44a5ccab0e970a3c640426d849209b22c4c1330bda215c61883851226268c4a485888c3f1e3cc5a458b825a5d4445a88bd244e26ac2c4c5890e961ee20cdd7410336231c48345398a72073c43487df301a13d430f43578f520d5c4a5858a978b6564abd4bc3a05e01b47aa4bc1918e06760cd806d03392ef6b8f806d18c107460b381d08d73019419b41cf977a073a30fc3eb0539095e03286b8839f10dc434883b0fba242c18f8df50a720eec1f58403080a095c101861f192d04c61be974c814b029409881ce93fb170c817461f82fe086c21b8869042a111400e801709ca046c2f0938d121620ec3ac87cb2fce187c5068a4514562be456d80fd02ce300c817461f8bce13942f08017003a046c0bf8bc1178616fc5e28a4d13fa28e407e837d2e9a23c44b0861e978b16fc92c8167140203f48174bc39482282438ec1670e392f064fd9331143e28cc51388b786fa55d407f88b72e992efe08080fd14012ef629c83eb27190cde3c498da84af080c29c840508060fac1dd831f086e21a46fa8257177a0cdc6498ab118362fcc65a832506fa03ecba688e9177e1f7c3ee8bc118e626d46598c972afd))) (q (ReplayFast.packedGroup 6 0x3dcc33b8f7e99c311e423d90d90cee438a66cc0172b5d335634a8ad299771b1411c47c386b21d7c3e14caf995e2c1a65aca770d3629d2659ca5510a62982657cb0510a62b02656cab715a6214c56a48d589e200740fa88d4995727dc1088af8993f063c83d4c978b22279a64ac2cf316d324e34e89f29923008c9514c8f93be14fc55b4c8d87f60a6a640cd51047131be54883c915490f36a798ab8877f0f341df83c314f10f3653583cd15890f161e28a6907ba2aca1e2c3c5079229e2631c4e5002e0274201809a987b139400b96ea986b5394a24869929a12cce3318d4e93931e7c2be467b84ca317231dc2a5059e52aa168d41d054a467c974426788f2445c4e4867b0d2630d431d8b331f2e398c72f8c3d004e11ec133917309ca1ce436387430e664584b7c90cf22c64cd4168900c939330d431d8b331f2e11ec89e8c3d004e099c27284eb32e645742a180e3219e5e3cc5091610e5e458a33dcc350c762ccc7cb847b187a099c8b98693139219ec4d4896118c62b3400b801b003a14fcb8e4c63804e18942df85bd0e721d0c3999161219e458c15296b2939311ec133917315a626c629f89f28cf71df43da463b987a11ec1339173186a26c423c8ac915b613543498c6315c218ec3658a588c7711ec89e89c9004e11f41c487bd133e26a44b789610c4a188c2f3850f0912164448d8ad9124e5e342f685eb2d4a2904572863b0492110c33d870d107d318e00b91eb292e589a61ec2671e2d30d61338c3d186a3c5a61ec47b04ce18c461e9173136211e400b801d0422085c29e811d322a2b2261ac47b04ce18c43168c35187a45cc4d88479002e007463781fb040204746314c6fa29e006c27580b909e2007472f8e6322ae40347cb990f030a063c0be90a4986b18c44d880d92de231ba4d8c9b1186a3e5a639c1b7261531c68e485ca93631554133847908fa11ec88b913d1e2e011c4d8857923d215dc63981850366067c6384c7388f6099c8b9802b0912249444a8017003a4c3ca5c49b19cc2399427984f109ca13ac31889b10376505c62c49b188f6099c23c911722e615540158489124a22847308e6509e613c4272847f09d643dc6398c5931ee26c42b9939901320a9c8b04c7388f6099c23c911722e6660a638c4f308f600ac8b98489124a2284c378098986b11e400b80d92de24bac2bc4267986a18c413380df09ca11e400b801b1f2e445c8a7809b2de26554106821320c2429404084b52d9530d623c911704ce11e461a8f972de24ec42bc4c3581be13942758543096a099c27880171f2e566404d96f132aa06dc8a7818520c2429487b802d1a3930c600b801b2e212f8e3ca86729667155427884792b325bc4c8a426788f2445c1338c3101be11e459981b30af2318a599cc3101be005c00d8b33041a14ec0404b3384ce30c40c2809101be139400b801b09d6150c2698c3517c60714ae2971116652f8e61a80df09ca13ac2a184b50056099c6188185002e006c00e815b00fe47ac599919101726304b5a81df049e2f8c04c889b123e5aac2aa81211cca115a599c4e509d6150c25a802b002e006c00e992d17c6026444d891f2d565c744fb8b3313e530d606f8267103e496c39e8be313a9099e618818501be13c4272801b09d618c49a181a5037606d425a8c350bb631c413380b92a925ad40e38be320c242949ba915684cf00ac87b847b325a433c5f18099112e249c806913d09e2005c00d801d009a144cb2f8c3b04ce5c742f6915698e31fa487b802109e613c4272847909d611ec8858e23209a42443808029225e0a9c04c92bd112e137c369919d23324fdc89883a3053a64dc16491a31ff130d623c8c31036a11f42be87590bb206ec06f84eb268612d40d2863109e630f4c378c34987b11e488b4c3589e21394c594c3181be13c400b801d186a43dc61898f70c6230f462c815b0236100490f4c31986231848308195229d31be23c8c63b22a2792630c479002e11f400e815b2db53166278847908fa15e42be879731ed30f627884e52e4130d64d88c3181be273a4d8c4f108f2007423d8193031a066461889b1214a05f40e38c352242450c02685131876433c008873d22dd30ee01582a1286e025261ac01d09e2063485281812f821394c7b86310fb617743cb8e65265530c60cc818d09e2139423c801b09d6033cae290911baa42ac6e998f7268618c425a87010bba42c42aa80112c22433a4d8c4f109ca13ac00e90171f82365c7e98631136130b65118aa5079e2b12408c503102130ae2d184790ade15a46f74c298eba45b260fc1a303ba4cda60ec5db0232178260dc11f311a046a60cc6631f21305e2c997a30b2930562ac8c13808a51825fdc26529c92fd60268d0a97e7167430e969e97e3318c93b904897df19dca244bedab9e500a437c86f18552fae76b84b920a52f8e87b82a1219d2f867ed96511fe51d263a4882c97a30a94b3082cf0002474a5e7c70910d6207a5e6c39b185121763ea878d10ba206a3a7c74f0c9d2de66318b791ec517be3bc87cd0bdd2f2e07f813097931004439838d061e61725e3c2af2e1d252e3ed882092931e3c3394945951a214c5454903850200cc0438391047109be926826e91eb432480396b51e210d562a4857686730df43c486a506722514478835511122f8a3a8c435086602f23a6c77d0f75) (q (ReplayFast.packedGroup 6 0x10c49548e0908dd02fe2728017017e5be41848bc90d7e08fa118c017003a086c1188219040e174c08e925f139627644e889e507db04a46114073862e10cc70e831509e613c42728017003a1ccc039821b040e084c3b8817d01360c8c14e84311bea0fb2039c733062e387413384f3003639e421b85391076242c3f0954900e510ce278801d07fa100c1f58405030210ca528c727053910ce22d831504ce13c423c801708fa00743998c7331ee0fb473c8e8110763a0c3ac986087db13c4c7b826708f2005c00e862d043220fc08d8e83146628c44228a34862b099c2788479002e007418a843318c647cc1f68ca907fa0fac202818131ee318410c811b14a1318627898f709ca11e427585431d023a0c63099729d0328cc5188851145532a61d8843308ca1d1c23091f3062a099c279801700360a5cc1d82e30e4e0fa41f78e79047214ec10c808105192fe60c7911a94e7181c9194a519d06273a219c43312fb0c5c2798bd68d1b11fc23d8a7288670ec421984792226099c00b8a51059261741c6868d21be42f4151938112f91a361d883150e8e2944393985d07322fe4219801700360e5c03f838d08fe11ec70e868d09ca13ac65499730a8532a62788017003a084c29d8631040e046c6548bd897f3099c272801701364bac109881f1cf1294623f847b1c3a1a341d8874708660c5427984eb0e565c6c5288a75992627ba528c3b1002e0c5427984eb0e8e11fc23d8e1d0d1a1cac21b846f08f2444c13390df0fe227dc3ea92491ac110ce23f847b24e2381418d8746862b3a0452883b108fe11ec18a8e1d0d1a086c1338479002e14e43a396871c0a10ccc2e8df5073208fc73c87952c41294674083b109e211fc23c8017003a11ec7429113063e14fc70e820f04064c2c346817d14a23df47438f5c94a311e45288a6d143629d434f8bf89d0f0a9c8594e859d0213cc18482969d03099c27884e508f2005c00e8465041e080c10a821b02fa3a041fe8405023617847428c731d053a162788a2b1466073c4238a349d030ec41338e851d0228ac3a384f3052e0a6c39383ef146a211c5194e8189ca005c050801d09e205f423c8e811d072fc47414e85802e13cc00e8e7702353a0627284f109e617841f7829a87db13cc1f64e799cf23a0457d884515f13a064258851161d39e65858b0d108e2bda3b8c01b09d6086c3b84e7787d20a6a38eca4514562aac38e8a0c9cdb1e5c2bf4e6788fe11ec391917c9cc7059c83d4e618d7e1af46564e5f9cbe2c3c4278af89cbf21544248afa9c77525c5504e3790aa215c58549b193622c2c42b8af882d310240b44e3581fe40ea1d8c739076138c624f910496eb0e2c5ba4b698f2e2da2711cb0d10922c2a710c2671362214c42496471619387e1338ac5158621144288ac72c8e2af26e9c3ef080a0a6a532c851157926c6429885515ed200e50988531409187e279985d0c3e11ba05fc01b09d602ec10180be87630ec423c91108c3f10c414e43b18e7a11fc23d86930762187c4d887090e0a29946e988030d461a84568927114ad299623f801708f62c14938823c900726c4382870900420ec4349873d09e6139423f801709d6374c3518a650f5a1f54a45880324820902539c7210d112996010826714ca21344258def14e611fc23d87af0d1a200c70ec35d23ed299623f847b161249c45324def88fe11ec560927114a9374e382802104ce11fc23d8afd0f5e1a24346872110060d741b48b0308de213455f49b18c3e0ec4349847f08f626c46e9872f0d111a9635286a715fd374e1338b05160e1a9c4288ad114e714ec57a49b18c3e0ec4349826713622c146578b0710a22bd410d89ee936311fc23d89b10d11284623f847b15fa49c452e49b188fe11ec938872114c2298c4228a648c3f1a4c23f847b0c3e1a341ae925c8c3f1a4c00b861f0e121c14916823c8c3f1a4c1d88267160e187c584884923e62b0230fc3b1160e1a4c27984e513622b0430f870b0a7227ba4d8d23d153a1e14133847d08f60de442a83d515ea477cbc98a1115be49e44788889116e2bac301c6030b210ec63498267002e00841d88dd31bde665c120922d0f3229cc63389b10d2a21345818dff8f5a33863ea932a93630ec46e986931bde665c91689b119a9319e5618695157d29ce1d88def1ba61a4cccb922d14e6005c12086750e7a10047028c6719c137be1d882670e1237fc3d98def0a763352613c379184d381618492632d0d37fe16187091ba60ec439e82670e5e3474670844b1bfe5d2c66a4dff9bfe5d2c5854dff8a76099cba58af71586211c9318b0c9bdf1a545798851160129ce53b869514e5335666a99a5159d335634b8cd49bab2b2434b8adc9ba70ec434980171ba61a6434e8e8f15fd374e34980170036297434b869514ae2984cb991df0a7e01fa66cc01704790ec638383b119b2324c38383b119b21c14133853f0a8236d45318a6110a2296a6dac69d0d3e2b4a673d263041e105a1d8c72f076132d665a8a6c87631b143828707004219d439e826709e611f46738c6719c20a6c1d896bb08f211ec70586771c3d365e4a28a7e98cf347434980170542338ca22919318ce03146344d1d88f211ec85f8677216d339e65a8a7914ee29b4428853b14e133966728a76996732cc5314ce596160f645614c939926274a671c47908f6) (ReplayFast.packedGroup 6 0x207c133833500e62b0c2b084f30ca21f6c2eb878988120a6a2ebcae1030a005c00e8a9f024604042eb465195c20ec440f8267066a01cc5618561030a005c00e881924d61e6454f81230202175c1fc82408baf11e40c284f109ca005c00e818115623a0c814809b02ce08145254561830a13c42728479002e00744a18af70f5a1f54010932b0f2e1e642ee812315c22a7c2df840b8202412219ac07304ce13cc272847f08fa217443083350ac2102c3c486510bae17644a187ad0042562c4028caa8ca31a4c00b89b10baa1944659823f0d6232bc124888b10a62b8c550877d2536112c4cd488b8a8227ca328c69308fe11ec3609275195e19444b6893b111626844a28a9f184e2c2a4a2c853254e2a82328c94510a62b8c58086370efa19424a2caff16161e045e447898816158419a80730762099c279847f08f21e2433987590f2a26c46548a9f1616388c1bc8c270d1a60344778caf128a237465d8ddd196532ee134853b1b6932a61d8847904ce15843c4847f0ce61e5419a89b110a6318e2a089f68f13102c2b0833510c221741338017047e09043c48ca910ae11fc23d927108f2175c20686cf15ea0c4c34a8c6321bd1e2620580170482158419a886110ba099c27984e50f12175c2ec840d12861f54c068cabaaae4e4a3c4c47f08f6005c205823f24e215845828aff0c6e2a7c3c4833504ce26c45858c2711de14ec4b48cd50ca1221e23f8479110d102e1d882670ac221744308335081632a631889b08ac30ec400b974b0ac22f5e23f847917ad31ce00b8cbb0481102e13385d708161e64927894298c7112c85e494392862bec4268af69287215c4278b0c8d9f2bcc42b8afe86f71104393997c866b217419a801706f64f0c1dd8073157e0ec423c91130d9e2a443c48c61158632048f746cf8816101c56286f314d50dee0398335157e21842db885d0762099c23c837b158a1e0488987f10de629ac4a18ac310a22af42ea8ab918c208ac52a86a321be1b3c56086b7156e157c7a546cf8cea14ec3674c61957e11fc00b847b152208fcac3927511de2b044b48695179318dc328494386f60cd443084f109ca005c4a185db0f22525c4a4d28d047d250e23c826700e60dec56283b122261fc419a886110ba005c00e85d51572250c91e91df152228140908e349287005c3648561a92e08fa1bdc33510c216dc42e80730bae176455e8ab900e62afc00b837b0ac22b0c9168e8e8ac31e1c03983b104ce212c56387d50d1a206c56087990d2a2a442af92a686f701cc55f87870762099c349837b1586212c563855f0faa4a9c40d879915210dee3498abf0f0e005c93486b5047e2b045bd863701ee19444a18560866b218442e80730762099c23f8479066a0dec2eb879510362af433987d5158e212c35e8ac286f701cc1d88267158a11e488987f121b50cd6430885d00e60ec413384f109ca11fc23c83bb12921034203822f158a2a4452a878506f60cd447589a1179219cc901878f0bb614ec5618f4b156d2f267308c811e962b0a4a4c85d00e613cc4a48c63158a099c279801704721b145618845158e31846ee494989e62f22430c85d10c213cc039894918e62b124a4c26700e625245618c8d90a22af42a089de929311e413383b117ee11fc640894904ce0ec423c8bf7002e5d2c9e14c81802e1af436493c298c7101c6a8486190ba11e413383b110c22fdc1578c628c0711f423d860298c711e413383b117ee13cc00b8c8108f2099c1d88bf709e6005c63186c51aa20902631c26710a61fa42798c631c452186279886110ba31ce1d8881f17931034646486190c221745e4826698c70a5c630c4f3301a1f8414d4bc99c6e32aa430c86117911aee1ce847908fa11ec92e966b23d61aec5778ad51c622c1a617c7910aed2f261d8847f08f22f245ebc78f0d7a19ca5e4c479002e0074a4b8aa1047e0e74c4e8ae317922854090991c97931b248ef486d802e1b14ad7486190ba0ec4279881f0f1a20643ed840d0535217603983b104ce288c42e886d1462218442a884f146628d43c687d5103121864308a1f10da525c5184861945621b4518885d00e6288c1d88479002e11f400e833306f22f244fd811b17ae28cc40f878d077615fc40c8861144e1f6c51a878b24f22884c0e88e897af0ccc4368a3110ba01cc51183b104ce11fc23c847d0fd221245fb8a350826444c91587ef0f22412407f8a26979321b4518801723be5eac3c786c9047d21b60398a2304ce215c5158541139d21760398a2304ce13c423f847d003a1dc442e8a3110ae21345158a350ba61eb48c387d50042289c0be8a19100a4cac8c187991442287c1de8c2f13f6085c4e7485d80e6288c3b883b104ce11fc23e87ab10da28ac4278a350042201442e486d80e6288c3b8886d13f6174c513801d002e047423c9497323a287a3b8c26709e2139423c801708fa007451985e310a628c461294970f22187e08d857c88671e5c2be432389e21e44bf343159b32201205fc0170f2a6542039c0bf00e60e6418b861f062a1af400b86c907fa08fa05fc4f317ae0c540398231073213ccc2e829680e70c5403980bf046313cc00b983b07d2499411c40bf80e613cc5eb8073002e02fc184985d071a08e205fc07309e60a5a039c31507620c5c2198e1d00e6207c1188733017e0c8c2798017053a)))) (q (q (ReplayFast.packedGroup 6 0x139427885e308f22a8457183d3020240ec82485bf15f2388c65d43c7878e0cd40c280a1062a005c00e811b0abe0ec423c84338866444a2afc4f109ca11e423e85e30f2215f2219c33507b611e46a890e4878f0cd40c28315002e007408d807309ca11e450a8aa101f60f4c81d841324665edc94f8cba862b525c050c2670b0a10cc0508181911626c2050c585066a02842198ab107820f1c00e818509e2060413384790ac20c548c38a4b02ce36ec6ff86510f32175a219c585078e157c2e98433065a1e646ff455f8b0a099c42983c70abe01cc4d8868d195e1d3434d877f8a7632b23a6c585066a0284559855f04ce26c400e818509e2060423c908b02ce293410289f68b0b0f1c00e8335030a13c405081810abe01cc1d8826708fe11e423d8ac3154a1e8c193874d158a30b4889868d0ef21fac3f78851195e2af471a8a3d1c3e110c30686070e1a1c9c55d883d1b2e1d641268673157e319c31b89412212448c4b8858512b51d360398ac3078e157c0108dff0f2a1e6455f8bc90d461a546f745d3878e0cd40c28479002e007467081230f2e383c6ff43c7803a0cd40c284f101420604039826708f2250c3a68ac3158e2114562877f0f120f1c6cc8e82878f01cc3a6878915222b0c1338ac7108a2b144a18335030a005c00e85d302460f1a3c4c26700e6250c3a6877f15862b1c4228ac519c238c23bfc335030a139400b8caa8e9b099c0398943066a02842af847913921dfc4268ab5078200843a690db08fe11e423e88052c9e1ebc70c8b030d2a2c223a6c74d1b3210ca3a6c267109a007419a818509e202840c084790e9a3384741477f84ce27240398943066a028455883c100420c5432887890baf11e423e88070bad194619a818508fe11e400b847d003a24ec2e98805153e048c57081011b350c5619a8185076211e400b801d103e24ec2e98a9f02462b84080903a81430cd40c280730762099c23c8017003a02844a1877f13921f6c4a29649024610cc5708a9f02020f4c328831520751dfe13380730142250c19a81850762005c00e8ac3158e211456287db128a592454881230efe0f1c40f926b077631824a1c94327210286039826708fe11f4915923312da02844d88ac314ca2b12050c335030a0ec427884e508f2005c00e89450f2e048c2ee881f07f20284bdb8e8292db0cd40c28e23230613cc3f0980d2c65157e03982670abe25b45618ac5108a2b1c528843d0fc21ccc41d4a51866a0614039896d04ce157c5628ac310a22af44228ac71c460ec423c91130fde1fac3f884f31c6a28f45288e1e9c6b2a940b383a71782241a4b6c2670abe0cd40c284e5002e26c44b68cab8a82026a4b6c335030a099c2af89b11392388c039896d1956584c8c14cab92da157c19a818500e6104c655496d866a0614133855f13622724711896d068e0d0c655c335030a099c2af89b11392388c65587332c8d32ae23c8e3510a62ac46558a4a9c6b11e45598cab14990d1e23f847d23060d1c9154e2389e200740c08a7302f927267118853109a2c3a4b6c18509e2139423c847d1d0621764e485e28abf1a4c19a81850762099c2788479003a21745e4832d0f3225140c08dff19c2157c4268943156a1d34741896d0ba6285c57280fd208d1d3619687991bfe06142728479002e028404d840919560814527455f865a1e646ff8335030a01cc1d8826709ca005c563884b157a38c4050822b0812295440f83890b6e174c11b8ab9157e1d343be855e9c6301cc133832d0f3237fc563884b157a007419a818509e20ec44a2818108f218c47414ce18762251419a807304ce33843c4881e99c30cb43cc8dff003a061400b8ce1158e212c55e85d3023a2af470ec21713bd338619687991bfe00740c284f1030211e400b884d12862ad42e9811d0f1232ac1008a4e97930cd40c2807304ce005c00e8bc902461e5c6cc85d319c2250c704c7ad0faa00849954ce188f22af44258e0f1c2633845634d99866a061400b801d024632a63cb847908fa15da5e4c33500e60ec423c847d08662a441bf877f078e207c1dd92a7134223ac62f8e6d15710f1e1338073066a00841e38ac710962af42e98ab9020211e482343c78faa1eb40c284f109ca11fc23c847d003a20149958797157217740809187207605f41e39183154910ce133847908fa21342198bc91951354619a818509e2007465d81812f6e48ca654c3b1103e0cd40c284e508f2005c65483b1103e0cd40c284f1003a56c265dc479030a139400b8ca9add63a0a5e4c335030a13c427284790bba2f24654903b07a60f045518a8f0c5648ca654c18509e211e400e899b230e05f48c18ca919562a3c0808aa899570f047314ca9947204045204bc988fe11f418a899b0f5a0084402499b95ca0404551431588fe11e423e8d9b0629217619a818500e6099c23f8479002e11f400e8ac30ac221742e98ae112762a7c09183d30202366c6cc899a9277099c19a8073158615842e98ae1030a0ec4278847f08f211f400e832d128a060455883c1127625b450980fd1b36266e402903a92db1e64196818509ca11fc23c847d29ee2014b798dbd1b36061c6a9493b830a005c00e893b023925163cc87db07ea206a49dc561030a13c423c801d03022ac41e0878920f6059c430c20114951e26279878890bb11e423e88070762) (q (ReplayFast.packedGroup 6 0x2840c0807304c211342af8561020214ec212853c820301cc3018a732c8e04043ac87cb2f5614ec212870d0866295c5648acf15962a9c39087830a8a0c9cbda8ad088671c842ea84831512297457e8a0f15d22ab417b87a70d3e10ca2eaca8314b22b7c5048dd515b22aa417b87a70867019409684328ac301cc36291eb0a7a04043ac928c8a7b2b5c581848315c91136133885508f6397c543860d15ce5d2c52d83ed0702091c17b86930d6a1af43638af515e62b34328849f184a19f4506897711be5d3a130c18104ce21541308a87148a5d2c52d844d07db0fb45798425884a21b2226c2f704ce397c23f847d0d261ad43638af5159a1e9c3288c250f222834915812900ca2aac219c32711ad0fb632280171d1d09860c0974b014206042af8433053e21b41ec853b00e60fb434986b5089a2a2452e838104c2525c54d444d8f021bcc22684830a79157e23c847d0f220f1c3b88576889b295c540844d15a114f65418a5915be113617a8381048e18dcaaa43ed88660a7c0c0886d0a7601cc00b801b08f6477c91e9793010a0fb483483d915ae295c5408a930d1a0e04130869915a10fb656e8a47141e0fb454d4433814206040398479002e11f400d801d0a7610cc3b88a1b144a1094cc58483185e289a219c1810a7610cc2a089e288670f1c039854113aa279424189ed084b1c1c5eb43c788f211f42ea8c2e868f291c2418a40842f11fc23d8ad124ea295a0c0c26710a60604133414f829e1c843938caf049a365a0a7c24304ce11fc23d8691195e09341248d9719661104b9f830d0bce0bbc05181d5119a0e92050c26710a6111400b801d030a0f6c05080f7078e26c44e48e23042e046ca5c811d068e2ac420e84251496110c303957f029d109623c847d02ce066c2db8576842f061413383c713622724711844501ee0f6c429847b0402292c2128421022e36fc54f821715da0c941bc974d15621ea409988e911d61f84919888d11922444c0685e703aa11341658d96884b03dc1ed8185002e00740918ae1068e170c558841d02ce066a1e3c185002e00741e38c25292e048a1e3c185002e00745c5414f995e053c3d382671362272422280f707b6214c23f847d0b6e15cc9158ab1064e107410b811714260e0c0cd816714963884a0d872715da365c096824d11a62414212421781ee0f6c0c28017003a2a7c08d83792e9a23a44808c9b10c1053e3d38267139226c4222885308f211f42bb91e90f3e5604c068a9f15da365c19283792e9a107c12688e9111a04cc525810188865e2a050c18504ce214c222807309e2139423d8101042e26c405085e315c214f42e1905120c612dc3bf40a184ce214c050814f0ac22a7a0a7c2671362272422283db10a611fc23c847d08f60c941bc974d11d2053c4018dbf15da15f43d48759301a365c20f83c7196649d46578433049a22320a7c26710a626c44e4847908fa15f4ac08aed025a053a29ec18504ce27243d6802107b6214c03984f109ca178c57085c3207e30f47a28b3320ca004481a82a5055e29da10bc101042e14f43499497030a157c05083db04ce111435a86bd0d761fbc3f685c3152a2b7c56e83792e9a18dcc3688ee8d7740fcb1a8f448ca301cc56d86bd0baf120c579453d842e0404a4b81850abe0284039847b0bae14f432886bb1e8e4ebc5f546bb896e12f47a093af1d9d175e3e19497030a157c05083db04ce21542228c03207e418c35d8412842f0404a4b81850abe02841ed826710aa1114039847b042e1f0c2eb9051207e418c20984b70ca21aec29ed9730a7a30c235dc7ab00e6099c23f847d1cbe48ac3c78af30c96353c832465187b6099c42a8acd15262b2456b91df06f25d343018a0711e22b2c44488b68baf0614039847b1806170c0c78ae50a76388c564902b096e40c210bc101292e06142af80a107b611ec10b8c030b86063c57286b50d8e388c3018adf159240ac24f8ad8842f06142af84452c2640fa080c101292e099c42984450ac2174c57080fd100626c410b89f28ba711e423e879f0afd15860c284f109ca11e423e885c82030f6c0c2826710a6111427884e508fe11e423e847b020217842f1855f13922a7c192837901f6200c6df8aed0afa1ea43ac980d1b2e107c1e38cb324ea32bc1268c39086704cc43043c7883e0de417b8c2711d62444226410184ce005c08080a1062a0e7c1d8d74b215904064298479153e040419ac57915c10c565df8a9501f62822050c4790af101ce133847907620cd40c280a1078e0c5421985610abe444c0398b0f0fde41242bc899a80e7028413385610ba611e419a81850866157c18a807310922a841e985d7142a03ec81d8413075e32ea2ebc0a10ac2005c1cf86bb2159174e19a818501421584219855f062a01cc1d8826708f22b1454891130fde412407d8101140a309455c45859cbe2b1c56288471579158618a80a10762005c9348bd7047d10ce18a80a1066a061400b801d08150f1e18a80a1066a061400b801d078e102e0918c2502350f1e0398433078e2a4456280a1066a06141d8826708fe11e423e855f17ee104c91587911572170c205443381420cd40c283b109e213943c687d51bfe20641ac8e32878f028419a8185076213c42728479002e007418a83c7184a178c0918433066a061400b8315003a02841e38c250246) (ReplayFast.packedGroup 6 0xd5e15383568c6706ec31940a588560292348c78b18bd1a1e23e8c7c84d30e0413446298c52321a33ec37d24f10d4e1ed83528ca3133ccbc43238b460c8a12bc02904ad19363508b748c3f00ac245460d908e6642304c2c31a3104d61598c78821304d408446078efa3d2a301c5212b89178e27d97c481670c2c05945d781b2658a2eac78d10dd170e2678c548b0b153430445618a4a1a1a219c437244903ee3f480fa86f70c341bd40ab804602aa20ac15d30f5102e0149474879f1b4c32643c981b2650a1d8c0dd1c0d0d8ec2b934c86af00a4c6f43398052611a19bc0591c050cd6239954a864f13a4a89432389f6606218ac2a90829095e15398e0848711d4c27419d81f627da0a7c9ed13c6120c4f241318bae2b6a080c3b1089a0284039847f08fa2b1c0988a910202109419b8257157e2b04502837d029e120c34b8ab90f2248ac9468aa514aa0f2412486b8829f0284647410181420402098c0a1292e04065618c8d04cd03ee05084f109ca03ec098814f157a095c08085e1292e090a080c0a1026203ec2128abf00e6067491e81010d8e10cc55c419d814203ec098814f157a095c548819d0485095e2128abf00e60e7c6128ab909062adc363925c84872a4400b801d140a090c55c81210b7a03fc82b4243884a2afc23c847d0f2209842bf928d156e03dc52a806506710676050813101f6053c2128abf0f0211345638337158213c427285db03760694612879104c2460c502928d156e2a941be8a550d3e0f2412b414f814204c40ce8131014203ec1ab8ab909e2139451185e30b8638745118ab9002e0074502811d0ed104c607d84f109ca0e640a783570426086c2f183230486419c0984243889a27e2098c45b0776084c00e83570432086c10383990f56006c301814706ea090c18a89db292e04c218ac4f307d657a4a864131803a005c08e84f102fa04c451c8a01143e2a540b380fd13f904c6193801d002e0474272809b09e205f41b18315079e170c5048a4115b20df40948131084e0cd21e7cbc302ce27421b1c327144e28644fd8a29084e0df40948bcb066b1ea48d543238426007400b8219023a139410d809b09e2081c0be861b11e617520a7c0fb089a13c423e84eb08f6053c1b58363086e10d4218858508b62bec55a8a4f0c2a1e4c2cc8aa315e20f24ca6414f92fa03ec1cc846f002e00740a784031bea102c20180fb0646109422687c900e61394275853d0a72150a0a7c0fb12fa053a102c47908fa1e442bf414f89e60a6c0cd8c7281f7099c07d8851089a028419a8ac7157a053c3169232829f099c07d885101420cd455e814f040a277a0a7c0a1066a099c07d8851157a053c0cec21113bd053e00e84f10306028451e8aa50fa211e45118c2d074e059c482890711da231c0ce85b70b862ae40a78a050ac22a442bc837f01ee5d320a7c427064e11340508ac704ce04a40a79642866b099c07d8851089a13c400b801b003a17540c283cf1cf25c7421b8539040608545388a4502fa28341f0833515560c9c3e8842719361c7448285e72c86242cabf872715ea093454343cf84ce21442ea818509e20074103821b043205f44e889f913960f3c19a89da879f04a421b83270fa20f3c21383a703a224142f39643121655fc39389ef049a275a2eac5d50426086c4e745d5802e006c00e8a2b041e5c7219ac60d2305066e218838d07d211ba07dc44d014213cc5618b0d086e03ec1c6819b1bea39dc237419b8142175456140fb81422b0c2ea8a9f01422b0c07d83df0c3d03ee0508ac3153e181c19a819b142604c407d861f9462083c4f9419b95ee0284561844d161a10dc27884e5002e00741cb821503fe082c2378a4b02fa28c42f0809b0b821834558842702ce2f0c07b819a8c1b13cc306433581422b0c2268b0d086e13cc4748901066a284c1cb81ff041611bc5258a3119362ac4306c7e107d6157ec068296866b0524478888901422b0c54f860709e2139423c8017003a27cc101820f1496178408d9575066911360508267104a113473c855f108a2b0c303c21b13e5175618f89f28b0b13cc278836d08622eca2b0c47908fa258a2afc267089a20946318e78889b11341d8c399002e0ec2226c825014201cc133858506ae2ae4212853b157e10ce2418ab6814301cc1338445014220944248585139214ec1ab842515aa060657184831601028613381810142318c4d843c78d621a320c0c42503010d5e23c801708fa00746128791313a0f1c1c9861e830302845878337160e2c04039847f08fa0d5c36486c714c62b542418ae30f2248ac0c08ab286af028491e835715aa47ac1f6c017047d0d5e91e8b0100e6005c2418ae30f22252219bc6b50d19098636397928303309450a838300ca38ec34c8249077a0cda080c79106ae48f2050c26708fe11ec42a80a1030204041308a2b1cbe1ca4c06842515ea1d643f08af3251a2aac52d83ed07860e0412486990d8e2b343288c25141a019419b8a9906af0e4c08c8c810695098608080a1030201cc2af84250a76399c29e860308821c9cc069647107e1d643e587e10bce5eac9468261068e10842198a5915be282456c8357155110ce2418a5d15fa283c5748aad06af0e04124812d093e0c9c1ab426194ae2b245678a0715962a9c568838104921e0c09687a90a8a0c9c20e88f68203))) (q (ReplayFast.packedGroup 6 0x1f3448b8205139d1fae306888b297908163fc918d0b6e279410280f702325d344ec445f81fe274c430885d13ee22344eb83e113be0be44ea828f13e61de422f45ef87861faa1f0c84313e627dc3bc80ff13a60e243db899f251e005c00d801d10d221e44fc971d0c1a274440394bb13b60a3c4ea85ef07c207e44e745ef8f9a1de41c487b71342255c923918d0bde27644f291a5139d223642180170036007417b89df10d221e443b89f92e3a27cc21683890ef21ee44cf928f0c1a5cec445c80713a12176436847f08f61a4c42e89ef0e6a1a22437c5e70bd615dc575486d8e760672430c74d08fe11e423d89f701f61cfc39d87350d1227bc42e90c3217a3bcc25c997313c5217607f89d30d32324c5eb89ec900f179c2f5857713cd200e94e844c8fdb03fc4e947eb851e276a3f3c02b29e91aee35d8a628d871e3c00b801b010601fc36191dc8f872c0454d83d5157d1e4e2f889d08f17299cb3c8a768f13561c921964a8e9711fc23e832d2dc51b363628c6e88bf03ec421874b13bd03fe4fb80fb0c6a03fa1c5c35f06de0a321bbc4f108fa13ac23d85910b2a050c30a423186fe5994b4240ff89ca13ac2a1823108f611e407f807d09a903fe3a684eb01fe03ec1c5873508be006c05c997d06ee635a1c5c74d01fe03ec1bb84f109ca1cd439d82310042005c0fc809b0bc20e5407d81f908be13cc1c5829a8aef11f423d81430b310e2e2798479003a0a7c14e822b049e65f4b01992125610dde11880fb0e7603fc43b838b08ce117c43483950e6a210c23f847b24ea1d341bb85770d9a4dc43c4878b15d62bc45058aed150a1f3413989b90e611e2e23e847b0b211b363a680fb0e6a03fc1ca845f08ce15dc39d823108fe008423c847d0ec21d6433983b70d991e2627884eb0f0b077430a46cd846203ec39d80ff10ee0e2c233886909ca13ac421847f08f649d427880170036007436685e70c1e18540f081f92502026c2f0811d11e628ac5178a31144e662c2de869533191b3607d80ff08be119c3a68735072a15dc1bb886910ee08c423f847b24ea11f4366859115d62bc45738aed150a2ba452187110d2a17c48b846cd89e60a5c275801b017613c42728017003a07e4ba9809b0bc228a4ca588f28aef13cc00d84eb32fa0a3c05c86032a9215da1bbc23101f61cec07f88770716119c22f8869072a1cd43a684f309e2006c27585830c1e0ddccbe828f0172180c2bbc1df0f12513a1c5c47f08f21ddc3bc87810ce62bfa1bbc4eb09e203ec07f88690b06183c23388770e7611fc23d927508f211f41c590ef0aee0ddcac9875923d263a42be457789e213942ed91470fea454a1bbc4f101fe139423c847d06ee46943cf85e10aed0e2e1c58a170bd628321c5c38b01f6210c139899f13524a3c4b086cd15ea2bec54387cd0e611b3607d88430bd617b43128a4f0b8207e451a438b961a17ac57b437788f20ddc0d2819f0af10dde00e960318b109ce1c587b881ff03ec39a847f00421d34279847d0036089c11280ff10f61eb422182730bce5524418997d0eea1ddc1bb957130d20a5a1bbc0fb10860ddc1bd89f30f7226a44b0862313d509ce07d873501fe21ec112877113ce08c4a38827331ad0dee1c5838315850dde5028a13140627fc1e18cb084e703ec39a822528e21eb4010824f06f64ac49f9837704e628145098a01306e280a218c7850ef22a7a139c43108f21394275854308f63084093c06309a903fe27284eb0a8603ec39d88430462008427984f108fe11f423d87ab073a1b344328bd70bb61e2c3f387750eee1e4c093836b2cb2165407f89e5002e006c00e89f90fd65c72093c4e509d6150ccb9802100c6089407d884304e660a4b6281270f8503fe5788a0b15762b6454b80ff07aa4a5a3f5c5eb0b7a451a3e1c017003600744ef89f913965c744f383830bd6569a3c5c7ab044a089c010847f002e11f43c587752ae21e4cc3482408f170e743ac87c68f13006c27588bb03e6093c05d478388723a5a3b4ccd514222b443508b048e631c44ad1443181f6210c45a88bd120226acbaa842995860e9455842318ed227dc11880fb10d227e2118c76913ee03ec3988843085210c4360869308fe11ec93a874d0f9a08c4cbe89ef13da275c66687112606568a118c769085210c41ca8021003613ac05d80b9049e0a3c118946903b21d84ac944298ed20e5436086c90d2611fc23d927500420674421887910d227e42148b0716162c045598af92b5a267c4b7928f199a52ecb928a8d0bd629349bb8aee88531a4c36486c10ed20e540ce887910d227e442187cd08fe11ec93a8021002e006c00e89ef13e627b44ed971d085256b44cf896f251e3334416860d13ae17ac4e8937713cd0e963e8841d07860e923a5c9f313b60e143db841d07861d2a3bfc38508aa244c4d187b70ef21dec580477188fa11ec9ab47698d921a4c3b4822b13be27dc4ec983513e51da636086c90d2611fc23d92750142210c4fb89ef13e627b44ef89d50ef20e1437986370f6e59a432740a1814203ec562444d81f61134587474d8e9a27da123c0fb108611fc23d8351048e092438e89d713de27e48be870d2b1d1d363a280fa8e3b11fc23d82470492275c39489ee8e0f17b457846c587aa0f0c547444f883a0f0c22746bb94a60f5452a46b989ea55621d8d1810761) (q (ReplayFast.packedGroup 6 0x21dc5698db50ef21ed44cf928f033a080c51f421786ee2b5407d887715ae2b3456585eb15aa1f3407d884315a60e24733834f1502267c2168ba8840b2b5456b80fb013a2b3412e8877042e0ddc569877901f6210c56585eb040a26fc4d187b52d0a33541198a92840b1f3407d884301361cc40ce8829150228fc38680b2833b10bc2fb973a817f03ec4218779332626fa04ec5410137026c04e819d084a02fa0a7c0ff15c102fe0ce814f013a02fc039419d8d3a026a0a7c53b013503fe569848315fd02fe0a78793013a099c6bb80ff0f2a1c8204ec09b10e203fa04dc19d13be005c00d801d2e3a026c07f874d10ae117a04dc09b01fe08142ec89e508fe11f413388090ffa02744ec8379017e0ef44ed832f087648ac3ba89d113f21ec43d589e7128e27ca05fc0ff01361ff4404880f017d081604d80ff09e213944e785dd0f2e1f54133880f0ffa02744ec83d3017f0084303409d81fe026c3fe8809101e067423f847d065a1dd41b08d2b013a02fc2ec8226817f06d479e409d89e213946eb91f0813703fc00b84e5017e027404d840d09e211f400d84eb003a11ecb8e8709179e1fac4f9884310be09ac4ec82052d0a1f6c21d899f17ce274430a922713ca5d8c64b426b817e03fc2728017013602743f5885f13f206744ef840d179e27cc4218709003a006cb8e87991bae09ac41089cb13ca1f2c2389756817f16fc133826f01fe11fc23d886b10be1e4c05f92750c6e067407f84f108fa13ac102843b044a18542f7917713e627e44e889e50bd2279a102c01700360074b8e89f313f2276c10289d918225a1231bc19d01fe375c11282330876005c00d801d2e3a27cc4fc89db040a27b44f7877b0d2a311205fc0bf01fe09bc0ce84f30c6e375c112843b053518de05f97148bd30e144a344338e7e135205fc5bf04ce03fc23f8479017e1e5439f9620817f03fc137840d0e121e4c2df826710be21ac2798017086602fc11f894b10420a743e58e6704d627cc1c289eb0c6e17a423889f88c6f2c0c52e8add08e236ba135c11904d517a6baf871d14bd11c6211899f251e0814416443381fe1e4c2df826710be21ac23f847b24ea08ac2198af715f62bcc54c8af5070a1a5438e9679133e0ef44b78aab199a0a3c543443381fe08ac23f847b24ea09bc2068709053e1e4c2df826710be21ac0ce84330fb655c44a5828f242e08943bb89f309d611f4278861522ee0e143dc899f251e279c4fc8385084617ac238882f15be1c4454144718bd6251c4178a490e2228da219c471070a10cc54d8aad16060ef4ac192352b0d11c654f8b0d15620de41de99672b0510ce1c2877b08662c2454e8aaf077a18f4ac144338ef60e143f486950c6e1c744cf89a7134226ac947896911d648fc3278471151e4fe407b843311aa2aa4c568a0288e311c420e8451077a271c55187d3297617a441545bf833a1fb44ef85bf13d51fb607f878d0fa91fae206925a8fab1d344f5423184622a42137c19d04de089a3c9c19d13bd1c763bd86950f6d09be1378021003a005c00d971d0e3a1d3413380ff09e211fc23e84eb0ffe37fc97289f9040a39123a6c19d13be03fc42787219c1227e238ec19d13be03fc405878d04ce16fe42b89f284df067407f84f1002e006c00e826f02ca5f04a4e89df139e5c742df89d906f20f4c30387770f2e314c4f24607803a005c00d971d01fe13c423f847d09d637fc3ba89f925ca081487745bf803a005c00d971d01fe13c423f847d09d65d843cc89e51bfe1dd42df89f925ca0814734426f833a03fc00b801b003a088ca5b89db13be273cb8e83c119525e744f2419d81fe21cc07f8021033a1e5c6ff89f90c0e03fc133884b04dd181e30389ea8d871e346ff469d81fe11e423e8b688c0f03fc23c847d16d206722f7c113086506760ce89e488671e5c13543e18f2e37fa135c47908fa17642bf419d833a03fc13583e10865117e3c689f287c31c3407f87d50f5a097423f847d00421c843ba89ef0f2a1e343cc8c9313da27cc4ec896b12ea4a9a135c26b13f109beba389f284d7155413783e113d6067407f847f08f210944f9838908be1e5438286730d261afc35889e313de181c12489a711ba09ac03282191395117e2aa826f07c227ac22f8072884b01cc212845f8a76053a1f0c07304ce03fc42589f3084a1754363814e84df21cc07f4205900e1e4a0cec55513a6081407f843313f20c6c4399269033a099c03989f3029e212c29d89ea840b274c07f84f308fe11ec93a88731ba638120cec6c10e0a1d1a07fc19d01fe005c00d8205010609bc36389f284df06744f9820501fe005c361824789ae08fa0cec0ff040a06744fb884300c61d343bc82470fda0e241f0869304dd0f8639d873508f611fc3448479002e430485c90cb2192433434e86a32c362bf414f88870471091e07f89d30712091c22f87b3033a111443d871d01fe0bdc4eb8e6714ea0814031801d002e006cb8e89f730660d3a123c7b313be091c34989f7033a0f8444689d6848f03fc0ce87b308fe11ec39a868914ea0674102838913ee1de442180632eba267c4d3928f11ba091c135445f81fe005c00d82050a76020a102c19d10da218407f80170036007442189d313ee22344eb845f10ea219443b8bd72e3a27e44ef89ed05f20e043c089d50bde1fac4de895711d6) (ReplayFast.packedGroup 6 0x11fc23c847d1602120c571817515421e7c9158ab304120f041a68a3284131074228417584ce217c8bc8a792b0e0c941c2809b08fe11ec1dd83d3077a28cc55987e1051e55c45468a4d05ee298c93a8b07136a04be1048a1480df008404e806f158a0f841a783cc80df2af404e8ac3029e1fa43bc885104da2afc13484832b5a2ae44cf89a1135623ac4ab806f154a0c741a8835280df2afc2418ab910a211fc23e87e1245610f43cf8a9106fe59cc535828f2b0e29fc5488abf090a120c3bc83bb07be4dc45118175147a10ac548837f064a1e8c23f801708f608c411f825d24ea0c0456088e3049a26d403788ff025e040a136cabd10a21de43f487ad013611fc23e83c715821a6c3da89a1135223ac4ab888907021f84915874b0f362a4455c837f186e288cac383bb2ae228f4aba82091409053e01087ad013a13c4272847f08fa053c55e8ac304da0f1c560869b069e028456288430ef21ed44d088eb12ae0e043f0922b0e961e6c5488ab90bb616f4ac3809b07ba29ac18c866721a50e0656287790142210c552831d06a608dc1df43538fa24634bb28ab90b6e17042e98119144509b60a7809d1586008455f826909062ae41f080a110861cd4ad689a112ae0d4c55e802109062ae41f080a1108656b44d48961134223ac562831d04da51c21a9c02107c202844218ac515861dec55e809b08fe11f43cf922b154a5d64535831906a25d9485a85c1080e288a1a8c79f08f211f4616834d823215f218eca910d9a561a134c6930d4e09a20cec9b11bfe0f843ca86cf09062b6c42b8ae0829f008404e814f15ee0e140ce83c715ea1a6c18e8adb0efa1eec4d5923f069a26c41a7c7951bfd0d36133834d08aa217c20f841d15f22a1c55583d9051e29c218ecaf7070a11fc23e83e10f3626c457c922b0ef22aac3db9257089d067657b838500422bcc241877b0d422b6c1f089b10efe1edc1a88421083e267c5228a8712de1dc47338ae724462bd20a7c021033a26c442b8dff0f2e1e540a7419d84ce217c0ce8381070a0de45308b0b153e081455883c3069a24444ab822b046629dcbac8afe840b1eb423f847d0fc248ac3a5879f029d0676133885f033a0d348bf84550776107c20e8205151a28dc53e83db0fc255c450e4205813a099c42f819d069a115420f841d040a02cc4d4896122fe026c95d826d28e22acc51d83db03ee2882136c5e70c4508166728a8b051e2ac20cec09d122625cc4d188db0166067404e8aff040a1a4c35282698d1a1da2102c26708fe11ec1028b0524e61ca453082691515081604d847b040a12e4a008a61063a1cfc8614205813609b4530831d0e7e037c779419d84ce217c48989a301662c2c48a896111b60f1c582819d0136081453082492e9e284c10486250b8228c2102c09b08f60c7436090c301be12e4779419d813611ec34f84b7097a298418e80df1dd502ce133885f2c120d3c3de8b010d360f1c583409d813a2b340ce8ab7016608145698857070a099c135885f15aa0d4c48989a3069d0d4e00b801b003a113c1a6917f154e0eec1ed8a3f0fc255c4b76426b956e2b341028ad310ae099c43d8ad708462b34569885704ce0e14010809b08fe11e423e84551226268cb258ac90f2e09ac1a987b10ff61ffc85a8319063a1d043398cd886a7243c947891313462b4c56585eb0e921ee2135c45f0849081655b827315ae213c211826b04ce21ac56a820507b20f544e08a6d152648fc1158a5707021152139c02104e502ce010819d013a09bc059827390ca1b0c05040b3813a06741378ab7159a2b4c42b838504ce217c56a80b304e60d3c4d5923f06a628fcabe83bb07aa5d845494353813a0674137835301650f5e2e0862486a707f404d427395a62b5455b8385159a215c56485bd2c96267c4d4922712c22b24566809b08fa11ec31085e70b222b2cbb1847081672b4c55b8acd10ae099c42f8ad50ef2026c00b847d0036007423d8a0704e626a44b080b3159216f41a986212dda179c0fb8591147e17b456540b3956e2b34569885704ce217c56a847f08fa02cc1ea83c315262a9c3cf922a81672b345698ab710ae099c42f8ad50ef2281c13989ab247e0e1404d847f08fa55bc6588451147e2a0420e92bb154e02cc915828f0f363362137cab7159a2b5c427826704de2b4c43d838507ae10345668ad7013611ec21d8ac91b7e2b2c2c4847183fa28fa21dc385109e592c4d5923f2b050f5e5668ad704de2b4c1c2884f09e211f4275847b084a117c564964b133e489c1eb8dd715260ef4553843b0c2a28fc2c88c0b15950f5e1dd84f109ca005c00d801d2dda17741e983d707822a4c5368aa70f321c244a5445f8776005c00d801d0bde5d84b7683d3152510965698385159a2b5c427840d940e10343cb8ad7159a11e423e83770afa2b2c07b85eb0b1510365038ad315ae2b34564975706ee267c56592270bd62462137c84f04ce21ac56a826b07b20f541e18a6d15262a9c1158a5705ee0a3c540426b909e099c4358ad5040a270491f89bd12ae1f348c68ac92b0a0e041c18a57140e1b24b8c4205a97a18342f385eb147e15dc565419d833a081404d8217802e008429c8dff0f2a1e641204205833a02745668ad710e6099c425974715a5067656a80fb10d22b5407d8843013a026c56b820514ae0ddc565821715a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x674272821b0bb607f4080822b11e63a0443482668203026c10784f1003a080c0be9183002e085408e821b10ce2dec08082168457036404d421789e200740be84e50bb62b8c5198ab315f2293492c8aa0841304440374205879641720fec19d089a044443b806e833b026c0ce81d38a7e01ba0e8c47f08f22f8a0cec86b0f1a1f0435e878d0f8a0e74a4b83ec82eb21bc57a41118a7e026a07fc36106da11ba037c06f0e7e027404d847b01be41a2037c11100de11343ca847f08f21c1433986c104ce026c2a087431286067407f836106da11bc2028174833b207cb56817588025c520b3c2cf029f00aca5541118136037c088806f0136005c2a0816704ce11344a1831f01fe0d841b6846f080a100412040ff80de099c4a1844d013a026c27884eb029e183c101812f01fd059e04e847b0e7e41a2088c09d022201bc23d90690e7e32a4226414f813613c423f847d09d611ec010831f100a080c30a859906be0dac237412f825e2bec3838a4e825f04bc52285eb148504be2f885f715cd044604d8541013a04c4037853d08fa11ec052859101fe17ac574848315b103fe04d847b01be25fa052c4f109d60ddc307406f8f5a027404d84f309ca13ac010806f086e21a418f821504ce03ec05283c7069e2c1c50a8b0b0d3603fc550838d03361d2c2378ab30f96086c101820f07764cec57c8a4d146604a40b383a703a2241c30e8bc081ff026c4348021069e14e427980ff0fc2157a07fc333013614e443480fb078a339c9238a62814b01bc43480fb0136085404e80a5142a2c2c580864d134223ac0598aa131ba083c51940b3813614e4434831f09e6066c14d40a58136085c037c09b0a8201bc09780b307aa0f0c0528a9f040a2ac2052c09d025e01bc05983d507860f6c07f83d9029e111c22483bb00420674133885f08fe11ec08886c514ce0d343f0843d230655c4147899f02ca28e453d896f11920bdc05286bb24ea2a7434d824d02ea250411787c282eb1c34b3081d3108104463bc809d0042067423c847d02ea09a43db899f244e09b408841758f5a1d2c3f0823714d104463bc809d0042067423e847b026209a418e87e12ae20d1c08884830b7a6634bb185e70b222ba2088ca6f051e2a0c17b822b14b103fe3d6847f08fa287c51087e124561d2c3cf8174816704bc04e802100de067408880ff041202cc54c81fd2d0902ce037809d025e044407f8209070a00840ce80b31352258411883d7143d08c604e802100de0674097811101fe08241c281fd0165082627884e500420674133885f0bc211ec57b8a31153e17041bc82312afa1144525841f0ee22a2c5768e67160a127cc3290e881ff04bc088809d004201bc0ce847f08fa03fc1048a9f06f20c94558922b0f360d4418c42318462244a1a8c06f002e107c545828f04810c961bc841d0633309c475891108a108c64768c26841304bc0888431013a0084037819d070a1ee407f812f022210c404e802100de06743d6847f08f211f44d089ab11d6255c91f82090f3648ac3ba87cb0ff216dc613857f151e044c20e8231140108264d08957134e25a4037812f022210c404e8021033a09a40fe8a9b04121d3c3fb42098de61e2c18c8209151d0c661478cb114f503fe097811108620274010806f033a099c42f847f08fa0c6424183250f4204c407f8c99245616f4059893f06390d3654c8a9f070a02ca192c09d004201bc0ce812f02220c641e3832504ce217c27284f10bb6099c1a6873f09ca13c42ed9148869b027423d9100864b16f42ac8af715322bd434d8d44863310c404e8021033a2b8454a83850f7207f64d088eb184d0446097809d004201bc0ce811103fa0c64098834d15c20e143bc87b9133e26ac480923f074a0c743f08324869b027407f877d070a1ee44cf89a1135624044ab923f074a463418e87cb064b0fccab8957d068d0c76554848315590c6623c847d04db1e7c1a641fd822204bc04e802100de0674133885f09e213942f081fd15ee28c41028ab101fe2bfc2e0841d15c21e04bb2826d136e284c91f823186f611420fec4f109ca0274010806f033a099c42f85e1022204bc1c2877904d21edc4d489ab12c248fc0fe82310f3e0c640ba423180421eb423f847d24561dd43e582308633005c00e811d18060f5c82b8a0d01fa2b6a0fec38509e213942f0809d013609b4abe81fd068d05d6513848314590446097809d004201bc0ce826710be1eb427884e5078e1d2c3e588310fc204442f0823102e909b608b85d2846308c41048aaa84631de41c280b31342255c3fc85c11442082620e956c82eb2bdc5188ab10b8210741048b05013611f423d917715da127c89f81fd0bda292a088c09d004201bc0ce87ad0e961f843ce812f029e05d4118811129ee08cc2038a6105f229da118cab1083a0826509837b08a2243c480842882eb1eb43a587cb013a00840ce8267070a1de43dc89a112ae1fdc375873f110d04be04e802100de0674133885f029e2c2c57c8385016626844d588eb247e05d4118812f04122aca097c38504ce217c3d6809b08fe11f43f0922b0e961ddc3cd8aa115c61a4433e812f146508c642f87ad09e608c455987e10e962a841e88a79051e2a3417b8ddd14c508c61de83bf046e2a820bac09d00420674133885f16162be41c280b3135648fc4d088eb133e) (q (ReplayFast.packedGroup 6 0x1b0e2ed8c1d2e550e86140833b08c205841d046c1a47a47bc11d4643804e00b40158ea081934dcc064864310ae2ee235ed84101f51aee00a82388d6712f4a5646a596322c844268b248d47629400f40fb9a3603ec36d8b848d43087c8cb82268d3b2d04b9a8b3e8887110c050469580565f72348cc0517ba301c606468d99e62e4233eccc5198633b44248cc08ca71ec4beb43d596da2dcc1e183d516d5193e15982408c9b1634b5d423584f6537411a463d808a145cb0588a3236518de221956a8c4b011409746218b3e311a306c1972a1d181e00494d88be315bc6b745778aee0dd22f7c0312bc653ba2f4c2a12b81174e2ac8bec8b8323840e745bf832a16422dec18f2d0256e22ccd3bb0899165e01e834303660554b0045918c3a1674ae34217836a056c01985a901da03c49049825042d162e0cc818f1f89162695082248aff01b47a68fb082af00cc0ad97cf033e5ac40ed81568aef00c4a354089a33602222b1c02931b1157e0ec817c8a7b079c4ca41fd839a07f229cc4b72909140e28186d90cde51cc3048e9705661c2c3ed872d288d14a61b7805301ea007a27bc4bb1d5513ce00f84f18aa203d2275c01902f513967c68f750ab23d0a0d3c1a707b10d661ac8365051a4102268c0272a52122a262d83f26fe58ca15dcecd03323b4a0d4c0ed0042010415d834303524d3c32e95a089533b7c0c78b9e89430a9c15290b4893f119416b97b90fae364c4d9827b09de51a2243c2a1238512161118bcd044d11fe2688669165908c6154823088ab09f422a447d8332436a23dc18d1f9511e61a181b32c0511c60dd845b04410f8e3f883e288bf58cc8c1445581ba23620d4c1a9281e5dca228c3c721e5113e019844d81da007a224c57329e1111e2b883771b7110fe1a1803d0dca0abcc1d8bc72c6655a41d59625069a4eec6428325028a051a21ecc833026651400f443bb00e3d4a218c6e50a5a58c2216c1450b2d10ae75198971d4d10a615993e71d2e2cbca644425802a08fa210d5eb12510f3636e83cc880f101c801441d9e2a5ad480544178b4e094a206d8bd00d9101eb5a8f0c8803039c10743f7abe2071c30943eda6ea411a1f0c8972b790f7e0cc950e86f701348ce892723660deca8f43dd913202aa1edc05305dd0f6618086e504050f5e1fd83f6841f013410743d383424d121e8d8772a590f362d68252878f1b949e843c584fa606c8a243c1a59e5d8411f43bf8b5209a21dec6df056e50a21d3c5a906010e96372826c871304fc0c143858f4e1ea425043818fe62eaa1bfc08f2a750dee0e382c90a510de613785b4802f005c3294377802e36da1b6c0171af50d4e00b8bc480e3005c0384351802e34521a7c01728710d3600b843e868f005cb534145802e0512195c01719390ca600b9918864b005cb174115802e045218fc01709510c7600b8c3e8633005cbfb4315802e528a180c01725fd0bde00b91ba84e7005c95f426f802e1f62136c0172ac909ae00b950884d3005c9594267802e1c9211ac0170469094e00b84f6803f005c00f424d87560b9414c4247856e34e2122c60b014108c618a8320845716942d396bb2e91086eae78486842f60a4a11421581ce083eafd9482841315642e34203b2ea0a6a0fec8a92821074e737993683a316942b4968e839f112c180419d8f0e52320c0c199274d05f60cf976c82eb0ca4195887c8263094c3599236825f073428b818f29b104463cd936482035b94b6995790b865f1c90c84c481fb009c24640fb909221345db40bf8da6379a059c5690bb9029600b84412d4d028600b938532b220f204ec3830ac648e204dc02900da0262042c24529f501ce00b84fb0a3a189c27b935325ca0c9a037c3af0539007628d84f9098212b4c7f84aa803713ec2f1851d1855005e04d853f002e01cc04d84f308fe11e423d801b0d261cec39a874522261a2400e806f04ba1da41178cb5010a34741528ce301aa03146349326810b11e400b80730e76006c349801d08fe11ec39a868900de09743b4822f196a480c44381d110862c1c5828a9d15be0dfc1ee8788803b005c039887704e6006c349847f08f61cd4344809b0a82007439d8bd7010a11e40528377222a443c882812f0cee05d2037c06f003602743538db516090276530869b14bd01be00d8693002e01cc421847b14ae2b4c6da83890d462b445678e670d1a5b3c5408ad70e1a1cb421681d115aa02fcac7401d84de09aa00dc01700e611e439f9110802f005c037819d003a02841048875003613c4272847f08f649d405985db0222027409880fb01fa44dc059801b033a044404e8181003a02841048875026211ec03784f109ca176c23f927501f645ac2de8273093e0ddc56c40fd8036067404e8181013611ec25e84b71baa16f406f8f0881f7006c56f848315f902ce037920f0411021658186971611005e00b806f833a007439f80a0802f082400d8017048d006e00d86bd0d7e01ba00dc017003611ec088809d00de41a43c791dd23c6021200ec09b003a03ec43b81d2803b067407e8b0b033a00743c883990f56026c2788021063e21dc995844d10061f840e7820f0166105a07ec09b0f66074a00ec19d013613c42728017003a086c10a820f0bb60474080846701f62b8c50a8a3315f203f474e41018136083c278801d040605f400b8215023a) (ReplayFast.packedGroup 6 0x1ff44a5d8f716de06144c38f529293251c8fd8f8c928f251424085072762594c0dc863109aa376c4ae49458e7a3d824a1c5a30a3a09a249fc5c3099e55e4bba8cd6846343ec144893d094a0b2422a8230927b192c881493ba362431248cceab1f263e3c369876b104e1d147cb48db8e1a24620f0c62709f614742d196fb0c1e0784940859511b630a4a7349198b46189c28e92e509f609ac00d874b04a61ae40dd94e7185216541b581e106a65bea3bdc77b3035045608a823887630ec490f491787e61de411c4915ad7a0bca489cb7b07a90a26c3a8f928113119414480dd0111244601982e1178e0d32487c27d0066361c1548e6b047118ae31595449217035c3f88f96811311646c58088888f0704223423184fa08c2454c465055622a243cd73d2f8e5c02248c49110f20442483cd351d8a34c44388ed48e9f46743a740b38a02164c2c280b292071554c77406580ca2c42480c6e52d9923fe2d782528517099414547b98f725292145c02518b906b60d685a90516546247bcd6108dd05f60ec817d2912067c1da84ed3219105605c80130829005e15b83bd002e34eca37482f889620ba02fc6df00be0a6ca64922091e33a5c9f382690872524a477cf430ab23e3222bc2b31d2e4f9ca4a864f1a7610e422b48eda29a521482f48ebb13254ccac9832091d3063476f48e1a55e61f246fc03d27ce193c19f831c91bb0664c8742dd85ba567a052c7ad0149130e7a1920b1ea5124e641981301de5ffa223c501088d10be2618d73092610ba46dc1bb2f8923662d08ede893f033424f93c691af0a9c2b148c988ca232246ac08f2a85234e35b8df0919b1914a7648c985560d8a463ccf10bc1230e4629152917315c4c854889a80a08f23c9d641280a15d43c9940e89c316dc5bc8f3a87ef01049f3866f056631a411e400988ea167c04586d309c2230c1218989125219dcaa194b10e2600242c1882507ed1e662328804881f068c23282ab075e22a4207879910321ba414d47e38fc6222245bc56d0b2522d62b694e2861b010433793e7061a4f6211ad7b90556604c21e9701003208d2454c1a33001228ea2f8f928f670a9c3d9488d8cee5c12192d3d109ea56ca0a3c325028d222e9fe889691131f9412948878dca01ba43cc52304d521de2b898a290eb1fd444f889d0c2e471cbdd981090e309243e8486f806660a403f407b844201ec111486d85420a9487948678a8e176a084c109084921969b78fe690c70a94124809490c30a8481e485da3f261c241ed2c310f50476a5c8355023920c6438908c8493227c12488968eff112c3bf482f854200a40c991d0905b5b1c8f0482bac4a36523e9c64b0fa520a6b4d9402903b06543f7940d0672227426f8dfc8efb0abc0dd85a9310e0ebc3be93d106c61b9c1038326901f0e8c1f1480d8c96174a3c1c5ab0b29114eb68837da7ce1e0cb8b41058b3e039ca1f924b0b96040c082845306fa241445c95a49017118422d83748c0f063cb4180050c0d202631788068d4711ccadc859f11421cb2256c6a309590ece28083b32cc5201e23387ba900b0774401c1a304451ffe31781dd31ea06943ff813f0446218c30947ff8b460774c7a8b6f027e62ea3eac64b0fcd1e2632587888f77056c3ea468988ea1eea1bdc51306f5126eb678689327e126a3fdc80d16dd1fe60ab90848fef1fdc62190dc8fef066479c47ed8fda43740c690868fdb066464f47e18ef652520c4c0e703125e923ecc4b728f2514cb7047d7aa06025a3eac1b3044d1f4e943962a849323944c8919d04911f46152953886cf59ec44b960686cb0d9c1b2806104e51f3625a963c8f9757544a894788f1711cc3c5941c8f2312acb0287908f771e2c8f0474f8f761d3a3e1c19f043d1bb644b889d1896471c37697828f7b1d5c6e647bb8d0217d4a8d47b986ba0bba3dbd4fd26f11ed69e88bbc8f5336c43d48122887b010421e47b383325afc0c047b1a46e04c4cc747a9a432046a3d3c7e916dd1e8e1cf81628f43186cbd9479d8c8a62523c9d349281115ce2b9856b06d91e466d8987e8f1f484408847158ad24d42217d3512b35092615286d3059e14644738bd1237a1a048f0951b21c21c541249401009210bca36478b915a1cb23c4c02b054a34bcb5047819042485c338849a87eb1e641fa465fb30a20e43ef82528bf325642fc44cb8996197a3bfc2a1270658aa3b6c76d25d11b763f986dc8efb068cb6a417f834605fa1fac7db07ea20723bdd3e70ef31e0ccbe47778a5a6522122c4ed04890f8e15183e28953024425442bbaece0aea039c5a300e51dae2888d9e876f1dac1db4741811e1d02364c32f0d911b068ec86c08ee313d4cba447f850a11fa088c7b10221080e27a82028e530d94394433581160cd23b4c609289505ce32d81728eab1ea43aa474f811a3632380c0210e011d3625d8c348e971404615474986fa385a1ebc3d726e10ede3b083b68e8311cc6d643cf8f4e0f3a398c84317ed005ebe880168927130c249472d811a24f2394c36f16451c96c4993de8e4363b4cad471d83b662fa108c211041a021a388c34f03e51c1ea4b91b5050608ea36ec19912a91b6e1b0837105191b6666d8cb7109a054a2a9d76f0aa51b3e019808312064eea366cb5516ae21145ac46c98fca15443ba46c582a61b146618cb88d8b337c66e884519b5))) (q (ReplayFast.packedGroup 6 0xb4c16a98b9233609dc234853b04491aa6bc8804109820074b4a82bd0b1a19c42bd469f833e088a347c0e3099e2d720fbc1dd0b5e07da346c1db04f11a2e0a288b68cf73bbc78e8d2d1a52218a335c66b0aea447233cc28f030507deaec81f70c29190e23a8519011a167c0c798b12892225c8ce88f90e1e4a2a2f9c6310b46147497287008aef13ec94f88310e8d148ea9282230a0f05240e380232aa10a26b50889f112e26448ce85190d021d3ca8d88250512241a27bc0e3327112b615380988937009c25e867a87935b9418f96d28763146c257992900265a521c4c7391f210d4639d8f968513071cb7d42318a36130415e8041003a5a5432e85470b260dbc3459604842f0b3c8f095050949085639f8eb683ef54341c441e7b23645ea0b7c2a9300a034c16a82d30aed034e15488ea817f4d047c68051a67a014479a873900a2034c31884fb096a05bcbc881e10a3606246b9873f01c600847558f931f2e3d8402286d3059e02fc38b8675104a209cb0284af09563e3c009858d2df6148c0fb81e7064e178c94f93a529ba18fc96b835083c33aac7ba84b91f0505be04684b50e7e02b406f96a30e863d841678f8f05123e0c7cb86d3278a26244c98243115a16840578f53038e0a1427193aa81a74cf402880d302de3cd40718eab03c23d847c7941d1156264439f87391f2e4e3c7c941e18a32038c31884fb1ec25074167979111563dd44c887391f264ee410b882503ee5bea0b7c0d30e863cd439c81e11d56011439f8f611f263e3c7cb82cf0da605ba0f0ceab008a062439f873903c220947b08c951f25062628d84c72685034e9d88f35015a4ec47c1808d01be134c39c87432d461cfc9d88f611f263e3c7cb82cf0da64f144c4898b1326090c49588ad2cbe17cc057405180a24524028821501a63e34b78870d03121e3c78684bd2219062610a84b500a2034c7c685d720d2400c0c48231220e12ec7824231859e5bc406c803b23da6684caa829f18ea3b4c78c8efb2bfe3b820c4c0511f1a036c86240d3842a12d40288f8d2de213fc9d780d30bae06dc11883b12022418c8539165031243e21d8d6f1095a45ac801910d288a0a7c38696f1095a00bc27f80df0b860f2424d80432cc20eb625a825d0d4e1a7c0439719176108c6028893a842b014410a8f8d2292036406d90031e1a431498c8c74842b01448a48231288a0a7cb7884ad01be014410a91b1075a4144883802d05b60ae48a043ad853e01441d691bf20050eb602890bb1292586c86a4215a75e061438696f1095a13fc06980df11960f240a580430cee414484a8ffd042a44fa118c0511f19052eabc84cf2d9e2e4a028d33d029601447c84217804e5074452891d07621e2a028c217096a4ad40288f75097a3aaa028c4b5256a06d431880ad01be487c0ad9181263e43ec043821f00a2354c21a9828842f08c43188217075a13dc79a82170a0e3aac132802718b9141ec998f7489ef08c47b043ad89ee141c6a38d491d3e3cccc5080270759141e8df8ea91aae35541328c5d004e37647b944f780423cbc6a68f5f1d4a5b8449788ad1bb2468c7ae82c927ae4f9c7b24217836a18c405680df243e056c8c08445043e071c21a82171e6a056c0188519059e46fca8d95371aae22ac14f88e505fe0974c029422842f06d48c080df042d08c601082311e690eb66ec8f30846308c40da808d0a323aac7c883ad32661cf47ba8f930847192c48543ad9f2208c475581b50c62038cae482f10d523e0c7c9952327ae0eb47ba43b18b3654421d6c74501c606d431884fb0e1a4ad42b895f327ca21dc29883770cbe4ea423280c91aea3762118c0e305e2085e318931d07621aa410b414b84620eb479a84f7096a3aac7a18f911ec20114012941d04ca12f416788ab114e3dd4472889305fe019c1c1814b024a3d84a0e88ab13223e441678c751ab2357428c870d1f261d1c05f93b90546210c33c95830846484a27bcf911e6a3aac7a1828b1ec10eb67c88f35015a08c41d690fb01be3d847c185070ff90eb679a80ad1ec246fc7c1423184623e4407183ad096a13dc9a1851b1f050eb679a80e3075a64e439e86431ee90eb6071870d075a13543a2893f2d9e4794c68868c875b00847c1873d12321d1446d42319f2209f405680e30e1a08c425a8745075a5c4c029868f1f0619dcb6b8bb0846302b407182f1128a3e0c7ba8947015a038c1184945815a038c3869579099e5b3c49fcb930cee3e0a485c4730da6242c8e7456b836a01ce2f1856b00e5242e491891b0c2e23e4c15859b31e5148e29185a304a51e3e010878e8ff7232c08044ad89fe146c01780550992034c256478f9b66007401d96950e3364fc3c746438a361d149a184b51f2602b432184730a320234369864b0916248c48d861711f260ac2cd87e931ee06ec485470189f6168c28e8701253d1aa68fa8944876347d47ae8d53036a0ec210bc631243e06d40ad821f086a00c4354848123ea1c646a6821700e61c4238cc15b25ba4512283c631059e141c38c84b52dd2376c7a18f751f1e55e4382894a8e3319dc31882cf0a22141cb70892d125e26444568719015e20940e396fb127e3de40e68c6d1e9e1fec7c0493f8cee1c3449f85f71f1d1ff67ba863109f60bc438685c3099e55e446585691bb600843a38d5f1e863cd47c79405059e) (q (ReplayFast.packedGroup 6 0x536ca6c873322a207341d3909e8ddb156437694c08f6b5304ade86ed8b3a1bb238dc3a700d9163e39a913c87931ccc8a840af80aa65047a180af005a3e347c988ef0e6643ec7c884890c96248c6a086171ed61b9439a8f9712c650c43da942c815f02bc9d88f42815f65047c9802d09f6147c37283a7060209b42cd8f831ea63e3c39980e7039a43ec7c8864b0916246c8ce9199015e4a240b84055ab2e01541e4858f1e051bc615285592982192c40e8f2a8ca73ba43f88eda8bff1674239864b101a43f4a0186f11706246a2c7cf131dda3b442948f0f0dca09b478694c10c961ccc78845299b9e22748e388972332529c76f83a7078e3c34aea8ef8879300cc1e4405580aa06f69a08eaa80ab06f402a820d1ee9015602a820d1f25015629280550ca65b94ace820d0b6e00cc6ad8f911e8623bc325802d091a35047b5814512d506f60de96d30bfe3e3427d85a30e350eae33a817280f700cc06f84fd00f61b7c74b93e70f7262f434383ab0a51079e06f858f03cd26562be879b077908ae318881705865f940dd989b31ee55dc11548aba6a22582291c4650366148a34cd4e52892227c34c9838887b18c42d488aa84a3165cc0d843d04a20182345c03f32621a2c00e471d876a1c721d6c22f075923ae06f815b11d5264e9d296ae931703648f692052af2133ca2d822f0421261e2d1895504ce59f2106c02f275e03644ae820d28f525f63f78bf290ff1d7443f41818fea0a9c25692bd113a137c8e3818092ef0a941e394e121de15540cc8875012d140628f86310a0125d605686cf80421b3a4b9c0df099e4d0a4b7d8570a011b3e01a96750d9e5b92280c5012aae258437085f091ef008cc58933520dd21be97896168a0f141c113464790562494013804500d6224444c864725d1158645685608c8f0a7c323886c9057009c450889525d2582c14f94ff10d91dc601380451142225497483c12b6e01ac14f825d2e0240d41e384e08ac3009c02288a1112a4ba41e0806b053e365412e97010592526c81b426d89f609b2228c19908a1154e01e85970aa514f66b288f688f3056c06f86e50c6206d427d83a7243e087c1368d650e210f2606f851f00aa1324329895d0ac243fc1e4919b0c5a376c29e445b82b600f40d98597068611e4c31811f18360064a13879710de116cc1193bc8aa70abcb7e882a8a9b60fc41543658dca00ec1b282b126524dac99682e30fca05dc3b883f325fa09041c586db0cba19c4a0280610d9215242a6855292db008c99a82651bf6582a255c0211b6613046f9879b007613e428f857b0d9e152438d84aa834f35b40d3496b978e20aa4b4c4a132fe42d24b1c7ef0de925862d4825286f30de4129495d899251024acc3af2ef1195632a8cee8bff13fca3d96d32dca17fc38dc71b2f31069e15881a7265924ee17884a105463a9a0ded7fb2dc900de0de80371275255e372983b065e10fa4aac4fb0bc6486c94f49518c4e168c9ac96fa874b13ec1d2478184de1e024a5c03f09f21334627994f092925264ce83c709410e9e28f84fb074d251e27c82f6922f3a5c9f389170f7125161f4858d8b1a007249fc2b70dbe5b4c91092c12e2d01ce0c28072927b00fcbc2493b856a303a47fc51d11fd1aee19d86ba8b1b13042c6859892331fc495e474ba9225e62224d42908924d1a38cd579099e1a4c01a87b10b860eb459a961d02951b3e26084f92d2a1c6424b43ad8d260eb40438b3d2e321a6c59f43c58e860f12354d7910082146c26082312d2a35cc3a54599a80a0af20b7c27d007a0aa4c0d816f194e60142cc43e98a3a09aa1b8c4f90a3a1a1c40842efaf221aa4118407b80660accbe58e9727ce1ee421c8779075e0bbc388823906e20fcc1f486cf0a7601ea12ac03d0dbe0acc74b93e7299a10e4c0d823905de23c412a93cd021a007a1edc6df05663a5c9f394cd08720f6c9bd490ba5421a823dcc6df05663a5c9f394cd08721ee20f3c0330996079a483c04d32790afe0db82bf26a923ae2698cfa83cf132402a96e52da6403c0f3808091b70e8cc1d48b9b1f61fd4cb64681859e1b4c34086f921c20bf4ac29291297922deb78862d01b207742d781a1115703c4c9346578dbe09ac47f849e8927124c32b981291170134aa14105831604123a7c5190e9d1e060208780813b04a404e4115807a045243bc4b727fd05f6c45817c8efb615c3be47fd8b3e572a1d8c4c107611d7e25b893c893f0acccb043318662127a169c75f05a51ca628088b88e4b0d7439446e39ae61b8a383c7072e8517ce2328c832f7220ec064458f81be1474316803300aa403c26496e52da65dfc2a18ddb0b1e13f43a3965925c246122bbc15b01be06d42f985768a5314a417743c189424ba209ec13d24020f0222cc26f10310b4e3ab875d0eb215d4b20413faf264764b1f41198082133cabc84590b85045e08b867105520c3407184f9008218b428e96e92be6482c135874509822064c61944f0d7204fc0a2801f00c2094416980d2822f0aa407184f900820af49ec963f04821304138856d021a045c08c801f00c20dcc0a094af0e491ef611e947704811166338827d01c6021c271890f08ca116413b87650f7a4a943188e892c6e088a3c7d81310d91c3e0c7888b31610b5622a80dd178e119413e8d8b069a0b52380c6d3054e4b7a16ac27d01ba) (ReplayFast.packedGroup 6 0x3aacb2f80270912122c3c3875488a300c423c411d80aa11f41d387370d1a482c08e9133220a44e489a90c12d7a439c15095c10e7644f208ec47d041e22dc397811d00aa11f41d3868d2416454c7298e4f22963c4cb1c8451321d0476026851300aa11f41d3868d01da067c28f80313226056c0e3811d18760c04ad984fd21e522de39b847d110f1cbc865468d80aa5bc4376847d80aa221c23e910500220e9c86081571e0e31ac399913688fb221c02a868d074e565c85c82a508fa2076781978f0e66444223ed10d01da067c018991302b6071c08e87d72b6611f2346c88700aa482c38683a70dca1a341528dcf029e225c44d82c9233a247ca8f96b7038e644c037881d02ea12e44bf87351df257048b9468d910e00441d380552416431c8628de31bbe1a340ab83c71dda2374179468d9bca008425a84b9096e3bb434690c8910f0154b788f751abe356c44383a71f060134acb8f61116e4674a8f8733038e3e44c8993db1d5522de7ba80ed033e223c48d803d02ae4ce47554887ade212d487d81e10d1b00c4c8980df0d1921be3f79431301e05d240ec73322911f3e39791388f6b1cdc86346ed8e5e3e4a324c6ed1d55174e6ad8d5f087d0e1625e8bfa841f1cbc8894005831e01340978005041d05d6bcd804d0a2600ac239808d054a5a84b078883029e225c3c386490596249c0ba83852cbe17942a28941079e25c496488f90f9e256a2adc7ef301e50c2283c2650c8d1036289804d299d0ea68d4932521310e9614f8202839f11cca0a40af97060ea202ac72f015e444c0578055074a565c85c9335054a227c4728733222209948ea82c90e6a1b9488b81cf2c66436a1d2c0af26823dd21c3d335054a09946248897113647548ce889305965df404e8066835b141c11140af815e417439981ad015e01540138045014618b48ac84bd070e3e4ca4282292296432c2d184fb04ca5c0cc81438780aa1ccc05781ad22b212f43168027008a018c27f85d70e6e1354865826500d6224448e94790ab6452a0d6c0af20ba1ccc0578055035a3e4c8a980a3118a456485084bd290a08a48a590cb09f618c4aab855518250b661328c1329ca1554aab806c835b454c06c80270a2e456425e873721960994b05963d1122071c0e6891d214251e40d6914a815f02bc02a82d91e861ccc82d8c6b002240ca16cc73320b631ac06d9032815f02bc02a873305b200441c3801121920e948a485590a521bc21c3c4bd133a534c20684a085b31ccc057805500c60b643da8c6b0c960e1c45b87370e6a41c4867859f03161fbc2e947b58ab23e442eb88b70e6a12d484f915d28f2167c0c587ef2b9d0b66316806305b231ac1c384ff0bae1cdc26a90c50ab706e44c343878e6e3d8216cc62d1f22452427f85d70372261c26a42cdaa3e468ca6a83872c1502be05782cd00aa1ccc2ad801105b2024481c91cf097a1dc4492455b8ab640cc16ccc6b20b502be166805505b202bc39987b52982192c8a847b5a2ca004463590d08a530a9440e40af85b2015439980af218e128e6359150815f02bc16cc2cd00aa0b6446295b50e6600441e490d320e612f44a442d9859a015439982d90946156406d857901b21cd42948c6b22ba1fbc5ad881f173914a601390c9219e12f44be44a3a85643141e4cc6b22910b6639982cd00aa3e3416c8f6118d63e4216ccf91097a1f2c1e480d705b23d4a1e4c1cd117d0b3602a80270a520b3425196a1112e467482c965b0791128e39b903287930e9c81642cd80aa14a41668c6b0792009cb508897233a227c4848c6b118a526c1648733074e01b439a90af25de36541d183e321010b3602a85290e6e0b3446290c6859b1cdc39983a700da41d425e94d28267009cb50889b1126225c493919d054a01140468513029e547c25182cd059604cc013847302ea249c15284b9014e52b4b07838512ce098c8fe452980aa14a499e86ec8de31cd48ae46ed98d61ccc7c8455ba8563d0a294c737267a3d82057c0db1f1d015605780551e050ea64bd896280ab02bc78980af00aa0ea4294855b1e0e00acb50889b123e5adc1d287331dae3c6c39a86f08ab702bcacb8eec8a530ea4057855b1da214a4787455b875202bc2abc0111dd90ea62ad83a9015e01542ab85d68ab702bc76880af00aa00b42ad8f0d1e1e156439a8f170fde2fcc39990688ab70ea428f80af00aa03649a185578e6613521d4ceab015f02bc889959700aa02bc37687b5220a384470690472172443401482a5032a5a8444f8897113a24248ce91c723460b241668735222e207419c93d30aae156c26f86d50dae443c49a886f120a42141d498bd07c6436a3dac51f220a411c85c804d0052037c9a196a1096a225c1d3919d27c64214a41910e8ddb02bcca08f74815f015405786ed0e6e413c819905d1b9e226c48f96b70e66416a376c0af00aa565c37691390a3e430415280df0e6644dcbcd864b096a43f49a191328ddb1bb4372888722a609b43da488788020e9c3dad14b0a721ccc8ac440180da100485046edab2e1bb41d287b51b9e0a9444d891f2d6e1ccc39a914922ba156440e47b5a18a14e439990c88ddb565c4b580910f6a373c152814f05921bb45de81950326221c87646ed9136247cb5b896b08e61ccc8a486ed22a11ed623990c52152431c0ca87b492d71c6c02685130056)))) (q (q (ReplayFast.packedGroup 6 0x9409e805504da5e4427c80412d2a125425a83a51e0e3c3c0028ede878f426c8a3836721d90dee1738025044204f402a826d31a65e4427c80410146365464182c927465a5424a8251096a05dc1bd83a5804625b40ce42e7804a088409e805504da634c2cd9791078e53842d885b30aaa166425a81770e6a25dc171933512da43c40cc887485c73be478b861d0f65088609e8055004a09b4c69859b2b2e3bb486390c5008a008c0979071078e538417983c10aaa1fd40cc8c70827b0154012826d0a3e565c37280a3074e631c31882e3054a008409e8e451a4e585428b8b64827b634c2d385a509f21cd431886e5318e0e9cbc8959700821664b2094051bb2174409e836504420a74ac9943d0a7e088a110d59705ce1c441108d6130b90d96a02959700820abc444838b0a990b8e02a80211bca3bb486390711bb22314819426db1a65e4427c851f2b2e01043758975070e55e426785c31196037c39a867126661ec42a4857b085a04fc22c8021120204ac0ad85ef05ce0b8c393985d0942021c1ba822f18a239920bbcf0d12da4522012c0552f2213e4acb86e5014609b41b28d5f1ab63d847c88eab04ca00940bb862d128e1a1c1f496410b3213047c187351f2e07f47b5811d054617020fed405055e3224c09993e82ef028c02a826d06ca3aac0128f8d2b2e3d8402297911f2209946ad8d5f31a601043728f8f0a2e05dc16491b32dea229414f82a311820a6c7b583a30fca0f1c7a993a3039a5044b4a8251177905de051805504da0d947c78eab004a3e340228d5b1abe1b946ca829d1ed60e8c0fe81771ea507f628b819103f905dec6987e5287a565c1da85b102ee166429f87350a764da2012d5971ec20154bc88f9104ca356c6af98d30dca0e9cc6386311bb216942d38f531f1e3d0c2cc81cd0a2e00943e6426db1a6147c4c583872af2170c4658d5f1ab63e34338865d0a9209b4a48812b07490d96c69979109f2147cacb80410dca5f249b583650fca13046b996950a9216621c3c51f12e50e0e2b6939a86f73c3c76895fd1dbd09b6abc85c311961cd432285551f1e26047cb42378e6a3c5a10dd53d09b21d9a107c6e52c2a654c14e412b99060f1c2da411d8dca46748d1837b059261aa057c61d0fde167428b808d015e1e74aa740558e5e05d47068e11023a015407b91132cea5bc43998f031eea44440228023041e482c842821b221a62c40c78897113646748cc88932b2e42e4152826518924754033841f059604ac1c192308437083c0ba80551c1e15aa107c17522260154b788f75023a59d47818023008a1ccc8888e0d1c2203dc8878737070e42e20f6d0c72cb641c20d3cf0f1dbe16f4786419d9e22454484f8625229105d6397811d02ea0154b3a96f101463e4c789873322b212f41148507219505d608e805501ee05d4015967507925a8444b91990e66069c905819d0dca09b410d818f0b3e07b4107802b2d4222748e38897233a227c30b82a50fde50c43c492e70b963c447258483046e53920d3c055023a05d439983c92cea069c1ee821b087e083e39a820e887f00acb50889f0c2e0a94ae087ef28621e24322981321e10f761e48055023a05d43999675034e00acb508897233a0a940da8631074e0674b2d87d31e210f2608e80552cea05d4008809101ee008477687332192473c25e89250ee215ac2b0421b87923c32107d15d18d63c5a0bac11d00aa05d4b7896750c91069e2518f0e833b3b7c635909e82eb047429280552b2e3d8427f81a6823b05d4107821b02ea565c85c9105103a086c0ba959721720a948828513023a421437280550146037c0ad8451221a063c0028607012e443c0e388970c5a087c1bd81b30e4e61aa0bac1750f9e10fc10d83dd02ea0154386872f00563c4cb1c882b0c8e2494497826504be122c244819d0bc910fe10d83dd05e205d4015811d00aa028c01880df02b61cbc8508e55227211444758513009a452c8ac818f000a12dca6c94d122a6071c322862d0e6a255c29e822487bb05d4397847882eb086c015811d00aa03dc21f83dd054a373c44f88971136227430b919d2332224c8e381751c5638947138e2921263c1c635965b226e44d42b59133031e167c23e960b1802098ca7c80e90aa6054426c90e7117a50943d989650c4511f639a855b227905d610d83dd1b9e226c48f843f0e1a5adc399979702e90f7621f821b002204748388de31bbe430477684b908fa43140c795b90e9a0f7223ec21b002210fc77690c10972583408e9071004200ac239805501ee15ac2b087b5124a0734a97848b0dde1db221fc21b00220154051843f218211444759133226e1e243f7858e887f086c08e80550e1a028c21f82a51b9e227c44d889d0c2e1cd448f91c72d6e11444759149213e45740c7859f10dd10fe02a815b01be086c008811d014600848388de508a243140c7847d11d643243ea843f094111f625a84b7010e0a1486444798e6e432a11bd4f91801086e02a96f10dda0154b788f752b2e3d8432480552de2565c7b0811d1ea611e47c6859f0dd63dd406f815b08fa1cd43998f971f221fbc32585d31ed6207c0c882a3175e086c5ab822f046e1554a93447dade223ac87d447980aa5bc47ba8f83009a11cc08e8f531ab6356407b80a30b6e15ac7c794832a5e229445386d50dae2474495845103c2) (q (ReplayFast.packedGroup 6 0xc341fb41a3896a012439c81a322220a2c04441a38a320124a28811980524a2c64888a511322474b1d95b681131cf485c40498112012407b873d0e5e0d92044c08900920c3408c804903031cbc78a411982323be404480490052064c77682a10132225c8ce91e10ca20492044c0891e0504660448f030c120122057c4a505921152025d55f10f501260258025015e01240448f15222a037c26788cb0b861fec20d91550aaa5dd489d83c9219a453415281950b3a2e342b385ed0fad012e05780891e26444c8af84cf0e6e012a057c0890e1a02bc7899113099e1fec08c913921960f248f096c7229502be36985190e1a012404481811a42349478188711dda038c05784c1099a1944788804d27ea19dc3b18929125a0b2444c8991110a235c38982f308ca0aac190874504ba479429d8f17197e1ab2057c289015d0606369870d0052023406f81a303020f2416a95790ff619144738421218a4304bc681950b3a013444b80992a860a7c23f83dc85ab42e47088e0d10e1060626984c9099e0f7488282172171012604481810092068e178811908361d140d1911704ae0bcc709802100660b5208cc02101ee028c88988cb0231106e20d873722bd106e01291150347232c01080f701460462024c18101be12d4044802901ee0f24024804b004a45348668e5d1cb244540ca96a1054a55e446585c30d9e225c44e879b22aa15542bd993f24225dd489d91a9238e16742a587d72146171c38e88411749012e1e480df22be452c889851f09f2232c2e1854322a615543d04049811212d40c083c90092452c88990cb0d9e20b489c40498da6022401480f70092431485c84212d2655e42e186cf085a0bcc3cd857b03462562024c6d30a320b3cb5082a511ce19fc44f88970c8a012c024804d11ca26448ce9579097e438417e87a52a36383420d8930884342e446590c68793037c01480ad2d464d0c28f83c90842431c89a863b22a5108606f96a32686147c1e48021015a00a42108e552226432c89c85c30ad247844528899012a21b46418598884302b401486d3084201b421682cf054a19fca3e804d212510b6860907108ea24ca210c0210c6213ec01481a516de1fa49658de5217255e432286f5130a228446b865505e50f2631884fb005243348af9155222a5a841529579113e52fc322861721461e9c37e4181896a0f240c08289805203dc0518f1305123bb478986d3014603dc01482890c6213ec07187452dd2150c28d8d271e2e3c3c783825708ea0bcc49988c91dbd0f2625a80af03023c4c7768d211a4a21c2057cf0d015e022478197911e210606789814f804a3c52057c3c9032a1d1401480af1e26009479693d30c3a25340c091991e02529c2078ee6815f3c4c38686930792053c3a280890da63c0c78b80af046211d478343c99e1e053e07180892dd213e478140898112053c0088f130e7a053e044814f1dd9081668584b70841053e044814f005203dc05182050dd65a84152889f112e0a2430b88e5132219ec3a798fb0d0108463be806c840b02247898089029e120410882051df1084674b83a301ee08acb5e8f0d1dbe33fcade4205859e1dfc06ec73b1e2d02260a780290112037c10282110e7e134c1e482cf085a394472a91610efe43cc0198285099609e42719139238201b406e442d8cfe010c8d043c98422134c39f820501be11cc0108de52196433c369825705e600cc142827909c647048388933218e18b4b74918f00ea58ca108c205090205d41ee83c92196084420fc9072d6d0f2624081750792079cc65913887bb45648648e4b1c8e21c21e4c64b11cd08460f390c0840b12040ba80f706c90376bd391e0811309f400880a30e7a02243a180ad256d022600883c90e7a395401080f72296065406e808901464564cab8cfd227103760088205090215e43a2916101ba021c40f8dab17fa0844105874319d232f4b89885719d50f260518cca829f12040ba814f219a12040ba83c780220e9639e915e841312dc2df414f890205d4104814f1e290dee0c98bd2829f12040ba802901ee037c8a684fb0c6202b489d804d06f6457cb5082a5112e226c0a7919d123e0b24b5b915b0e7e134c9a196a3231e4554a4190a316de0694037829d0fb626b21bdc48102ea0bc41b2c0a300f508262408175032a521425a95bd113a471c1b28f1509fa037cb74873b22aa458c2ce861d04110d96a608559090205d48af85290c96458c39f915a86b3066462642e78572080a136c343007e320cc09981b055e19a4338865d06b21b6c3ba940f2a610886293805b2d1656448c4996f0b0a56a2107d4730cde010430482b30f7a05de01e88df00ae115a09ed0c7025e41c208ec6eb1b56629c8a740258dca0154acb851f2f220094136811d1bca349c7269615054a4d7208ec05509f2083c1f486e50d0e251c3168021027a009413697910b3259041b284b509821554110817705ce4cd44b68897023a44da173cedf1df212a443a96068443565c01280552f2209b437284f9041e1a1c01083e906ca12842cc84c1128e18b477690c125d2047444b420f80420154012826d0a3e565c372820f1c8a379469396150a2e0a945b2420f827a0154012826d31a65e4428f8221054a0b9ccb7837b078e0e942a493a30eb2083c16483c9004647540ce43c99e1e3b7c254947c874b) (ReplayFast.packedGroup 6 0xa407880f3827a4312078c08900da0054024806300521d0c0ce80d3118a426c84285ff2141034e8a98011221d02260448897233a005405580490e7a1cbc39c8125016702cc85c90c518f64322059d41d229a445460a915a811301b400a80ab2b7a56dc092910c802b02ac02484fb0c62034c078813302ca00540e38211114a226404480f32141022605580b3024a18c40598e7309f6555c2aa85a9009203c4069813302ca00540e38211114a247444c80291a0e06940c9962331ce0a8404441a5a1b6507c87340b389f618c45b795570f2e069402480f101a604cc0b28015038e0844452889901ee02cc889857d2c465de40e8c3af21e502ce07881330156034c0b2915f002a075c0d284fb0c622dbcc2b8049038e0844453892b01660744145851b22724b6cb6f915885173954137859882cb18c428f80550e5e39544b790a0802b04cc07880d30c6213ec0558049008a059400a90a101e6225c8ce91bd035b1cf483840f39b8e370c03698e7053e03ccadb907d210a06ec40b88c681e7588c0929084802b18c427d80f730ae2dbc0d2955730064eac3cb94710fb600540798db10afa125c0d68e450cb2454a0d6c7db17a6064c96a90f31bee19620b2d0a322be455473981a530064eac87a94711b620dea099c0f10c6213ec055804901ee00940998b6f2aae1fa43cb8165035a227c44b8617233a068c10881c727560054079857d092e191437d828b0da63972145c4fb275603cc3188b6f30061f6cc2b859884234d2cbbe851922a9068e15281a3094106b699a83c1034737943be416589f618c40998b6f034a009407880ab0092018c07b80e30e8a1d0c9a1843d24c25d0c28681c72bee4d2c0c988a501ae226423292e901920a7c73283628267009407880d300920114014806d0556024c33f889720e2249c00880e30e864214c9c909f25b6424a078c0d309f602ac0248045005203dcb7480e301e241c44a190a1004a19fc85140f18a3a18c42d192e5004213ec5b781a52aae5764c7a895501e21e5c2b49281002a00641b684b1092d034e01481870126061c02488c502ca13ec0558045112e226c8ce9199124e247c26d81c70266034c0d181ad004a473c72e82ab1cb2445428e96e90b465becacd80e30fba4334bc7858d227506b602480ab118a225c8ce89271136247c0c380452332136c0e38133034605940d691530e5e0aaa0d6c4fb0a3a168c4a1830122bd068e06984fb008a4b6c8de81a3035a5ba40718943219506b6863873d22a5068e38691cf0346431c88784f72269068e010863109f65ba4c3980e32182251485c4133830e01240229199233a136c0e388c502ca18c427d806301ee1d0c09991bd218e250c28e85a32df6432c39f86d3219e0d4c1ab836b06b610dc35782f2826718c427d87330092018c07b82ab0a3a168cb7d873f0e72094c8b1835322be1b441b5835b06ae058c23890f481a713ec8a896e901c64324a0e915b0e5e00948ac40ab809200a425a81a301a602ac26084cd226e45647258e47004a456c3698133229206b4036909f0126231444b93e322a106b606980ab099a12d40d19159004a456c7258e47098244dc3698133229201241ee80e30a26393403180f7034a10f446481c701ae064cafb40ab81a602ac0d180552226444488a874305a904ce23a8049005256f43218897113646745c188930599034e05581a3096a012429d80d312da0a2c0998055225904ce024853b01a612d401482652c16224444c95bd111e0a2c4b681a309823954728914b2272457c9f185010802454a069c0ab0346012406981ad2196009401490c5219a065409941ad834612d40248029035a1cdc10882a90982035c16c830d17de44ca186d69317de44e216cd14d22be44ec3fa95bd054e1a62154c0ab034600a488a9113221a5a4c06b421181c61cdc0d680ab096a012410882a90a324434ade94e5112e09748ce98d4855302ac88a421181c61cdc0d681a3096a13043a282110d260aa48b142118d2601245f79139226644f43698339053e0842155c2ab22a906b607181a3096a01240c2819500da064c06b8465035a0d1428c851722d200948b340d38d26068c02480d3030a01b40c982d901c61cdc06b84b508ca06b4315904485b313ec5b790cb216a009467740d38346034c16c90cb004a433216cc0ab0e6e445439b80e3096a012401484c12276144c049889711324f8cbcf9155034a0aae46290a281a702ac02480290266038c25a80490052034a154c2a904231b042f940d38a325394049825d112e22648ce979f251606ec0d282c901a504ce0498897124e4b6c85c811989824302055c1a3096a012404680a3090205d411482ab09f618c405581330422146408c82c905b2534c86542d9830a01b40c98423300e43ca108d0d71bda2674a698211094104ce16c8048815712d40518229090205d4055830d098e43348af813322750c36240817522b502ae15584b5014608a428c8119059e0f7427d84b5014608a404684c7219643046ef8de30156090c2cd9702855712d40518229290a12040ba914d0a32046416790c483471bac25a804901ee068c1558055222a23b439e90cd045643d40c9962329ca5ef4a68889704ca097c2ae892722b6523426385e522750aae266830d0092018c051872f07ed068e024806301461c340d184cd0513))) (q (ReplayFast.packedGroup 6 0x8ac81e406180de02cca0e88a5113256dc0c28519059e1d9c150829f114e224c48e8023008a19fc178870d014604bc07e94e919420744b5e8060825f507445288992b6e061428c82cf0ece0a8414f8023008a19fc17884730e1a028ca9786d1025e43ccb1994cb303504be38680a30c62095207ec0a31b8641f46e390a1007a03bc6c487e0816703f40e381cd025e4bd48388011016504be00a812f206503f600a80fd2066053e00a812f8e7a59da07ec06f0e1a08444538893114a247428c95f70eda04bc07e82f2828b1ce4b9440fd923a0a7c28c863101fa053c6f28144829f004407185230e8604f20a2c02108e6011486586d3239e068ca978493213d03f631880210e7a616c6f285550892191407e412f830a0a7c1dd82a7031a008402280a300c202ce0d690a080c300f431884fb01da4bd4aab933903b6075c2aa84b501fa19142268241047a5d8419f8329230a018428d879080df00540a7804500de02cc82f9155222a145c097814521ea06043b68c3b054e0e948664181838e073497a90a2828b053c03780b3222a04bc8aa801520be028c0e08145214607343b68631078e4334152825522bd05160a7806f0166445409780152f5e417a097d15500464534caf90a3025e43d400a832520bd04be72d8e57033256dcc87889d097a471c8ad83df032502ce0a7806f002a417c8aa8517016613b409790a3028a4534a0c81c72bee0664ad990f4828b4ad42978728825f02cc8aa801520be008ccaf914d0a624ad2059ce591cba455400a905f004604bc8af80b321460d9ccaf90f5088e4532059c01520be02cca03914c816702cc00a905f033e16dc097915f09f23974349868b22765e3c86680e3035243d43c087f527e104be8aa84f91cb2397400a905f0cd624f48ad868b227612ec09790a3077e4534a398d9d0ada43d4a54819904a651241d59490825f005482f802332be535c8a6406f8e5e1ccc012802322a6011400a905d0302452c09790a100aa45640a2847904ca01ba0a2d159007e394472a851f09f212d425d939b092e44e42b685750dc64d240a28c1680df008c022812f2142145cb1e94e50c7a071c0cc82c900de43ca0c0c0251ca2395402a86311bb1053e0a781811e2506962818054833b1cf477641938e7e458a0b2c029032a5202088c29f050a16ec8d0410389f6176a078c6d3054e46e2059d79122b502ae89d8e291c4a218c89c40898cee12eca2440498eb20eda00ac049008a00a400a80f1004a040c044914d0cfe4312044c0f1011201240228029032a56f444b919d0156146433f95f72516071c164806f2d260bca037c3af310a01ba055c0492b7a225c8ce889f0c2e040c0788025002a02ac866816522c6044439f80b2822303c401280ab02060124ade889f0c2e43340b291630c6a22748e38897233a0654044801501ee064c088818380824e6a088c0251cb239742aa993f24221e6c088857b2922152caed802522aa0844bc181c70fea060c1d790f4832702ac15e4165854a1bac29494310aaa156432284990325040e07880250112005405580e30e8a004408181952b7a22748e3816522c644549e984f92dd245520b2c015011203c40558745020656f444b801101c61bac3698165222e13e420796e9103e04748ab89f51705059617886eb04ae103c1794103804a1bac8a6914f04ae103c87640f1802a03c48a5873d002a03c486280f1002a02248a5872f229a0b3c39d914f105e5af487640f1802a01240ca95bd112e467407884fd09f2040c889874302c903c607880890b5e077428e862d0c2a0124ade8897233a005405596e901c6099c0ce967f219506762d7851d0c2a099c47f873b0e721bfca8680b32ed6125a078c0492b7a225c8ce804501e2454c3979155237a04fe39e90c6820713f427c90cb00aa59fa078c0492b7a225c8ce889d238e0654044801501e2526c1648103219650748af87350dca458403783df21e5040e397873b0206458c1ef96bd21e9040e02291bd219e0f7c48a40f18e8a1cf48b093250fd222a46d54089802a02ac024808901e213e408180e32dd2067409f88c32141067684d88c5228d04fe05580f109f2040c07196e9027e16742cf909c827f012407884f90156040c07187372dd20aac014806d0126225c44e91c711421d1400a80f7012202343969851139a071423289dd0e8604fc11889f1226a0ea4429913c820703c4044801501ee023408190cb20e24314012859f2b7a433444b985105de4302081c0f109f2022400a80ab0092040c8508e551ca2452c46295bd22a6225c8ce941d22be1b941f486870b31040e0788089004a040c421814daf221d1a081c025002a00a402480450cfe1f44078889b112603dc8b1873f22b64c24177913a81e30224036801500920114014808d00aa03c4178819308e656dc19a889f112e226c44e88e5233a466445891c7283a457c1558e5b229a428c15285e70ab2039c26d98790a52040c43e81cb0392188c0a6824b273d064e02a911305aa4452078c055011201b400a80ab0092011401480f10c5a147409980e30e8a1d0c6ed8093113e225c4508617132246748cc81652226445488b9111210a44349df85190da6136c2cf81c70c2a209439687130d2e27820b2c01107965ef409ec4bd22b104ce02a90cb20e242e486286a3219903c600a8049008a) (q (ReplayFast.packedGroup 6 0x9439791528153015488a40898ef6195a037c005002a108406f806f01522f44473825d0c8a55e4823967502b6022404340a9a226232c8a94089899e134c8899105042e4442037c0df002a13f4a21910f208e5ba4b3a8739096a44148df9110800b00542f38005217240cc26795790b864c7432290c50b3a25d406f931f21825dd42f7805300de510c865406f81be01bc8668015206637945b1808d30a225ec9df80f1219e0bcc31a92c30f7501be0128886800b179c00a8005099e55e42e180350f3601bc4ba80df2eea510c05493332f221f1c3d880890167417c012905c8113056c0438233045e2d145a48b5316262d345aa812d0d361d22037c0050e1a55e432288e70b861e6c26780150146037ca21905d1ca239542b6815b26a2021c11794cc800b01bc2db8015208e59d488280050ff101be00a80b300aa411c8869115036a18c40ad80df059e087c11381c7088a01bc04482a52bc901be0598055222a443406f8015208e06d4318815b044e111410f81c7059e145c037953681670054abc86450166239ca218088816702cc98e914d004a1cbc04440b3a0be0e1c82b40a9854a21b482e8e5512ae457a044d05d22264c748a5406f8e1a005415080a32886051482340618046011400a8891114a644202ec59d11010126037870d002a028c0248f0f1da20174786859d00c23c0c0448eed01521a24789893d07ed02a6024806f01123bb40308f0309f20054768803f0e1a3c1c328868b092e605432288e71e25022602480611e0601bc386808901523c1a044c04900c23c0c0378f0f0112127402e8f0d0b3a349c69180151da2028c128874505c502a63a1823080c301240378f0f00ba3c340308f13034e02a477696bd1df20a84ae080dc81530124037806101131cf4789406180563494690808880bb3494690805d1e0600ac0308f130113218c2ab406180ba3c0c03088a5113258ac05486450cc60222054c29f1a4e348c00a8ed108923be4150819c80c30054768851900c20134783851b077e3b7c0e6951b033902260158899123a024c30f848d20d2155428d83bf11d23be4318985a80c302a4a4181c725ea3b7a02ec0151da24f9495a992f0c8a12d43288f1100ba535c789405dadc224a494c804d002a3b4404687632a8653ec16485a1053e0a9c76f8cc71df10126037870d00c202cc07e805d009202249f28645025e0b048a9412fa56a12d42b8803f0a32008c022801525d2300444b889b02924674449927f2906582c6e28dc129f10226022910f25d2225c8ce82112906071c97a90848093017407e806f00c202cc01180450a320124889910f221a19fc974859d32be1d9c85c88a10e5a42141648e7f01c6067c86d81991399012602e80fd00de018405985190e1a02248a98e511caa04fc0cf80ed25d21d9c44b82c9124e52744a5804922b24b6c89c408980460114386808d0cfe4ba444f88970c2e467410881c70112520c0978147213644cccbb9418828f1b4c0468ed92f1a44f486090930c6a11b40cf98f8825f4ba444b919d0a321d9c16480450e1a008c33f8021025e0126345851b098235cc024412f8e1a07b43a1868a81131c349748897113e185c28c8767059200848a38ed922ae022489a873f0d1502267228927011a614496d859f22a24274024c0491295017607e806f00c202cc01180a300ba391471f8e431c82443c8a98863054e431c877823504a10176037806101fa02cc01180450a320054044805d325e4ad4c9984b5028e393c729915922724b6c09791b6828f008c022867f00420a9c179981b1bd2097472691b71c5501760598023008a028c8898e131c1e19fc15390b905e60d0cc0d81c12f5e124c01e87a904ba09c413d91112f7246dc1ba8711220a03ac02e8146811303f403780610166008c02280892226443433f82a732be42e41798be921090226037806101fa02cc0a7870d2f2208c4192886d05e60a9c8a5915922720664044414f80de018407e84f9053e02cc0118045027e19fc15382f303660d0c64182d304da50bcbf440fd8e7201bc03080b30e1a028c07e91110e7a42e463a82a1028b1dec86d412f925e2254456995c81fb01bc38680a3051102ce00a80b3208d03ce00a80f32f22416a079c0150e1a0234a2a82ef209d02ce00a90590e1a0234059905d0da65e44118905b209e12eca2a86770ed617d420640b3802a02cc39e90328167005401180450cfe417416785190ece0a84304903c80c3008c022806f0a32005403080b320b2415ccaf902d029e40cc33f82cf20ba1d9cb5e886081670184011804500de04bc0a280f301fa008c02285190e1a028c33f82cf027e1d9c15086df030202cc87641818046028ccaf877b20f90516097806f0a321c340a2941d059e229445387671132247444995b7030a0a8414f80ed008a028cbe181810dbe5af46fb84fd007a1f84336865b0cc64ce43a5906883030c94436414580de04bc07e806108e643142ce814521961cb44508325078105166ef8de32d7a0bcc0cc8145321d03f607e90c6825f1cf4097413f8046452ccaf90a0825f028c11484bd2a010186240806f00c203f486380d300c201bc09f80fd802a416401180450a321c3405182f10cfe0b3c8a987670dbe0a8487780b3ac661de4c0d40618902008c022806f0a320054059867f059e1d9c150806120ba) (ReplayFast.packedGroup 6 0x11627c8005009a3e4c0448f951ab60114b7480e31ec20104bc882bd092a3e4432e82171f06124400e40458c5a14740228005009a02247ca8f93011a12d426684c11f223e0c3b19543059e167c7b08f530e8a07da044c005004a3e4a026c04d0b6e0692026c005071200140748f8f0a3a357c39e8f611ab6038427e85b70dbe09ac343804d1d56507424d8c75114e3dd414f892b06e24b6c3858f8301565a34b54404d8dbe00140748f8f1abe356c0268f7506e255e2026c00501d23e3c28e873d01c213f405180f31f06013410280891e8503ce00280e91f1e147439e80a30992114a074c0050712001439e80e901c203c43048f7481e31a4c0028f610b6e120424d8eab01be079c22d8f830fb23d0a074c00506a216740708005104e18740748f6b0fe6216c4e289c3129e467449b941d0bfa3aac7a9860d0b8a0f947a140e98e7a00147b040e1800a3e5206ec4750a320234a8e8bf481af1b4c9e240b38ebe1292054c64b305502769a8829680e712e42454061858e0b148fd94c500721b7c9938e97122e0fcc18592fc80ab16e44944049808a0b3c38b40158342577c1e9400580e61cf403984fd000a012428e80550e1a005405186df11fe0184044902c80c301cc27e800500920fa40598023008a015428c80150c5a02740c798b129b2225c44c81c7233a4664c39941d28ba37848198de300c212d439c80a9219212f485c409d813a01cc27e80050092147402a870d002a028c0449056816701cc27e80050092147402a870d002a028c76880890e7a01ca04ec073000a250c024407380e602cc0028049004215aa049c0111e0501ce0398005009202cc2d180550e1a005428e862725ca368c768903300460274823801b0d5206148278093112e249c96d80fc813b01cc00a9033000a3b440518b5f01f901ce02a8519000a00541678073054a1d9c768807300aa239c32280b327ca015428c82cf054a1d9c17880051e0602746e74073800a3c4c06b80dd00aa5074452889901660014024992f1ca2444c03995b681bb005482e40d7802a41740598055000a012406b80dd10da31d48ac40dd864615c488940d780aa5074452891d113202cc00280490b4613ec313813d2f7d02ce02a870d000a012400a80a30166035c82b914b0022045c88640d78166038c002804900aa146400a80a301ba008c06b8e4f20ba394c90590a13162226403084b50e865ba48ac84f916be444a06bc02301c60014024862d0a3a015438680150022035c82384f901e65ba42cf84c10e8a07dc81640d780aa00440718005009218b438680a32416035c08b908481af004402a86d30a32001402485e7002a02340c7859f3162227c44b889d0c2e23e48e3847713d227340d980d70fea5e2407885cb0c461e1c4af890d0ac903760718055000a012400a808d1da23c4c90580111dbe3c0c2cf84f92dd212d4266865111163c42059c0050092005405980dd1da23c4c776809d24160a949f0809681bb02cc00280550092005401180dd20ba432c905941d31e2428206ec023008a02cc002804900aa146400a808d0da619fc6f08de52066482c838813331621c3c2cf803f112e0e8cc28919d02324304945939b116a0b242ba936c816701540028f0d22960b44862409d80aa00146908d2504923bb202ac09d0e6e001404e8055004a012400a80b31e263b44af985028167037404e872f013a01540128005009200548a595f30165037604e8005009201544a3873309f2009400a80dd214202cc72a8e51219645640c7826529ca12ec37283e922721a1c3c940dd8e5e0272055c4c1015300fc1c18dea813b001478a8e57000a012428e8015004602ac82f8e5b0152482c31684f92be6428c8a6818f3162226c44c88932f22456c04e90cd01c6150c25a84c100c2144c89d409d89f2005482f803f1cb6397472c8023008a395c00280490a3a099498494e500ce44ec25a88b5092e1914408915f054a54f410d8c4909b20b2c04e95f68157001402480151cb2417c1e380ab0ad64532055c0050092005482f920b2146063c86680ab22be1ce41c2915a815743340028049002a417c90590a3004662c444e91c7113e185c2cf818f054a31ac8ad80ab0ab6064a055c2a5000a012400a905f2416428c01198b11136224c44b9199113e185c44c859f031e396c0228e570bce0184a7294d100d2136412e82630c8a03a40a894252d5e22f487a89650c460d62002c00505e22d8c00a80ab0e6e038482f8e5d02dd02ae06e80050d1e02aa096d51500b902ae06e800501c202ac1788b631c2605ba06ec0150156411c01a800501c21c34abc8d69099e170c13e9791010e416cb8c8718815703740558481078a0012055c0050156005405180dd32ae03f63a1905a81bb1cf400240ab8156001471582f116c6005482780e102dd02ae67e800480df1474044400580de0014055848102ea028c06f83da815701bc002848102ea0d92037c0dd000a12040ba806f219a457c01596a11136247c24081752cea44ecb5b88eb22b501be06e800500de432cb3a80052182107c47590c880df00ac240817500de59d4055804d02ce478443688a71256606c685828522b101be1678519005612040ba82a500de059c33a96d301550376002802b002a02cc82e8da51b42218c819406f9b9e577442c4005800a01bc05488cb22aa))))) (q (q (q (ReplayFast.packedGroup 6 0xaae0028ffe855300147fa428b800a3f72144c0051fad09fe0028ebc84f700146bc4271800a3ef2135c0051f59099e0028fae84c700147d84255800a3faa128c0051f89092e0028fc6849300147e84245800a3f0a120c0051d7508d60028fcc843700147da4217800a35fa108c0051d8108160028ffa83db00146c041e7800a3afa0edc0051a09075e0028f3483a300147e741cd800a3eca0e5c0051f7507260028fbe838700147db41bf800a3f7a0d6c005204506a6002900a834f001480a41a5800a3f920d1c0051fc506860028fe8833b00147f04193800a3fba0c3c0051ff106060028ff682eb00147ec4171800a40620b7c0051d89059e002901a82a300147f6414f800a40020a5c0052041051e0028eb8828b0014803413f800a3b1a09ec005203d04ee0028ec282670014681412f800a361208bc0051b2104560028d8281eb1d74212834901e9044659f82f916a90426331817682030064009811a81fb001480240f3800a4022074c0052019032e0028fd4810b02148628005080d02a6664885519e9021678680e9015265047c6808501fa00cc9f4834f26220b8402780cb0a42630418c80f32efe65aca3490271bf103f6b7f931127d2032c18c82af12221ebc71690971ce103ce019804f003e4c4416480cb012e5b2444f825d0c2e01fca7d8645259e570c0844085800a00cc36999411e6e021414297911fe200acb1592c9113e185ca7d8645259e1cfc432408581be0014808870d010a0b240798ffd2c3619dc7f8814b0b86133cabc96cf075a2d4a079c0052022650479b80330e1a5b4cb728d69201e25744dd917b027655e48f3854f273a65ec7f883b51fce11eca094085800a00cc369870d010a3ff46b4900f2af209747f8930505f50216002961b010a1914abc8ff081d33c34054914b01e21c3436f80f32fa20adc1268d3b0a42032c9f4931109fa1cec12982451d2e03a448883ef0f561b3473d40f38dbe03c40798e9681e3001480140e585065b7206ac0cf02f902a60548f0d05f2039406a829f05f203943868d3b0dbe3a5c07880f38a424fa427e943d04a503c622280e9978e320cb5e8033009e007c9f38e970dbe0c6429080cb27d213f439d8253069a543473d85510b6a18043d580c881cb001414f82f10e1a511479b82a1054a3f9c80996bd127e0df468993e70ef600cc3bc8fcb1ffa40447dc8917030e19dc5ed40a9800a0a7c178870d1e1a02a4a228f3705420a947f390132d7a24fc3048d130ef610a47e58ffd1fe240447dc8645030e5ec2054c0a901ab4fa4988831901aa21b41528e751221035614f944506324c449f48f9b1ac60a8c4888f6c8153013c14f852101964fa427e80a9006601fc09b86df1d2e0454129801f02f213c2054d31105920a7c12e82ff2f96238c460852109fa1b7c129859b2622093c9f481c700660a0474b8c7f069a0e8c0bc80e502e23722051c0a904a5001600280d9262a0012012d84923f2122200ec6d301d1001606a8025003a001405180bf1f2903a633b875f0e250386485821e81ab0384074872f003a03c48a6801d23f6035478680db218a1ce48a4849b10024432078c2c50072036c05181c3037e1cbc3dc40e9803a452c99e80e1800a3e4c00e8005014602fc3978f9481bb1dbc3ad865b1b9502ae369876a81531ae4307808d8b5a1f741294055896e0154685401da6820072044c6770b3a1b4c3fa98510486253449489890b9249ec25340758c3a0e02026c61d0bf5012605491f9239d01164a6897b277e329469e401d800a01340448f950a323e4c369808d003a3dd423980450c5a01247c8864b00ea038c05588f90b3e130c7a98559280635043cc8f6a815701d40718005009a3e4c00e8f7500923e4432580891f2a0114369897b12364efc37a9403239e3e5c3fa8f431d5620247b54075800a01247c88045003a3dd402680891f2a3e4c3698f6118d63aac03a8f43098659d42cf80dd1f0501d6002804d1f2600747ba80491f22192c0448f950ab2500c6a080f11ed50126022862d0a3a001400e8f75009a02247ca8f930da601d475587431ec21e2c024859b0b3e20943c28f5280eb001402680891f2a011431684d30e863d841678f930e7e3e5c3f7851d01be150c03a801d1eea1b4c2db8033050a132c47581f71e8615e44778bbd10522f9432293c303890116002801d1eea11cc02680891f2a3e4c3698f8f170625ec0228f9101563aac06f84d30e7e3e5c9df81111db102ae00280ab1f063e3c0228f91009a02247ca8f930da600747ba84731706246c2ce802709721e2c03994791ec2191413f8f42815700147c780451f2201340448f951f2600747ba859d01563aac3c587431ec102ae00280451f22037c2654045800a01340448f951f261b4c28c808d003a3dd4239859d11fa24a45c1891b239e192c5fa8eab28063e0cb3a8f42803b001402680891f2a14647c986d3011a007475588cb020255e47c78f830c8a1674121978d131225ec9df8f970e8a1cfc7b08f91059e19dc42c401d89f200140268f9301123e5404680451f1e1674055801d01c213342608f9128aa3e0a00ec0051f1e3e5428c86d30c3618d47cb882700923d843a18f911b523e0c00e83b10b0619d42fc40e1800a02342a1851b1f0651541218f91114a1d0ca0e8f60815700147ca80e31ec21a247c197910461) (q (ReplayFast.packedGroup 6 0x4ec058809703265bc40eb9675040a6144b5b81a9020b1ccc0a240e7816203cc00d859f012e02c42f38105022e039c9a081d7266a0a94b0b89a51136109c45881930ab266040b285290252233c31141178162070a082c0b10386041400d80970162064c09d81450ab21cfc26980e90bae14a40eb41058036025c058811703261564016864b091a246c49091991166471c08241178316167c3fa880d0325025e058819d119602c404b8371022e05440d681b9045a521c150860904a906e604b80b10e7205120d6c0b1040a31dc04b41178e5e025e0e481171196002400d80b1128e025c0c793e1048a06b499a4097801202c406581c9054a025c0d6c89d238e045c4a381c909f2232c2408009003602c439a80e9059a0bdcbf64117839202c40d48117003602c436981ad258a62f40d2417fa1ee54340bf41ad801202c406581ad09820a9499a889f0c2e53ec32282bc835b02c40a8820500361b4c01182a525921fbc99a8897011602c4c5098510b3e08d40c0c73f0595054600480b10195045e4658326801318b428e801b01621cf407181170e8606e43a287370a8612d40a888cb098204fc16382c5268208440fb81d70a2200241204151822e1cf40588151035a06720a8c0b102a2036c0eb415183721cdc3a2851d0c5a038c1bd81f70a8612d43a1873d05e2006c058822905a603cc0c081510496144400441b981621cf427c84ff03ae03cc0088192835b024c16341178e8602c408b819da682075a08bc1ad01c61cf4316851d003602c4011811709f21d1439b8543098207dc0ce81a90b3e03cc01183632d2606820cec1d104925a4c128411781621cf408b8023003606b40ce82a92d26565c0c041ad81621cf4079851d0c5a038c3a1873701620afc0eb801b08ca201416681a906b2167c04594550289045e0088b5f22b1006e00d862f053602c40d681d70a12168c0dc85e10a3a094c010885f0dce045c30741ad835a006c0588745019506b600d80b1035a03cc0e683578e7e05120e6c6930536006c27d862905e202c40e680df015a1cd4c7185770ffe08140c982e329b507360e68327816204ea0e6c1ad016203cc14d801b0162073439f8145022a5e3c10287350d5107360e681d58162064a0e6d3351136247c44f8617053602c40e6855529ce1fa4afa81a90e6a006a0e6c01b01625aac39f8060835b1cec00d4129825207520c3c02b00463c0a08bc5a30a3a4b942f18547064d02fe15293632591006e14d8117017e00840e681170c5a13ec28e85a30602028c058856b003625540dd8357035a061a1abc1bb030a02c401580110942026444f861701d24b340d241cd9286072605880f2835b073412b819c817f02c405f41178a3a13ec2d182530da218b418080a3128602c40d6814b022e15ac00d81c903ae06e44aa401b8c5a13ec28e85a30602028c1f492e51286006c0dd86a903ca16544a8836b1075072605881c906ae09540dd8954853702c407841e59852219a058c0b10e41044e01384b928ad030625a8f150ca2235476f40b183ca18bcc39852b016263b4067965503de648cb4e92c304461e0cb2c80cf2a92004c00c972d03de0794b2a8619068e4abc0389315072208e414782af24fa0712058c1e50c5e61cca5a852b0c22139c2d685ab01620084b2080c100b610ccb7c40b1816203060679548816318bc0f2852b0c22139c3098835018216ac2d692ad2a825764c3980b108be0a72058c05700b2004c05881130536513c197880b28d21314b6096fd2d765014c8b4113855e0084434969d0446044c0e240c180260304b2b406980464ba444f889b11ca224c17e935b00d10e0632296a886fb1484074437b8a3657321b8c13b1a4e348c107436d8e722e9a1b3c461019e06cc957833d0c6a089a19ec461019e14840d992af067a089c08f810123d202ecb24986486931484b84430b819e1cfc02541f1907607c418540458b3a614402242f781d2032c0c9813b0c3a1fbc1528023266a03f4964889f113a137c3698617238e06a417b8733059a05140c7978f069213041024365af1e08121acc73d01c608140798011032613e42608542866b0cd41ac85210e7603a21acc521066a03a439f850d0a42147c28d83590b3a4d040eb80f30352022c102985112f611d427783650cee23ec16487012c6606921b2c52102890d8e045802328aa5a4c0d143598a42147407e43518b3a61421a4c5cb194a1bf21a2c4b929090cd628e861d0a4203f2025c1bb09f618c43a38cef0c6654d423385a71bb60cd40258222866b06ec3e4822723be5c649d9432b9aea359c6ab8d6b1b523402194cf6f1d4e43cc7b88f6927ae3d9a192c44101410c8e29583cc8633557c420830b888202f215cc0851e3d00e601c872f035100e606d803880c312f40a2403985721c34285806119464cb401c8916840712e41854061857247fc101870d00c1080e15c82030a660caa18acb5b05e50c3604880be8617011c268405f86fa0acc02f84ae85ff199cca8400f85461fc422583e725990036007800d30a90bbe325885d239d03be07881d7032653040e140dd81ba1124077866d062905ae00784dd02d50016002858a85c700142bf42d9800a107216ac00511e90b4e0028be085a30014c8f42cf800a363a166c0051f910b2e0028fd2858f001476442c5800a3b2a0eac00503a9) (ReplayFast.packedGroup 6 0x1e02a8f15002a3c4c09d813d037a0a940b780290ad215bc2b884fb026611d42908d231a4e3b44205800682df00a42b4856f0ae213ec09981bd011604f402a8009002a05bc7918d331a6e3c9476a8521054a4d444b0959b0136166c73e413382663c1a0a3cf0105b63bf2099c147096a06f42aa84c11e065aac49288a1098e00a409e8055016e00540998dcf10da0b1c1858746828f00a431884fb037a04f402a8009002a0d24163816f058a1b4c15281471e06061c2398dcf2592225c3f4988f16de09020a3c1bd027a00540148349058e0a9402a82c50da615c40a387d1113e185c46686f6826706f42aa84b509825862003c8ab1dbd000e001800730a900a604b8eab00aa0ae401493e1033204fc09d80ed819e157c0be83af1a2d00a600a8f13027a0a9409986d300aa0ae404580ed1e0613e42aa80290132225c44e91c702fe1674bc685c70ca2642409d417f854a026444f89910da64af43f788972d26022c004816f21de3c9c067873f174e3c8478584a530a20b24c038ee2805304f4152813300aa0ae40458009000e00a4787813d0aaa167428a88b92a423be4c558ed08267015478a40ed80aa3c5400a8f13090215e40de80ed027a155402a82b9001200ac152812b2d26316cc5590ee81db015415c8009012e04cc0768eaf02de34dc06a93e08267015415c8097026604fc750818b032e10aa09fc2b902664f84c4b82ba8267025c0eb8195028d03b628a80550572167409e8473012e05fc0ed813303ae022c01582a52d264f84a9081e701da191432585972382264c09f417f819e06f4290818500aa0ae424093e10abe180c0ec988b00b2015c05e84150872509c1ba412b8b3a1454369808b08e600ac0e798551c02228448d80990de6123202ac13b027a033c39a873302760bb4175852d037a01542aa8009002a04ac781817f284e633c2bc877706ce0d7c0d694652cda41a434a81850952076420a41ad9e0612d4bfa86950c0612a20bfc52d06925fd426a919101721c8c0ef9466825704ec29681bd0aaa002400a84f91e263c5c0bf8f0d003614a4768856d02560c020bfcd231a4e1ddc1af81bd00123c3c2968055104618c42b88c571dbe3b44933992680ab005414f805525f60b1a02ac29f016e0a9497d827e8003144443b8001000601520b2c05904ea0b8412d4151854a04f677680b7802a02dc789412981a2148416b80bd012626ccc0540b7827603444c680b71e2a04ec06881291e0613e40e940b780123c3c04b8eab1e0e1d0c788808b016e02142ce82431312145436986770e26209c3a28f168253025c0088eaa816f04ec16b87450276002404b80cd016e56443a1992b0692010c25a81290da604f47578eb71d623aa428a88270cee3bfc9fa413d8e6e002409d83490e8600447818f0f01833c4446c80c082531cdc16c41178586037411540e7afea46ba02ec51500b902c6c808f0f0a2a3c52049c52104a5022640b85210e7613f400486310376197c39c985b2f261a4200dcf0d1e26006c77c405f802a3c4a00dc13b00363bb406880971d56066404583bb0a4246bc4c682d700863c1c05e81c700be1d0c27c82d5326e3c5436987010a2225ec9fd80891dbe07ac787405f80363bb404b80931d55006e04b8eab03320a9c3fa83bb0276148402f801b04a613e40c38099113e185c48495f51e2a0ba497783a307c608da04bd3170275017e36892c4803713d400d980b003604ec29080cf0179006e77c80151e2604ec16482e91e2a63ec4bd89390036002478780d7328e3c5c06791891e0e1cfc33b8f1080373be400a8f1302760ba478a98fb12f624e436982c90a4202d42c280091e1e651c33a84b303b23c1c4688ede802b1b7c00a82b700360a5a00ac6df0276148427e825327ce005402f82e71d55017e1b88f0302764f9c16b8eed002a0b2477c82a111d200ac04c889f11ca1cec2438f16803704ec6938d23041e0adc36f813b0a4213f41298f0300361f94ae9401bb3123aac39d8f17002a3b7c09d82e105ca1b7c29084fd04a6349c691801b0b5615442d285491e1e3c3430e93e1019e51a474b833b07461ff4768803d255e048200dc13b002a1b7c29084fd04a6349c691801b2d760ef200dc0090b690056cc484fd0dbe04ec47f8f0f0a42258478682d71dda3aac1b8873b2d7a3c0c78b85e91df10026004809703a9002600a872f003602c40e180b1002a13f4004806e803702c400a803903ae13f4316851d0036039c02f801b0162005401c81d701be521439c8061027d017e00d80b1002a00e40eb80090a3a14e4a4284b5040a1cbc02f40e7b276150a00ac0090162032c04b80b101ce482c00a81d7025207240a88193054a006c05881170ab243f4294864b027905460738833025202c400a81d72416025c00d81c9054a070c0d48193028a0654a0941298162039c00a81d7025203ca00ac4ff01b20052094c0e7012e02c40c9920b016204a40a881c3003602c42ac852901d105460588833035104a601582a500361c3436996930e7e18b42d7851d03ba1854905801b016254340bf8c1f0672098a073c0b1059a04a40588097032602c407396f103ae072499a889b123e227c30b91cf028a02c4b7881d7054a006c39981a91db21cfc07441298162039cb7881d703920a9400d818f0b3e023c04b81930056026444b889b123e))) (q (ReplayFast.packedGroup 6 0x38c318800909f61d0c3a280ed2f26548c8ef91f32aae1622076c0030e86038c00480f90e8a03a431880ed171e2e544258851173249845cb40f989760512076c0a701c6002439e87430e8a03a431884fb0a62197c064846508ba0c3c18b80ed01f213d4a49829881db000c0d4920703ae008c3f4814501e61b4c6d492c9054e03b207cc0a709ee038c004863131ee040c0fc9775165603f2053c0f90e7a029a07cc193014e03e4a15814b03ad03e60c980a701f2052e00880f281f316dc02881a8814f064c06580a701f2052c079815102ca059c0d484d30c62037c6ed84fb0a8602b439f802b00121b4c0b487e930924af44bd818521064f34abb80fd08e6623c269802101be0b34019868504f105a6318802b0116002427d8b6f31ee06140dd8099013a225cc2880fd0b420b320b3c1650012000c0d480fd0c6213ec01586d325921fa45b79335112e022c2398515311e23e4135859b31ee06ec128825703010596318802b08e6002427d8165266a06a444b86d3318a4b240b887e9311e2dbc11a41658056000c05681a9040a21dc0a24151814e052c07980f903861ccc0a88003266a226c48f91cf0289054628f84fb0c62037c2a184b5028a1c6c3ea414ba67a075a0a3c51f09f60ac41d383d881f30a7c07c978103ad03e607c847300120a944368167059e09c43be81d100da16840a3814b2b6e225c8cc988f27ee1b4446d4147859e1df403681d100561b94c1d83a32d124fda07cc29f08e6002413d8267051605d4bc0802d03ae12843be806d048a51642d0919927ee0e8cc1d86d10dca623c0df40a78196051c00181c30072075c015808b0dd611cc0a88047097205949749487014e5284b0794ad112e097c07c855d0c7221f20b2c03903ae0a8411581a482a3081428d822b11e1051e397807a80a718c406f800900a60da41b781b502b6087c22781f2827f13ec59885dc827b02140d3413b86ca032a099d791028902fe36980be816303c402fc0b100bd03b600490ee8163025c0d480b12682075c3698003266a022c28a88a1039e064c2db8097035202c49a081d7054a1b4c0019335113e185c37b86450116225c2ce9851258a0bc42f3979109f208c4b1f821703da068c6458c8303f902c60d480972682075c00180b10b3a179c045979104620514a2a82048163026c0c9409d8346086c12b814e81370044065409780064d040eb80f3012e026c04e80b1028a064c25e9485016f1dec0e140b181e6182404d409d8e7a03ca04dc097028a026c39d80f2813703cc9a081d70006027487b86df05660a5c39e82c90136433a04ec0032682075c02f81a50c3a167401186dc81370a848ea40978e7203ca02fc00901f900a63f1936c8007000c09d401b83b2200a001c09700063aaa003c0cf0eee0bb417583668007006cc0b809b00520ae40018f0300be001c0048f0f1e2a3b442ac812a800f00a400d981705720abc0018f030a42001cbb98879007a0274b7e8165016260ec126832f019e349ca3440b180121b440588ede813b006cc098645007a0d0c157981710f2606c04d80290572000c781805f0a42002405b801507160274b19863f0ce61d742c997e1011641a430f87e712360a94076409d816e000c7818521000e00241709201024200646d884b320d25342001c05f0052027415c813d01363c5415284f9000e0024b1f864529f625ec4c288a10132000c787409b80520ae400d83bb01364f82076c009016e3bc477b83511dd503060209694813b605c00d409b81da04fa00dc0150052006a02ac2e925de1484067928505d602f40ec918307721ccc4d7402980523c0c02a809b1046027409980c11e2904ce05b801510da128477a40c180523c0c02a809b104602740c3805f104602741a484b508e6002436980c10e7e04cc877915711d22462099c6d3011618c427d80070a2a55740c281b5257a3b44205865281831dcc369847300123c847728147311e063444b84ac813b11cc00480b7002a025c7598eaf1d4a3ad47538ea31276145404785a12a42027432587f1042a3ac204ec473002a025c7598eb51276622204dc05509f6033cc9b40558c6213ec2908007016e005402a81bb06ee177c2ee88150b4a026c06783490042012c35f88d30ee9026e97d83f92619015602a80291e0611cc27d8007001202dc00a80971a0234fcc1e8d431a6e3444684808b0da61454152955d081606bc686405589f6001c0e086313136554c2ee80211a4e169440a81692c9a05740aa937f01360fe404e4029802a3c4c27d80070052502c322993100aa208c0de81510116148400a8631019e06d490698a3326e00841bb859b0fd24ea43ca88310dfa21cc0ae815512f6088c1dc809b1a86614468f409b8b4a4dfc9b6405580aa00a60148ed080ab02dc0e0826c805300a404b805f02a23aaa014c0151e26208c0de84fb0116026c44f88970c2e4664014813311b205bc02a80c082df001c773985129f60e0476e4133800e0024792970d29f5030627d80930da246642908007286a071c31880cf26020eca02ac09b112e466444f8617011614842cd9435038e015406783490172133402180c080ab001c0048f2530a253ec1c08f0a805301b427d85210602166c76f930727ed001e0de813d0aaa001c781805f054a583c09d8029096a0d22003c0151e26001c02a86d31e29) (q (ReplayFast.packedGroup 6 0x3e42070c00508e65ad40018fa7239e246c05380d881bf036c7cb40d9800a0184b5a800301b2037c7a88da91eb1037e468988f1f1103667d08f5711a23e1a065c0050e6e1d0c3a280612d6a000c7ad8fab1f523e7ccb88f8a818314d400297f10c8202decb78092816321043ee8416815f15bc38a40ad800a5ad400180ad015e00447ce93d71f0902be057910681473dec7bc80a31f0102be88c8da9223d027e04f8f80815b44840088f9e81532c6c032c065162d028e0518f72814f1b4409440a39b523dfa04fcf8b27ae3eaa04dce4d1caa38ac7228da91cb9025e6d48f8280f7001402b81e9017101be28a812d264901864cb800480bf523c0024053800a13fc06284c731d5014600284ff2bce0c1c04f403bab2a001201cc2af01c900d600281ef2d46189c27d852b0b46131c39f80a303ca1652002c0050e72001401d872f01620144002872f0076018c09e873b0e7a014c01c81d7006a03dc06580e901fa17a405b81a480a30014397873d09fa01bc01a403b8c6200d401d8031000a1cec39e8009036a037c0ad921f00a2205c07086a1071a53aa01dc0050e7a1cbc01d803903ae000c0d480a90289014e002803500a6535c0c94053828a064c002873d0e5e00ec01c81d700a6133c001805f0352008cc508288807700ec0d4872f0009014e0928004807700ec07882050e1a001437580352cea025a01dc0050e7a1c34002803501ee081428d80b711e100de15282c0800b001401a80f1006e5e540eb4037806e001407880f3006a64bc0a285710076022c98e80033266081402392b5096a0024a03873701fa0b3416f81a8806f001401a8115025e03c40798193006e075c030801100f6002431881b501be056c0298735074e487c0708597101501ee00280f3032600dc0eb80610022032c01581a900f6081443b814511d600d203dc00501e202b4030c00501e6064c01b81d70136000c00280f3032600dc0eb808b08e603c401a9335113e225c30b80610352002436995f501fa1fa428a988f11f20b342cd81ab31ed01860c9800301e6001401b80a703ad00de078830d035200dc0a3405181be00d4318921f036a056c10f84352302002401884fb31462dbcc7b81f309da0dcc0758141269e15ca022c4c9000500160ce808b000a03cc0288737035233f41028011032613e426780090e8a03f402280e880a30014acb805e800b014407980610b6e00d40c980af2cea055c475807b05a200143ea8144815f01440c980cb01e6000c02f80a7a66a226c48f91cf020901ee01a80df08b5018615280ca80a3022c01a80f30196002415280fd0b3a0144b3a85c32af208142aa864508ea143c4c0952101d21cd40d44051801203f406582a509f200d400192e9113e227430b91c700a203a4a1889031a79014639a805e807700d401f85c32d2a04ec0014037806e00d6004803500a201ec01d8193038603f403081d70e6600e407982d10f962d6c0d24061ab2e032c2ac81950e5e03cc29482a501d2316c3258356806b014407e803b00f600d439780f2806b070c01a819300c2000cace820d028a192c07740618ab200b439a80e90fde2fcc399806080f700d407880fd007601ec0e1873d014d01ee07e803b00f6070c053c193035203cc2ac934103ae0654095407b80f6017a04ec4b5013900ee07e803b040a00ec02880a70b3a00d40e180af018212ac0eb40c1abde155406040a780be1fec1024051806a03c201dc0a70a3e01442aa84f9006a03c40e192110b3a1cd4074861d2bde075c01d995527460c02057c61d0e6a03a2053c475006a03c40d481c300be55e4053866f01e5029e9a081d7011661541f0409d8c360cd42a14051806a170c058803500a2075c01c80d90a0a47b490287350c8a0a7c0c280e901e2254c079405189f258fc2e18003093a5e4433780e3028900d601a8733014e0514057957900a2027400180a701da5ddc0eb40ed806a038e39b80e2815f18c405740e3827603ca057c0a7006a147c27d80af0a86133c39b809d00060144053820501e6032cbc793ad03ad02be05380350042147c29f80e3015e04bc45785a70b3102be053809d0a7e038c01a8737004201443ca80ae81c715a40c140af8a3e04bc07993492b36173c2e18df3000604ec0eb409d8e5e00d2028c0a709820af432e80412d2a00d428f8d73022a17c201ac035040a014434980a7001208c2028c035014e08140289567028901460538035040a15bc2b4851b004210bc0a240358352027401a80a7038616dc0288693019608b400180df2af21914a2185b700a203cc02586d313060692054c22d0195027609980a6806b06a439e80f301da029c04e95790c8a1d0c90381d70da602bc01a81cb1306068201ac009014e1cf404e80ed015e00d426787450e86199427b95792d9e25cc2e180e30c6219dc07c85d90152082c18d808681531d1407180a92c8a243c11240a98e8a09f41be86c50cfa0c0c35380a881f3029c01a84cf0e8a1d0c3328973240e075c01080e30c6226b43b0827704fa5f341718bd8815f1b4c26780e30c62376cabc86450e8606ecc7b87e9028a1bd44bd8939015d03b605384f70409027639e80a7240e075c27b80e30c6200240d480ed055603e43a2809d029e06ec23282232c8a032207cc745014e481c0eb84f701c618c404e81bb08ca4b74c6487a281db) (ReplayFast.packedGroup 6 0x5784266957900521b6c3d5803f0982096400180af04ca2cea057c00509f257842669579005213040018e910e76033498a8d6a805300140148021041d00a602080d1259e004400280d109f258fc020803f2bc21334290874709820964010823f1be2135c3cf8029067e0e3406982530dd202bc410887b00120c62069c549274215ea014c0050f3e0d2c0868029003e015c9bf40d18022001427c95792bc2133405b828d072a48041138011000a148427c963f01a25784266803f017a55e402080b7051a60fc1ca920f1a1e1d1c069829d0dd22f9c0048d7c81a71f8cab840298ada15d4014940e81a30044002957909f2578426680b701a20a3405a858081a30044002957909f2578426680b7051a0e54b1f80410a42008405c9191003e042c24240b7800a01641279190807f0014008957909f2002401f8733019e0bac5d3802101a21b6c900828d2c7e16041ca81d9044e319405b92750861034600284f9019e4b44c9b40cd813638acbc78e54819714fc15e40c3800a110c19280bc807f001400484f90a76150424b8499002600fc8c8871f012617349088603274502de00286e1016d02b6002853f245e4642053d2fb0009028e33e80a310a2212c42b8cd28147028c427885519ed028e667884719a1027e0028011004642d46f0852109f623c4c9b90cb219a12842569413112e42e449386a925b6430204dc00501124c5c7c840898022001400585212192002441180cf069218c48a8909f096a026c82d806d00d2456439d872f22ba02244784069800a0a949ba81c725e602e405e800300860b24034409b800a004400580cf0a4218c41a48e4d1c9206d46ec97f501724644c6081df01364ae417088e10e8d026e0028e4d1c92002c290804c80df0b0c06e404d85660374478400b80164d047c8400b802200148a4800922a2033c864800b09f256545d38003226e11d40379159054a013499a915b113e227439a8617238e45749e98d3d286206542aa86452816416a037c0051c9a3924107400b800a452400590f10012454406785211c9a3924888806f09fa1cec8ae809b053e5af464186df048e34ec12686c11072024c8ad94690742088441384d52f2e2e6204dc0050012454439d915d0c3a13f400590f10b3a148472695ed20b603540d9909f031e1cbc8ad865f104e0adc5ef406f8022001488884732292002c878800922a216747268e4921924564152804d22b6001c82d95ed0c3a1bc2026c00500224324152800b21e2022c00491510b3a033cc2a85152ab6225c3f79335281a4574001905b0c6a201a005c011000a00248a890c907760a840cc800b222200acae0809922ba227c39d80550c2e4564c7d915a80170014726806f20b6035400480cf174e0134005406f80224324150800922a2158c44f889d0c2e471c1ef915d0e764564c7d873522b5013601d8003226e454484f85a1000a004484f808f219206143b49159266a227c44b890930a2456c17498170e6a4bbc878880f22b9002e00880050076000c997800b21923e44724913722a2427c726808b041e16848ac9335112e6144026915a801701bc00880230136430489a909304ca04d489c9335054a225c44d8c491126027c89d80370da6623c322800b26420af204fc00500224304c0b8735267e439a04dc135012e026c0028023272a5e3c44890a122be2264c0b98af21e5026e0028011009a433204bc0110976011c045822d20e2431c16f90ca80df00149978f831ea6357c7c78d5b041e023c2d08f9301c60186002804db02e0152008c00528be0042024cc4100090046026806100920044709806e80c30014290800901a201843a287432b2e03a401087252d6a000c04b94690136399204bc36100df0cc4002404d800a263c0264061800a03443a18ba6809b01340049152809b001402696b50006444c89c84f90e86143c8ac959722be4b6c33b892d13221d148b08827014e1c4a026c0050e8601348a580d10a4212040738348809b001401080cd00c20134234845d0a421c9472a946880c30184850404d809a001406685210e4a03a42db802109020124b3b8e5528d20d9c9e3404d800a0334004848100925ad4b6580d3096a58e4acb87452cda46248af91610b06071c28a804c80a346640b597d48093001406180051146001406896b500060024acb80490e862e9c06d874501be014406d87431f2101467c780971f29012600282d7000a03a43a187452b2e008400480d12d6a64acac8801300ae01440248313232603ac6e84051800a148406880bd2b221d0c3a280e92b2e008400487252d6a11a40fc946900a203aa024c00501a20c8414f80c3000a03b406895910e861d1437595972d6a000c0778227030a01bc27d92dd0652027c00296b500061d14acb80090e86028c23987f100920384369984901b225ea037c0052d6a000c3a280d12b22565c00487430146148405e81c7019602b43f7804912a601bc97140ef800a5ad400187452b2e00243a180a30a6e18c406580ad0fde012407098c51f2102b63a187452b2e00240568f9881db001429080d1017a5644c95800901d2565c3a2883f0e86008439296b5000608040fa81ff00a203aca34839f2fea07849a1815301961b6409c8847009103ae1958d7081d30014068852105b9027e04f8fa880933de47d180491f41038e7ca80472842)))) (q (q (ReplayFast.packedGroup 6 0x16c0ba8007012a030400882f3262a02bc0449733013d030609880e9024a0534010803d069e18c40da81d1021502560038131024a071c02d809701fa0254005803b007a007c0d18db1018212ca01dc0df0075002e25e800a81bf03f407888bf01d50256003809380b605d2003c0cf262a001a046c09703861ba43ef804a803b02340494007815e007407680070e7605ac0678009012e13f406180fd0206018c24080f709aa41a43978095007e037c446800a81ef03dc003407381b21f0a003c103011603f401384810042037c01d80f3020a12e4287859d000a03ac039892916ce19d4084861f0352246c003985101290426075818f020a022c322981303160bcc04a8e7d095901ce0c7802708e6226448e837f01321bbc03941038012018c07e8481037e135439c810301be06fc0b4863109f603f4045802700c6025c24080eb020a13542d0873f0e661b2c35f809530a2246cae880f9807a06d41bb98a32d5e0bfc40d401d803a03c207bc0f30042042200ec01d01db0024081401d81be007401d80ed02d603f403184810e7e13540df40ed81da007403180fd090213540df803a81df5914b9f80bc81db210c076850f0bce007404b80fd08e602bc01d84fb019e18c40b48733035e030c39c80eb00da025408282570da60bcca2681bb17a903b600e933d00750076004810301be068409c859d01fa156425c80470a1e044c07b85912b8e05ac2f685eb0e761cd445f80ef0e7e03b400e80f8834303f406f8345015d03de07b81a1032e0c5207ec02901f9074696181ce825f131c09741ad835a341a0e7c0cf3192088c11380d102ba4abc066805901b5073627e86df009504f600180e70279072e2099497014504ee01e864f1d2e0acc19683f502ee5d243b0813b093d03560049058800b0354002401b803600120e4c33d0009070e18c8004812707c4002404b81260012008c011009507061b38004800f001c00241bf8692001202ac055000906f6123800483730c8c00241af8f6e0012084c109000906b6110800482ef05dc00241ab802223da0d4c01112d1069e9428004834b115c0024017802e00120d1d4330009068600884e081ff004407f419d80221a820cdc777000906662af800483270044250418da62600120c5c4310009061e008819a830700446774181802237d20bfc751000905f6cca800482eb180c0024171ac5200120b7d379000905ae00890ce82d3208c0024137826e00120b3d89100090596c60800482b30c740024157860a00120a9c33700090546c4b8004829f59b4002414dafc600120a5d2b90009051ea348004828b5fd40024141afbe001209ed311000904eea448004827330cc0024135adf20012099d5e1000904c6ac88004825f0a1c002412dae0e0012095d6b9000904a61768004824b4624002411980224da208ad30d000904369588004817702ec002410b80221d1a02cc0590009015e02b8004820b004486541038022431a07ec011217103e6008907481e700446f240f1802240ca077c01120ed03b6008907881d7004483840e985c2001205ac0b50009039e174800481c7004423740e185ca001206fc01121810376008828c809f013c00240c7818e0012067c0cf000902f605e8004817302e400240dba322001206cc1d90009034e0ef800481a3078c00240c5818a0012065c5270009025e290800480b7016c00240958022433201dc011218900a69a0800509f2033c00480290a42025cb7c8635018600ec39982eb2c52032a01dc011000a00ec27c80972df218d40a6403b800a033c014803b0006025432286eb0cc20db439780d101363e0c3558f94812f133404d80290076000c04a84cd012e034426084b50c8a034c3978f8301563e52069c03b0006025404b8f9281a30044001866f1f4a3d9204bc011099a00ec0018095012e026c1328f608157558c96d40978982133401d8003012a026c7c18011000a00ec00180951ec200247c780cf0a4213043db8029091e13340558131016e08bc900828d072a034404b8b7f17362d2c17a867702b22d82068c011000a3d8458980d1162902ae00284f90076000c04a80091f1e033c29084c10f6e2cdc29d8b390bd602ac5a18f950e6a030a04bc011000a3d840988233045e025c2c38c23168a2dc4068c2a30cee3dacc0b8f94812f00145d0867725f63e5204ac0952f22026a01bc2a5266a00dc44f91633012453204ac005019e025424e809701a2001204bc095012e5e3c11680290cde457a04bc0050022025424e80290a42033c06990cd0cde025a069c005019e03460048693005213e4290873505d6030c065d2372dce001204bc011000a4b6c49689910012025c86581d92a8e129204ac0cb012a026a065c005002200a433084cd0c8a1ccc3589891218244ec01b9138812b001434980cb012a034489d40958196034c0028693004600a432284f90a420024067873505d62e9c06192370e5e44e41528095113e475430b82c90dee1b4439540d38022001486681192182033cb1440cb8022001434980cb218203460678ba68197001434980290c8a00dc0678ba70cde44e2014c0cb005103369bf8004805300a429d82bc815f00447b04041a0da41541168f48807f09640024029800a004427c95e1099a55e401486db007e01040578843292a1d1a057c01100523794008800509f2) (q (ReplayFast.packedGroup 6 0x39e07080e581124cd444d891f239e026a001c03102b6000a070c017010a039c8a640dd85f64b64164804301b5035e2c2816e81970614b9383d68167038406880bc816306d40e740af80b203a406d40ad82fe11ac0a34081816e0202032c03300c902ae39380b080cb0584032408f89764412041c15f00cb075c03f4057805206fc0938045819e05ac0d3801080030a7c15280f1000100fe02581cd0e3e042a01cc03d023e046c60d879b01e900d606780158002003c0148f75007e002c25c8f8301ba00d400080291eea00fc25c8f8302ce19d409882c9001e00e47ca80151f263e340578f6b31f625ec49c994700123e3a01fc0391f2a00547c9800f1f1a00a47ba80af1abe00fc0478f5302a200147b598831e8500fe01c8f9500123e3c28a800f1f1a16740148f750002009c00a8f9308e602bcc2a984d12363dac2459479055e1914b9e8f42807300d40b88000806b00d404d80390e663e5201cc0350136131c7c184b5002a3e4c0078f8d00523dd404b80af0da6144401c80db017a016401f835b050601147a198830e8210ec7b5404580523dd40008027002a3e4c0578d5f3036054cc258f6a807f356c6af810c807300d404d8d5b1abe00e4066805701d2025c6ad8d5f021a02e201cc4b5002a3e4c0078f8d00523dd40578283007e191401c8f6b3106610c7a1403f802a3e4c36980af096a00a47ba8001004e471414f82a31ed61afc0724035896a00a47ba8001004e00547c9800f1f1a025c6ad86930c9603b40dd91cf12f205140938f6b1246246c33a80b9017605940a582af0c2e466406581c701d23e54c1593bf2d8a1fa47cb833b08c6106420896c3030a0e8ca088f52800300547c9800f1f1a00a47ba8097015e356c6af804f018e00cc00b80b9004a026c07380e9069a3e540eb8001010601147c140258066031c0ea81d30105005e04b804f018e02ea00ac02509fa025c6af8017009e031c00a803302c602e401f8173006a19b402fc4fd1d2e1b7c00f86c9009500d61a781a4802f003c0148f750e76005c39c800a802f3e5c01a80091f2e00947ca801709fa003c01480971ab6357c7c7865f104e320c74b81032d7a05dc1eb857909ca2ef45ff4035804a3e540148f75004e13f40078f8d1ab6357c3228143091602ac076891b1f0625e449b86750196160c02f8f8f0b3a00d202fc1b90c9900d628a861d279500960de80179ed613f40078f8d012e02bc6ad8d5f00be3a5c0d486df1f2a1cec3f18f8f00963e5c24f85b10c3a209cb5d885b02ee27147a1894f0c19003e067863109f600a47ba8473012e02bc09984b5015a009c00b8f9300ca026c26386cb0d7e1ccc39f8f831f2a3e5c00e85110da602cc06d80132db2599c14f833301ae00d47b58f8f0fe2003c9668025030a25ec2aa97d52aa625847a940d7a78610241fe83f1039502ce27d86310266019404d8733012e1cfc00e8f970d7e1b2c6ad8d5f0592035c07480b300265b64b3393c3051e102408981ca816702e415780b281af019404d873f1f2e1ccc7ca80171f2602bc01a8f6b1f1e0a8c06b97f9259902ce072810c80cb00a47ba80171f2602b431884fb0266025c0578d5b0d2605e48e7864b028a049c33a8923017202ec0b280650196185c07380e90da213d414882932d8a473437a810b05461fa47b586c32ce1005e05684fb0c6204cc0148739002e049a056c4fb0c6204cc0e9809b008a3e0c04b804f017602cc7c9872f1f2a19dc39d801d1f2e02b44a18bb51f1d02ce16480291eea039c0598f9482e300a47ba872f02e21ccc7c98f830316026a0ecc083179a000a0b1c0c7008a012200bc097019e005a06ec4c702ce1a0c0a7805b012e356c05c81652d8a0abc35880e480c7018c0b1408180c60372001c0810005020e041800280ff01fc0014087810e000a0b0c1610005057e0af800283af0a04001407d80fa000a0eac285000501de03b800283a7134c001415b82b6000a017c02f000500c60188002806700cc00140c7818e000a027c04f000507061b081c08397210c0e540418082001a08bc029022d04eec09813a8023033c00841d1805208aa055c0ed0155070e8ea8088803b007432f40ad8d6e02b20ddc2ef011106a628e86568347521c04441a19efa03f20c5d3db0111062607691b682f303b44cc416b819e06220a1d9891831044e02b8c08821308b40444081809e0202041c04f010501fe027807e802b344c00a410381c256fa07bc14d1c5d03c6062919281db099404440eb812e033c00481ae8197016c06584b281bf00a40a68e0a818300a470940a3829a38aa04fc0292229025639c809a8113033c01d406580b6025c04a403b800e00ec39c84fd0262049402d809700921cbc032808909ea161425991db2fe23a5c159876f02f21c2c00483788113001c683803a80cb025c00bc72f19f2341c092814d00b616142d384b3002e127a01dc0070112131c0b386b50112001c02d84c7029e059c092809f0c0a0c7c01e809702ca04c407480212d8a0a0c98a81c7037e05d40958201040e00ec032989f11e5027e044800700b6025c0b2813101d2008409284c7029e5b1498a816702661cfc35a84fb02d6475c0a1800902ea164c18f887f007a028c23081f911e61a42044c007034e022201dc00700b605d4318803a812b059c25985350b0a5e62044c009000e) (ReplayFast.packedGroup 6 0x5940558631009a09cc43d85df021655dc0cd4011818e013c04b80b90c62013401380112e3207d42ef4011818e06fc31887c902d2089c0da8010809b074c0df404180660d3a01dc0c7008100ae01586310052025c01082690b4a013486d803b018201ba026c097077623c201bc029208d00b604d84bd011d009e4359742801f009c09e800e8023025c067804f0172034c00b802100ca00cc0669859003d003e00581bf004e074c04d802b0022033c04b804f02ca12d401080af005a003c0818e551cba064c3b9402b812e033c013804f0172034c00581bf02d200dc03b81cd09e6033c04b8027002e002c318872f006e1cec0df81d300fa0974cc484b5004206d41138309009a352c322800f01363974051802b2f510106018815b00fd00de01b800a80772654c2d4037812e0acc478970103a1009e0139989001606fc25a8035004e02540768097019e13ec004873b01861ce4318872f02d2008405981cd0b4e0acc74b88f10196616c0c18117005e2c5cbc9814d2e0201b434e8040804f002c02b9341006e022400581bf096a18c40b484fb019e002404b8035266a0a94b07889f113652b42aa88e51126191406e825d004e00ec39f9155214603e4034905e8077039401b4027806e022499a889f0c2e002c0df84b5054a583c2aa8897011600240678097016600ec05780270c6213ec23980210da602fcc24859b0fd2614447c989b31461454877949301ee5e240a3915706be11ac489883c806f4d0401a800b019e002404b80b3007600dc044800b037e12d431884fb019e002404b80d7035e5c0c0b580451122238c04d886d01da037202bc73300ae015201dc4fb012e023439a80a0806f002c31880cf001200ec01b8b2b22a500ee0449341006a002c0df84b502d25ef4b07806d10da015c35f803b20b900de06981c7006e018404b80cf016602bc9a08035001606fc25a863102d213ec00480210aaa17742ef859b00ba07fc8a9808921423954957905d00da4dd458c82f9188d01762aa8009044e20c48a9915f1caa458440583d1104e43ccb998b24806f4d0401a800b0c6205a40678009030a06d4adb88972332454c59581c7214252cc82e402f819e02041cd9388805b04e427f81b1019e025c0278017005e02e407880d30522007c278804a801700dc0678021012e017c72a9341006a002c02780170172034c012c0650199002e013803700be00b403590a10012454c0128645019e063cc5894d1112e12e4005893722721cfc092812f22c2071c02e915e80d7395409c8175000a00d404e905c80bf0094322805f00d605d404a8043097a03b4268406b80d6662401a406b80be00b40128645019e025434984bd01da5344101818f00d6424a02fc097019e0024012804f02ca02e40ba80d3015e0734cb7866d00ca00cc02f88bb0eca16d2016c037229600b43978084805b00b401b914b004a191406780950d2603b4101913300d7069c0d6402d806e452c012864502ea016c0279133012a03b41014025806e01ac012914b20ae66240168035012605d402d804f2266025425c81890e5e23b2049c037004a452c0359057005a033c3978085229a02540c48693035a44ca012c06b006e033c0048021012e009472a905d268200d404e80db017205d40e380d32142024c45f91610e7e03340058064813b016c02783452271009603580cf001200a404b84fd33121cec0618035004a05d406c805b009e05bc04a8693097a049ca428b8d17322ca42fb80d4804b662401a84fd00d6033c5de8025024a1ce40b181c70136002c07694850c4240b2012c72f331200d40358025012a12f447694850212413a012c73b09fa033c04b804f0172071c0129061013a4292012c097019e013c05c80d3038e009404d8033331200d427e80e71b4e0692073c0cf0012027484e82092125027645f809d31010216042914c8127454c8a5905d21421874c40406bade200d401b803b0136024c72a806a81271cec09d406bb026025c06780b3015e00840bb8147020a21b403281c303460b2409891388077025c06780b3015e00f40108693012a39540734037801201ac9a080350076026c0128089266a227c44e8617238e024c03080370c8a604c39f811d2bea455487a8e8b22c5039e0a38283308900de0309341006a00ec04d802501121cfc01b4093805215e49a080350076026c0128089266a225c152808b00d6033c239806101d21564bd681950a522d2c58e80e7055e024c0e240e981aa615482f403ba68200d403580cf0042025c32580e9015e02cc07a82a5007603cc081c065028d03d60678021012e1acc87e804f002e01940198da7069a02e2074c0610dd64d0401a80cf004200a404b80af016603a414f82a5032603cc0e08597025903a69a080350c96033c01086b3009e005c0018065096a05643b98e5c81cf002c39f91a680d701ac070d341006901ae71e806b019e02ba035c0e101120a94074960f1106191407393351136224c44b808b019e00240108097228e01ac0b280b902ea051c0e3909b26ea415c141984280d738e400491470c8a249c044802708e6016c00c8043293244cc035850f2b76097cb528545079e5f5447c909b0b36036433c80bc81d3038406784b901d20b24098913281d3039c07084b901124cd444f89910012451c25a9133025e059c33a99472299))) (q (q (ReplayFast.packedGroup 6 0x6401481130612354cb9e83ff02a22fc483f402b9086000c14f8013000a063404b80b90056081c0ff81f9007a604c6b0819c800b000c14f80191086004c00286bc802b1eac1c98146800b00440578003053e06340108029012e210c0bf8005002a0e54004800b028e038c07e8d530ec21d940a882a50b6a073470d40158022025c0bf8003053e02bc0108239071a002c0608146800b210c001829f000a004e05380152a1a0ab2002c003053e0634009803d000a0e64015c011012e02e400c8029001605d410381f91d061a42002c011012e02e400c80210052210c0058175040e07e40028e8330821a4200cc843000600b40a880111086000c016829f004200a404b80af0056006400980391026073474b93e706aa0fec95583ef016a048c9b38071043900e60088c83016601dc40c81470f2a60fa015c0111086000c0168c83015e025c059829f014e008401580771032051c1a0810a8057004404b80b901a6210c001802b005a320c05780b3053e002c004806f004200a40e68e970b6a0fec1f787650aa24f743828e830e0e1a92016c01100120a7c04b881f09fa09bc92092552b4205d4034402b80120a7c09c8b77036e01a200ecbf92115005604b801c800b00243d6803e8007004402e8029108600240058003000a100c109807f221e443403a90da800b4cbc0088029000a15e4001800b018200542728b1d0022002c0148f3f1eee008404b8e83032e05d403d8f6700b2202a00ac0110052002c886801100520024005800500ba443c823859d0c3a472c3f987ef21b60adc88940058022000c02e8843012e05fc0c0800b00525bc4015802d0dd65ab400a800507d6066401c87ab0f5a38546a98dbd031e1a4201cc461012e05fc01080af028d0016008818101c603fc188835f072e001401c401580225bc404b817f088a002c07e8185080607e418880bd00760b2402f8014805b0044421809702fe06040058009005200b40fc819f041602e400c8013024247a49d181cd222500b6421809702fe06040158021005a07fc1cb8137017205f408c801906ea10141f5817b163d00b6008800b001200a404b811f00e647a49d1911309fa1c0c129402b8426081c10c81010171000e01685370006002404b8843005601b201fc19b01dd00b60018009012e210c06180fb0006018400887590eba210c3d58009012e030c005802100525d2c01f802d03364974c68873902ce444c0d7807d02ce2e8c882402d80520e7c3df8087009200b45cb807910922df201fc011001200a4363814501b605d42da803e80c3210c001805d0f8a1f041cf839d00c200444219497001600a4c2086c7026a020411f806b002605d2040c0110016025c04080bd017607ec98d408180520a3c1ea90da80d70044043806b047e02a401e81c480c3004442187c5073a0e7c1ad835d0f82525c3d58097001601740108029056a055cc2087390d8e072409a80871d0602a40fd96670171000e02e8843000600443c680970fd61c2494a853708b1000e0088843012e0024005805d00521fac92d82b507f20184040804f002e02e40e380850a6a000c013408580221c2443f829106f10206008884300ba1fac92d83f900c200a415a87090016444c43f8097001201bc3f480fd01020de436886f9130a228499a8014810314dc064407f8022496a03ec7ef221901de00887570ec22062015c02b01dd01beb988637017901b60368b89170e211c5c0406d80da2eec42a8bac80db21244278baa80d700443f68f771e9e06447b340698022025c40f906b09fa1b7c1bc401d8186025c00e883706a61c9c30580bc80bb00440108029012e210c004800b01fa01745ac87ad246603bc0618129033613f4ab58b570e6211842088b47071e0e4c429811080bb00440058009005220940358b4f00ba01a488c8733104e447a035c01100160024014809700d62d544268b47040e05bc5938b4d0bee443a035c843292e5d2cc20823a80d30044005800900521874887406181b213ac0a080d909da02e202fc02323a101765a78b591096213c4238b55168e17545ab40578052444a026c735013d01161528c48805748cc08a401180ae00a4015800f0022022427d81bf019e4d040259113009a166c022803501164cd444b809f30a24412022c0cf012e00ac014800f016602bc0048011037e01349a0863102d200840a6816b008a04940a3810b0342071c235805c80af00a4015800f001213bc02b814d004205a431880cf2682069c0b58045024a042c0d081c7015e02b402ec0b1004d015e02e84f509d21b4427780290056003c0088089001205a431881bf019e4d0406d9113096a049c35f804d017a00d4009873f0d961b1c0688023054a08fc11e808d259206043f480c9183a015a02ec029002206fc093802b0052003c88982912682033c0df863109ea13a43688011011200242db86930e661cfc35f80352e7e008c15292c916b22d443f485db169e09845aa88450ea5015e004915721223e04034904c809b069c3998126802300cc0084027806a42141f6910e8023031c008807f016e013c04b80b901a6003c0b28273018201941ba4011818e013c01480970172034c0b280170c6209cc0b0815b03ea0044013813f003d009eabb879730be0d1a008c15b018e013c0158029012e02e40ff81f502c2004400b84fb0012) (ReplayFast.packedGroup 5 0x2439f80028033131c0a780c509fe014c09880310266012c095829116ed000e097805b003a006400180cf001e05d4092802f004600a401581c70da6145444b818f00a1008600680e080334d0401a80890032003600e800d0135006639f8018800b0084002400d801a011201cc02103b100c604b80d68007000c8ab4029805206aa008c011229500be0148003226100b601490848057000c0149090804f003417e4025812e02e2011c02900063e02005c0110052000c005401d8022000c014801d00171cec005401d801e015a00dc0110052443200cc0110006453a00ac0030029002e0059116801b00340088003001600560149116801b004407080910016033c0108029012e1cec006804f002e02e40698019002a004401080cf0016025c02780b9007602dc06080650219006607e82a51c36009200ac011009e05d40148097019e02e40e3800b004d0036008863501c2002c0678029088a006400d800d002a008c076873f0039008e0088635019e089c0ae8149012e00a4010800b0e7600ac069802301fa444c99a889b1126019c02180470176037c06640158c6a033c0068015162e1cfc017400d802200a4005873b222600440048029019e002c39d84450c6a006400d80970042038401581c7030a06cc07e93ef113e185c44b9199005a003484390dd0b4205b41e195f50e6a447a006c0110052033c00584450c6a006400d80e1030a06cc07e93ef113e185c006907b31f60154847400d8022002401480cf00161cec22286350032006c04b802101c200ac0e38185036603f443693ef113e185c44b9199005a5a0c006804c805b004407e9119224a4224877941131f60e8c08a9126805700240928225044602f40ae8155020e03ac08780a51656443a00dc0d90d3d0066008863501c2002c0678029088a00ac06c801b044a1fdc00c402b802218d439d80e10122002c0678029088a3a0c9f788972332006411281c72096004400580e1005202442228635019e3a0c00c8225038e004400580fd054a00a404880278012009a00cc0110052002c070873b27de226c44988970046022c06780970012052400c81f5024a02e4021806701da1cfc89491232236442439a859d30a244aa00cc097019e04dc00a8b170736018a00ac01101c2002c07e80cf139a008c39d808b0052002407682f901321cd439f9113112e44ac89198552235004e0108031009e020c0ac4003819e000a002c2af0259000e0028003053e008404b80af0166004c3d58015028e0e7411d40139086000c14f8013003203ec0028003053e210c01595a1030e0a540088003053e001401595a12db2210c009800b031a)) (q (ReplayFast.packedGroup 2 0x191482e88e50f1e009a000c0e1019e003400380030066003c14f8193000202bc02080f3000a007c0eb86ba801f003c06780090006038400b801b018200b42cf89a5002600da00bc1c7001900561648008801b001c06780248013000c00b4007809e000e00780150e7e0384001800d000d000e04480210032) (ReplayFast.packedGroup 1 0x1000e05d2000c0cf0012000c00680170016038400a80330002395400890a1020a015c01c818f096a56dca6888bf113e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42675 : (runProg 6 (evenMask 217) (s42675,get4 s42675 0) p42675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h80 h82 h85 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42675 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3192,Z7144,(R u1 Z3 1)⟩,⟨(R u80 Z810 80),Z4072,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1539,Z5165,Z1539,Z1539⟩,⟨Z2412,Z6519,Z2412,Z2412⟩⟩,⟨⟨Z189,Z3321,Z7349,Z189⟩,⟨(R u82 Z1029 82),Z4384,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨Z2626,Z6682,Z2626,Z2626⟩⟩,⟨⟨Z478,Z3589,Z7728,Z478⟩,⟨(R (R Z1227 u8 8) u56 56),Z4688,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1936 101),Z5956,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2781 120),Z6837,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z669 u69 69),Z3814,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1399 27),(R Z4852 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2169 u108 108),Z6136,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2951 57),Z7000,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨Z35,Z3209,Z7170,Z35⟩,⟨(R u80 Z826 80),Z4144,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u27 Z1559 27),Z5327,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6566,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R Z298 u69 69),Z3380,(R (R Z7380 u44 44) u108 108),(R Z298 u69 69)⟩,⟨Z1109,Z4464,Z1109,Z1109⟩,⟨Z1786,Z5636,Z1786,Z1786⟩,⟨Z2661,Z6714,Z2661,Z2661⟩⟩,⟨⟨Z509,Z3637,Z7758,Z509⟩,⟨Z1248,(R Z4765 u8 8),Z1248,Z1248⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6001 u44 44) u108 108),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 Z2837 120),Z6874,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u80 Z699 80),Z3859,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1446,(R Z4878 u8 8),Z1446,Z1446⟩,⟨(R u37 Z2291 37),(R (R Z6205 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2998,Z7027,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3263,Z7244,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 (R Z934 u81 81) 82),Z4220,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u91 Z1597 91),Z5403,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2525 121),(R (R Z6634 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u80 Z381 80),Z3443,(R (R Z7653 u44 44) u108 108),(R u80 Z381 80)⟩,⟨(R u82 Z1138 82),Z4536,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u104 Z1845 104),Z5735,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 Z2686 120),Z6739,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3710,Z7784,(R u91 Z555 91)⟩,⟨(R u82 Z1348 82),(R Z4797 u8 8),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u120 (R u104 Z2057 104) 120),Z6022,(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u120 Z2903 120),Z6908,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z716,Z3886,Z716,Z716⟩,⟨Z1503,Z4992,Z1503,Z1503⟩,⟨Z2345,(R (R Z6265 u44 44) u108 108),Z2345,Z2345⟩,⟨(R Z3099 u108 108),Z7052,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨Z139,Z3293,(R (R Z7277 u44 44) u108 108),Z139⟩,⟨Z999,Z4304,Z999,Z999⟩,⟨(R u80 Z1644 80),Z5507,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2579,(R (R Z6650 u44 44) u108 108),Z2579,Z2579⟩⟩,⟨⟨(R u104 Z398 104),Z3545,Z7694,(R u104 Z398 104)⟩,⟨(R u85 Z1186 85),Z4612,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5778,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2738 101),Z6773,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u80 Z608 80),Z3762,(R (R Z7831 u44 44) u108 108),(R u80 Z608 80)⟩,⟨(R u91 Z1382 91),(R Z4817 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2139 u44 44),Z6078,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2935 121),(R (R Z6975 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4011 u8 8),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1520,Z5103,Z1520,Z1520⟩,⟨Z2379,(R (R Z6466 u44 44) u108 108),Z2379,Z2379⟩,⟨(R u121 Z3144 121),Z7118,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3196,(R (R Z7155 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u80 Z814 80),Z4088,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1544,Z5177,Z1544,Z1544⟩,⟨Z2421,Z6534,Z2421,Z2421⟩⟩,⟨⟨Z193,Z3337,Z7357,Z193⟩,⟨Z1034,Z4400,Z1034,Z1034⟩,⟨(R Z1734 u38 38),Z5579,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2641,Z6696,Z2641,Z2641⟩⟩,⟨⟨Z488,Z3603,Z7737,Z488⟩,⟨Z1232,Z4708,Z1232,Z1232⟩,⟨(R u101 Z1940 101),Z5964,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2794 120),Z6850,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z677,Z3820,Z677,Z677⟩,⟨(R u27 Z1403 27),(R Z4858 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2193 u44 44),Z6154,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2955 57),Z7007,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3232,Z7178,(R u1 Z40 1)⟩,⟨(R (R Z852 u18 18) u21 21),Z4160,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u27 Z1566 27),Z5338,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2464,(R (R Z6575 u44 44) u108 108),Z2464,Z2464⟩⟩,⟨⟨(R Z322 u8 8),Z3386,Z7385,(R Z322 u8 8)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z4480,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1811,Z5662,Z1811,Z1811⟩,⟨(R Z2668 u56 56),Z6722,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3644,Z7763,(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4774 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1998 101),Z6005,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2850,Z6879,Z2850,Z2850⟩⟩,⟨⟨Z703,Z3863,Z703,Z703⟩,⟨(R Z1473 u21 21),(R Z4886 u8 8),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2311 101),Z6210,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7033,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3268,Z7251,(R u1 Z99 1)⟩,⟨(R u27 Z945 27),Z4236,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1617,Z5417,Z1617,Z1617⟩,⟨Z2547,(R (R Z6638 u44 44) u108 108),Z2547,Z2547⟩⟩,⟨⟨Z385,Z3460,(R (R Z7669 u44 44) u108 108),Z385⟩,⟨Z1148,Z4556,Z1148,Z1148⟩,⟨(R u104 Z1851 104),Z5744,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2691 120),Z6745,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z565,Z3719,(R (R Z7819 u44 44) u108 108),Z565⟩,⟨(R u82 Z1353 82),(R Z4803 u8 8),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u121 Z2096 121),Z6032,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),Z6916,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,⟨Z1507,Z4997,Z1507,Z1507⟩,⟨(R Z2353 u38 38),Z6272,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3103 u108 108),(R (R Z7061 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u120 Z3299 120),Z7288,(R Z163 u8 8)⟩,⟨(R Z1011 u18 18),Z4324,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u80 Z1649 80),Z5518,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u82 Z2583 82),Z6656,(R u82 Z2583 82),(R u82 Z2583 82)⟩⟩,⟨⟨(R u1 Z417 1),Z3563,Z7699,(R u1 Z417 1)⟩,⟨(R u85 Z1190 85),Z4628,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1892 101),Z5800,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6778,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z622,Z3776,Z7835,Z622⟩,⟨(R u91 Z1387 91),(R Z4825 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2148,Z6086,Z2148,Z2148⟩,⟨(R u121 Z2939 121),Z6983,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z761,(R Z4023 u8 8),Z761,Z761⟩,⟨Z1527,Z5117,Z1527,Z1527⟩,⟨Z2385,Z6482,Z2385,Z2385⟩,⟨Z3158,Z7124,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3201,Z7159,(R u1 Z18 1)⟩,⟨(R u80 Z818 80),Z4104,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1548,Z5192,Z1548,Z1548⟩,⟨Z2430,(R (R Z6543 u44 44) u108 108),Z2430,Z2430⟩⟩,⟨⟨Z247,Z3352,Z7361,Z247⟩,⟨(R u85 Z1072 85),Z4428,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1755,Z5593,Z1755,Z1755⟩,⟨Z2646,Z6700,Z2646,Z2646⟩⟩,⟨⟨Z497,Z3615,(R (R Z7750 u44 44) u108 108),Z497⟩,⟨Z1238,(R Z4733 u8 8),Z1238,Z1238⟩,⟨(R u37 Z1970 37),Z5984,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,(R (R Z6865 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z681,Z3824,Z681,Z681⟩,⟨(R u91 Z1423 91),(R Z4862 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2217 u108 108),Z6162,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3240,Z7184,(R u65 Z63 65)⟩,⟨(R u82 Z923 82),Z4180,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u91 Z1580 91),Z5352,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6586,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩⟩,⟨⟨Z332,Z3415,Z7396,Z332⟩,⟨(R u85 (R u82 Z1127 82) 85),Z4504,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨Z1815,Z5691,Z1815,Z1815⟩,⟨(R u120 Z2674 120),Z6727,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u27 Z529 27),Z3652,Z7768,(R u27 Z529 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4782 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z6009,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u120 Z2890 120),Z6891,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u80 Z708 80),Z3874,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u85 Z1482 85),(R Z4895 u8 8),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2320 101),Z6221,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7042,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3276,Z7259,(R u65 Z116 65)⟩,⟨(R u91 Z970 91),Z4256,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1629 u16 16),Z5461,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2565 u18 18),(R (R Z6642 u44 44) u108 108),(R Z2565 u18 18),(R Z2565 u18 18)⟩⟩,⟨⟨(R u104 Z389 104),Z3477,Z7673,(R u104 Z389 104)⟩,⟨Z1167,Z4572,Z1167,Z1167⟩,⟨Z1860,Z5751,Z1860,Z1860⟩,⟨Z2700,(R (R Z6757 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3746,(R (R Z7823 u44 44) u108 108),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1371 27),(R Z4807 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u121 Z2109 121),Z6062,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2924 57),Z6923,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z747 u16 16),(R Z3984 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1511,Z5061,Z1511,Z1511⟩,⟨Z2362,Z6280,Z2362,Z2362⟩,⟨(R u57 Z3112 57),Z7066,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨Z175,(R u120 Z3304 120),(R (R Z7336 u44 44) u108 108),Z175⟩,⟨(R u82 Z1016 82),Z4344,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1659,Z5526,Z1659,Z1659⟩,⟨(R u82 Z2587 82),Z6660,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R u65 Z443 65),Z3569,(R (R Z7714 u44 44) u108 108),(R u65 Z443 65)⟩,⟨Z1201,Z4648,Z1201,Z1201⟩,⟨(R u101 Z1898 101),Z5852,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2762,Z6824,Z2762,Z2762⟩⟩,⟨⟨Z644,Z3786,Z7844,Z644⟩,⟨(R u91 Z1391 91),(R Z4833 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2161,Z6096,Z2161,Z2161⟩,⟨(R u121 Z2943 121),Z6990,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z770,(R Z4039 u8 8),Z770,Z770⟩,⟨Z1531,Z5133,Z1531,Z1531⟩,⟨Z2392,Z6497,Z2392,Z2392⟩,⟨Z3173,Z7131,Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3205,Z7163,(R u65 Z25 65)⟩,⟨(R u80 Z822 80),Z4124,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1552,Z5253,Z1552,Z1552⟩,⟨Z2434,Z6556,Z2434,Z2434⟩⟩,⟨⟨(R Z272 u38 38),Z3373,Z7369,(R Z272 u38 38)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4444,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1762,Z5602,Z1762,Z1762⟩,⟨Z2651,Z6706,Z2651,Z2651⟩⟩,⟨⟨Z504,Z3620,Z7754,Z504⟩,⟨(R u120 Z1243 120),(R Z4757 u8 8),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u37 Z1974 37),Z5990,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2831 u56 56),Z6869,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z691,Z3837,Z691,Z691⟩,⟨(R u91 Z1427 91),(R Z4867 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2222,Z6194,Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z7023,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3258,Z7234,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 (R Z930 u81 81) 82),Z4204,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u91 Z1590 91),Z5371,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2497 57),(R (R Z6629 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R Z348 u69 69),Z3434,(R (R Z7645 u44 44) u108 108),(R Z348 u69 69)⟩,⟨(R u85 Z1131 85),Z4520,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1822,Z5714,Z1822,Z1822⟩,⟨(R u120 Z2680 120),Z6731,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3666,(R (R Z7779 u44 44) u108 108),(R u91 Z546 91)⟩,⟨(R Z1331 u18 18),(R Z4792 u8 8),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u120 (R u104 Z2053 104) 120),Z6014,(R u120 (R u104 Z2053 104) 120),(R u120 (R u104 Z2053 104) 120)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6901,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u80 Z712 80),Z3880,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1496,(R Z4902 u8 8),Z1496,Z1496⟩,⟨Z2335,Z6230,Z2335,Z2335⟩,⟨(R Z3075 u44 44),Z7047,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3285 u56 56),(R (R Z7273 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u91 Z982 91),Z4280,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1634,Z5472,Z1634,Z1634⟩,⟨Z2573,(R (R Z6646 u44 44) u108 108),Z2573,Z2573⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3509,Z7688,(R u104 (R u80 Z394 80) 104)⟩,⟨(R u85 Z1178 85),Z4592,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1880 37),Z5767,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),Z6762,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u80 Z596 80),Z3754,(R (R Z7827 u44 44) u108 108),(R u80 Z596 80)⟩,⟨(R u91 Z1378 91),(R Z4812 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2135,(R (R Z6073 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u121 Z2931 121),Z6930,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4000 u8 8),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1515,Z5078,Z1515,Z1515⟩,⟨Z2374,Z6450,Z2374,Z2374⟩,⟨(R u121 Z3137 121),Z7113,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z184,(R u120 Z3310 120),Z7341,Z184⟩,⟨Z1025,Z4364,Z1025,Z1025⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5540,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2601,Z6670,Z2601,Z2601⟩⟩,⟨⟨Z463,Z3575,Z7719,Z463⟩,⟨Z1212,Z4668,Z1212,Z1212⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5874,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6832 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z660,Z3799,Z660,Z660⟩,⟨(R u27 Z1395 27),(R Z4846 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2165 u108 108),Z6124,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2947 57),Z6996,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4048 u8 8),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1535,Z5154,Z1535,Z1535⟩,⟨Z2403,Z6510,Z2403,Z2403⟩,⟨Z3181,Z7136,Z3181,Z3181⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3193,(R (R Z7152 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u80 Z811 80),Z4076,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1540,Z5171,Z1540,Z1540⟩,⟨Z2414,Z6520,Z2414,Z2414⟩⟩,⟨⟨Z190,Z3322,Z7350,Z190⟩,⟨(R u82 Z1030 82),Z4388,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1726,Z5572,Z1726,Z1726⟩,⟨Z2630,Z6688,Z2630,Z2630⟩⟩,⟨⟨Z481,Z3591,Z7730,Z481⟩,⟨Z1228,Z4692,Z1228,Z1228⟩,⟨(R u101 Z1937 101),Z5958,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2783 120),(R (R Z6841 u44 44) u108 108),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3816,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1400 27),(R Z4854 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2170,(R (R Z6142 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u57 Z2952 57),(R (R Z7002 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3210,Z7172,(R u1 Z36 1)⟩,⟨(R u80 Z827 80),Z4148,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u27 Z1560 27),Z5329,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z6568,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z300,Z3382,(R (R Z7381 u44 44) u108 108),Z300⟩,⟨Z1110,Z4468,Z1110,Z1110⟩,⟨Z1787,Z5656,Z1787,Z1787⟩,⟨Z2662,Z6715,Z2662,Z2662⟩⟩,⟨⟨Z510,Z3639,Z7759,Z510⟩,⟨Z1254,(R Z4766 u8 8),Z1254,Z1254⟩,⟨(R u101 Z1995 101),(R (R Z6002 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2839 120),Z6875,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u80 Z700 80),Z3860,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1447,(R Z4881 u8 8),Z1447,Z1447⟩,⟨(R u101 Z2304 101),(R (R Z6206 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7029,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3264,Z7245,Z88⟩,⟨Z936,Z4224,Z936,Z936⟩,⟨(R u91 Z1598 91),Z5405,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2537 u81 81),(R (R Z6635 u44 44) u108 108),(R Z2537 u81 81),(R Z2537 u81 81)⟩⟩,⟨⟨Z382,Z3446,Z7656,Z382⟩,⟨(R u82 Z1139 82),Z4544,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1847,Z5736,Z1847,Z1847⟩,⟨Z2687,(R (R Z6741 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u91 Z557 91),Z3712,Z7786,(R u91 Z557 91)⟩,⟨(R u82 Z1350 82),(R Z4798 u8 8),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u104 Z2059 104),Z6024,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R (R Z6910 u44 44) u108 108),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z717,Z3887,Z717,Z717⟩,⟨Z1504,Z4993,Z1504,Z1504⟩,⟨Z2348,(R (R Z6266 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3100,Z7056,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z141,Z3294,Z7279,Z141⟩,⟨Z1006,Z4308,Z1006,Z1006⟩,⟨Z1645,Z5508,Z1645,Z1645⟩,⟨(R u82 Z2580 82),(R (R Z6651 u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z3546,Z7695,(R u104 (R u80 Z399 80) 104)⟩,⟨(R u85 Z1187 85),Z4616,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1889 101),Z5782,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2740 101),Z6774,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z615 u108 108),Z3763,(R (R Z7832 u44 44) u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1383 91),(R Z4819 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2140 u44 44),Z6080,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2936 121),Z6976,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4012 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1524,Z5104,Z1524,Z1524⟩,⟨Z2380,(R (R Z6467 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u121 Z3149 121),Z7119,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3197,(R (R Z7156 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u80 Z815 80),Z4092,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1545,Z5184,Z1545,Z1545⟩,⟨Z2424,Z6536,Z2424,Z2424⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3339,Z7358,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1035,Z4412,Z1035,Z1035⟩,⟨(R Z1735 u38 38),Z5584,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2642,Z6697,Z2642,Z2642⟩⟩,⟨⟨Z492,Z3604,Z7740,Z492⟩,⟨Z1233,Z4724,Z1233,Z1233⟩,⟨(R u101 Z1941 101),Z5965,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2804,Z6851,Z2804,Z2804⟩⟩,⟨⟨Z678,Z3821,Z678,Z678⟩,⟨(R u27 Z1404 27),(R Z4859 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2195 u44 44),Z6156,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2956 57),Z7008,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3233,Z7179,(R u1 Z42 1)⟩,⟨(R u82 Z920 82),Z4164,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u27 Z1570 27),Z5340,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u80 Z2465 80),(R (R Z6576 u44 44) u108 108),(R u80 Z2465 80),(R u80 Z2465 80)⟩⟩,⟨⟨(R Z323 u8 8),Z3388,Z7387,(R Z323 u8 8)⟩,⟨(R u85 Z1123 85),Z4488,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1812,Z5671,Z1812,Z1812⟩,⟨(R Z2670 u56 56),(R (R Z6724 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u27 Z520 27),Z3645,Z7764,(R u27 Z520 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4776 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1999 101),Z6006,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2858,Z6880,Z2858,Z2858⟩⟩,⟨⟨Z704,Z3864,Z704,Z704⟩,⟨(R u85 Z1475 85),(R Z4887 u8 8),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2313 101),Z6218,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7036,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3270,Z7254,(R u1 Z100 1)⟩,⟨(R u27 Z947 27),Z4244,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1621,Z5421,Z1621,Z1621⟩,⟨Z2553,(R (R Z6639 u44 44) u108 108),Z2553,Z2553⟩⟩,⟨⟨(R u104 Z386 104),Z3463,(R (R Z7670 u44 44) u108 108),(R u104 Z386 104)⟩,⟨Z1154,Z4560,Z1154,Z1154⟩,⟨Z1854,Z5745,Z1854,Z1854⟩,⟨(R u120 Z2692 120),Z6746,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z567,Z3722,(R (R Z7820 u44 44) u108 108),Z567⟩,⟨Z1356,(R Z4804 u8 8),Z1356,Z1356⟩,⟨(R u121 Z2100 121),Z6054,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2917 57),Z6920,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z738,(R Z3976 u8 8),Z738,Z738⟩,⟨Z1508,Z4999,Z1508,Z1508⟩,⟨(R Z2354 u38 38),Z6274,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3105,Z7062,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u120 Z3301 120),Z7290,(R Z164 u8 8)⟩,⟨(R Z1013 u18 18),Z4328,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u80 Z1651 80),Z5519,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2584,Z6657,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z434 65),Z3564,Z7702,(R u65 Z434 65)⟩,⟨Z1193,Z4632,Z1193,Z1193⟩,⟨(R u101 Z1894 101),Z5814,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2753,Z6820,Z2753,Z2753⟩⟩,⟨⟨Z640,Z3780,Z7838,Z640⟩,⟨(R u91 Z1388 91),(R Z4826 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2150,Z6088,Z2150,Z2150⟩,⟨(R u121 Z2940 121),(R (R Z6985 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z765,(R Z4024 u8 8),Z765,Z765⟩,⟨Z1528,Z5128,Z1528,Z1528⟩,⟨Z2388,Z6486,Z2388,Z2388⟩,⟨Z3160,Z7126,Z3160,Z3160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3202,Z7160,(R u65 Z19 65)⟩,⟨(R u80 Z819 80),Z4112,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1549,Z5235,Z1549,Z1549⟩,⟨Z2431,(R (R Z6544 u44 44) u108 108),Z2431,Z2431⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3353,(R (R Z7363 u44 44) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1083 85),Z4432,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1759,Z5595,Z1759,Z1759⟩,⟨Z2647,Z6702,Z2647,Z2647⟩⟩,⟨⟨Z498,Z3616,(R (R Z7751 u44 44) u108 108),Z498⟩,⟨(R u120 Z1240 120),(R Z4736 u8 8),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u37 Z1971 37),Z5985,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2827 u56 56),(R (R Z6866 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z688,Z3825,Z688,Z688⟩,⟨(R u91 Z1424 91),(R Z4863 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2219 u108 108),Z6164,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7019 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3245,(R (R Z7231 u44 44) u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z924 82),Z4184,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u91 Z1584 91),Z5361,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u80 Z2477 80),Z6588,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨Z334,Z3417,Z7633,Z334⟩,⟨(R u85 (R u82 Z1128 82) 85),Z4508,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z1817,Z5699,Z1817,Z1817⟩,⟨Z2677,Z6728,Z2677,Z2677⟩⟩,⟨⟨(R u27 Z531 27),Z3661,(R (R Z7776 u44 44) u108 108),(R u27 Z531 27)⟩,⟨Z1307,(R Z4783 u8 8),Z1307,Z1307⟩,⟨(R u120 (R u104 Z2047 104) 120),Z6010,(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6892,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u80 Z709 80),Z3875,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1483,(R Z4896 u8 8),Z1483,Z1483⟩,⟨(R u101 Z2322 101),Z6222,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,Z7043,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3277,Z7261,(R u65 Z117 65)⟩,⟨(R u91 Z971 91),Z4264,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1630 u16 16),Z5462,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2568,(R (R Z6643 u44 44) u108 108),Z2568,Z2568⟩⟩,⟨⟨(R u80 Z390 80),Z3479,Z7674,(R u80 Z390 80)⟩,⟨(R u85 Z1175 85),Z4580,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u104 Z1863 104),Z5752,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u37 Z2703 37),Z6758,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3747,(R (R Z7824 u44 44) u108 108),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1372 27),(R Z4808 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2112,Z6064,Z2112,Z2112⟩,⟨(R u57 Z2926 57),(R (R Z6925 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z748 u16 16),(R Z3988 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1512,Z5065,Z1512,Z1512⟩,⟨Z2367,Z6290,Z2367,Z2367⟩,⟨(R u57 Z3118 57),Z7067,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z177,(R u120 Z3305 120),Z7337,Z177⟩,⟨(R u82 Z1018 82),Z4348,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5529,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2588,Z6662,Z2588,Z2588⟩⟩,⟨⟨(R u65 Z450 65),Z3570,(R (R Z7715 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1202,Z4652,Z1202,Z1202⟩,⟨(R u101 Z1899 101),Z5854,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2771,Z6825,Z2771,Z2771⟩⟩,⟨⟨Z645,Z3787,Z7851,Z645⟩,⟨(R u91 Z1392 91),(R Z4836 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2162,Z6098,Z2162,Z2162⟩,⟨(R u121 Z2944 121),Z6992,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z776,(R Z4040 u8 8),Z776,Z776⟩,⟨Z1532,Z5135,Z1532,Z1532⟩,⟨Z2395,(R (R Z6505 u44 44) u108 108),Z2395,Z2395⟩,⟨Z3174,Z7133,Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3206,Z7164,(R u65 Z27 65)⟩,⟨(R u80 Z823 80),Z4132,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1553,Z5255,Z1553,Z1553⟩,⟨Z2435,Z6560,Z2435,Z2435⟩⟩,⟨⟨(R Z295 u69 69),Z3375,(R (R Z7377 u44 44) u108 108),(R Z295 u69 69)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4448,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1763,Z5605,Z1763,Z1763⟩,⟨Z2655,Z6710,Z2655,Z2655⟩⟩,⟨⟨Z506,Z3632,Z7755,Z506⟩,⟨(R u120 Z1245 120),(R Z4758 u8 8),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5993,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 Z2833 120),Z6870,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z694 u16 16),Z3840,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1428 91),(R Z4871 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2276,Z6196,Z2276,Z2276⟩,⟨(R u121 Z2980 121),Z7024,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3259,Z7238,(R u65 Z68 65)⟩,⟨(R u82 (R Z931 u81 81) 82),Z4208,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u91 Z1591 91),Z5372,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2499 57),(R (R Z6630 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z349 u69 69),Z3437,Z7646,(R Z349 u69 69)⟩,⟨(R u82 Z1132 82),Z4524,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1828,Z5716,Z1828,Z1828⟩,⟨Z2682,Z6732,Z2682,Z2682⟩⟩,⟨⟨(R u91 Z548 91),Z3668,(R (R Z7780 u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R u82 Z1344 82),(R Z4793 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6016,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6905,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u80 Z713 80),Z3881,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1500,(R Z4903 u8 8),Z1500,Z1500⟩,⟨Z2336,Z6254,Z2336,Z2336⟩,⟨(R Z3076 u44 44),Z7049,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3288 u56 56),(R (R Z7274 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R Z985 u81 81),Z4288,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u80 Z1635 80),Z5494,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u82 Z2574 82),(R (R Z6647 u44 44) u108 108),(R u82 Z2574 82),(R u82 Z2574 82)⟩⟩,⟨⟨(R u104 Z395 104),Z3510,(R (R Z7690 u44 44) u108 108),(R u104 Z395 104)⟩,⟨Z1180,Z4596,Z1180,Z1180⟩,⟨(R u37 Z1881 37),Z5771,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2732 101),Z6768,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u80 Z602 80),Z3756,(R (R Z7828 u44 44) u108 108),(R u80 Z602 80)⟩,⟨(R u91 Z1379 91),(R Z4813 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2136,(R (R Z6074 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u121 Z2932 121),Z6931,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4004 u8 8),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1516,Z5083,Z1516,Z1516⟩,⟨Z2376,Z6454,Z2376,Z2376⟩,⟨(R u121 Z3138 121),Z7114,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z185,Z3313,Z7343,Z185⟩,⟨(R u82 Z1026 82),Z4372,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5545,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2616,Z6672,Z2616,Z2616⟩⟩,⟨⟨Z471,Z3577,Z7720,Z471⟩,⟨(R (R Z1224 u8 8) u56 56),Z4672,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5918,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R Z2778 u38 38),Z6833,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z665 u69 69),Z3810,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1396 27),(R Z4847 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2166 u108 108),Z6126,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2948 57),Z6997,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z807 80),Z4052,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1536,Z5156,Z1536,Z1536⟩,⟨Z2404,Z6512,Z2404,Z2404⟩,⟨Z3186,(R (R Z7138 u44 44) u108 108),Z3186,Z3186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3194,(R (R Z7153 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u80 Z812 80),Z4080,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1541,Z5175,Z1541,Z1541⟩,⟨Z2415,Z6526,Z2415,Z2415⟩⟩,⟨⟨Z191,Z3326,(R (R Z7355 u44 44) u108 108),Z191⟩,⟨(R u82 Z1031 82),Z4392,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1728,Z5574,Z1728,Z1728⟩,⟨Z2632,Z6690,Z2632,Z2632⟩⟩,⟨⟨Z484,Z3593,(R (R Z7734 u44 44) u108 108),Z484⟩,⟨Z1229,Z4700,Z1229,Z1229⟩,⟨(R u101 Z1938 101),Z5960,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2790 120),Z6842,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z671,Z3817,Z671,Z671⟩,⟨(R u27 Z1401 27),(R Z4856 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2181,(R (R Z6144 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u57 Z2953 57),Z7003,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3211,Z7176,(R u1 Z37 1)⟩,⟨(R u80 Z828 80),Z4152,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u27 Z1564 27),Z5335,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R Z6573 u44 44) u108 108),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z317,Z3384,(R (R Z7382 u44 44) u108 108),Z317⟩,⟨Z1111,Z4472,Z1111,Z1111⟩,⟨Z1788,Z5660,Z1788,Z1788⟩,⟨Z2663,Z6719,Z2663,Z2663⟩⟩,⟨⟨Z511,Z3641,Z7760,Z511⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4767 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1996 101),(R (R Z6003 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2840 120),Z6876,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u80 Z701 80),Z3861,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1469 u21 21),(R Z4882 u8 8),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2307 101),(R (R Z6207 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7031,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3265,Z7246,(R u1 Z89 1)⟩,⟨(R u27 Z938 27),Z4228,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1606,Z5409,Z1606,Z1606⟩,⟨Z2541,(R (R Z6636 u44 44) u108 108),Z2541,Z2541⟩⟩,⟨⟨(R u104 Z383 104),Z3449,(R (R Z7667 u44 44) u108 108),(R u104 Z383 104)⟩,⟨(R u82 Z1140 82),Z4548,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1848,Z5737,Z1848,Z1848⟩,⟨Z2688,Z6743,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z558 91),Z3713,Z7790,(R u91 Z558 91)⟩,⟨(R u82 Z1351 82),(R Z4800 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u57 Z2067 57),Z6026,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z6911,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨Z722,Z3888,Z722,Z722⟩,⟨Z1505,Z4995,Z1505,Z1505⟩,⟨(R Z2350 u38 38),(R (R Z6267 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3101 u108 108),Z7057,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨Z161,(R u120 Z3295 120),Z7280,Z161⟩,⟨Z1008,Z4312,Z1008,Z1008⟩,⟨(R u80 Z1646 80),Z5509,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2581,(R (R Z6652 u44 44) u108 108),Z2581,Z2581⟩⟩,⟨⟨Z406,Z3550,Z7696,Z406⟩,⟨(R u85 Z1188 85),Z4620,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1890 101),Z5787,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6775,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z618,Z3764,Z7833,Z618⟩,⟨(R u91 Z1384 91),(R Z4821 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2141 u44 44),Z6082,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2937 121),Z6979,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4016 u8 8),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1525,Z5106,Z1525,Z1525⟩,⟨Z2381,(R (R Z6468 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u121 Z3150 121),(R (R Z7121 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3198,(R (R Z7157 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u80 Z816 80),Z4096,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1546,Z5190,Z1546,Z1546⟩,⟨Z2427,(R (R Z6541 u44 44) u108 108),Z2427,Z2427⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3341,Z7359,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1040,Z4416,Z1040,Z1040⟩,⟨(R Z1737 u38 38),Z5589,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2644,Z6698,Z2644,Z2644⟩⟩,⟨⟨Z495,Z3613,(R (R Z7748 u44 44) u108 108),Z495⟩,⟨(R u120 Z1234 120),Z4728,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1958,Z5968,Z1958,Z1958⟩,⟨Z2806,(R (R Z6863 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z679,Z3822,Z679,Z679⟩,⟨(R u91 Z1421 91),(R Z4860 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2207,Z6158,Z2207,Z2207⟩,⟨(R u121 Z2973 121),(R (R Z7016 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3234,(R (R Z7181 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u82 Z921 82),Z4168,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u27 Z1571 27),Z5341,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6580,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩⟩,⟨⟨(R Z324 u8 8),Z3390,Z7388,(R Z324 u8 8)⟩,⟨(R u85 Z1124 85),Z4492,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1813,Z5674,Z1813,Z1813⟩,⟨(R Z2672 u56 56),Z6725,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3649,Z7766,(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4777 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2000 101),Z6007,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2887 120),Z6883,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z706,Z3866,Z706,Z706⟩,⟨Z1476,(R Z4888 u8 8),Z1476,Z1476⟩,⟨(R u101 Z2316 101),Z6219,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7037,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3271,Z7256,(R u1 Z101 1)⟩,⟨(R u27 Z954 27),Z4248,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1627 u16 16),Z5426,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2558,(R (R Z6640 u44 44) u108 108),Z2558,Z2558⟩⟩,⟨⟨(R u80 Z387 80),Z3465,(R (R Z7671 u44 44) u108 108),(R u80 Z387 80)⟩,⟨Z1156,Z4564,Z1156,Z1156⟩,⟨(R u104 Z1856 104),Z5746,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2693,Z6753,Z2693,Z2693⟩⟩,⟨⟨Z579,Z3742,(R (R Z7821 u44 44) u108 108),Z579⟩,⟨(R u27 Z1363 27),(R Z4805 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2102 121),Z6056,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2918 57),Z6921,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z739,(R Z3979 u8 8),Z739,Z739⟩,⟨Z1509,Z5000,Z1509,Z1509⟩,⟨Z2356,Z6276,Z2356,Z2356⟩,⟨(R u57 Z3106 57),Z7064,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3302,Z7292,(R Z166 u8 8)⟩,⟨Z1014,Z4332,Z1014,Z1014⟩,⟨(R u80 Z1652 80),Z5521,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u82 Z2585 82),Z6658,(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨(R u65 Z437 65),Z3566,(R (R Z7712 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1194,Z4640,Z1194,Z1194⟩,⟨(R u101 Z1895 101),Z5850,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2758,(R (R Z6822 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨Z642,Z3783,Z7840,Z642⟩,⟨(R u91 Z1389 91),(R Z4827 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2152,Z6090,Z2152,Z2152⟩,⟨(R u121 Z2941 121),Z6986,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z766,(R Z4028 u8 8),Z766,Z766⟩,⟨Z1529,Z5129,Z1529,Z1529⟩,⟨Z2389,Z6488,Z2389,Z2389⟩,⟨Z3170,Z7128,Z3170,Z3170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3203,Z7161,(R u65 Z21 65)⟩,⟨(R u80 Z820 80),Z4116,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1550,Z5248,Z1550,Z1550⟩,⟨Z2432,Z6548,Z2432,Z2432⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3359,Z7364,(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4436,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1760,Z5596,Z1760,Z1760⟩,⟨Z2649,Z6704,Z2649,Z2649⟩⟩,⟨⟨Z499,Z3618,(R (R Z7752 u44 44) u108 108),Z499⟩,⟨Z1241,(R Z4746 u8 8),Z1241,Z1241⟩,⟨(R u37 Z1972 37),Z5986,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),(R (R Z6867 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z689,Z3830,Z689,Z689⟩,⟨(R u91 Z1425 91),(R Z4865 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2220 u108 108),Z6166,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),(R (R Z7020 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3247,Z7232,(R u65 Z65 65)⟩,⟨(R u82 Z925 82),Z4188,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u91 Z1585 91),Z5366,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6590,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩⟩,⟨⟨Z343,Z3432,(R (R Z7636 u44 44) u108 108),Z343⟩,⟨(R u85 Z1129 85),Z4512,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨(R u120 Z2678 120),Z6729,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3663,(R (R Z7777 u44 44) u108 108),(R u91 Z541 91)⟩,⟨(R Z1329 u18 18),(R Z4789 u8 8),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z6011,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z6894 u44 44) u108 108),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u80 Z710 80),Z3876,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u85 Z1487 85),(R Z4897 u8 8),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2325,Z6223,Z2325,Z2325⟩,⟨(R Z3073 u44 44),Z7044,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3280,Z7264,(R u65 Z118 65)⟩,⟨(R u91 Z979 91),Z4272,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1631 u16 16),Z5463,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2570,(R (R Z6644 u44 44) u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u104 Z392 104),Z3483,Z7675,(R u104 Z392 104)⟩,⟨(R u85 Z1176 85),Z4584,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z1868 u108 108),Z5760,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u37 Z2706 37),Z6759,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u80 Z592 80),Z3749,(R (R Z7825 u44 44) u108 108),(R u80 Z592 80)⟩,⟨(R u27 Z1374 27),(R Z4810 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2117,Z6066,Z2117,Z2117⟩,⟨(R u57 Z2929 57),Z6926,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z749 u16 16),(R Z3992 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,Z5066,Z1513,Z1513⟩,⟨Z2368,Z6292,Z2368,Z2368⟩,⟨(R u121 Z3132 121),(R (R Z7111 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨Z181,(R u120 Z3307 120),Z7339,Z181⟩,⟨(R u82 Z1019 82),Z4352,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5530,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,Z6664,Z2594,Z2594⟩⟩,⟨⟨Z455,Z3572,(R (R Z7716 u44 44) u108 108),Z455⟩,⟨Z1203,Z4656,Z1203,Z1203⟩,⟨(R u101 Z1901 101),Z5866,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6826,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z647,Z3789,Z647,Z647⟩,⟨(R u91 Z1393 91),(R Z4838 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2163,Z6100,Z2163,Z2163⟩,⟨(R u121 Z2945 121),(R (R Z6994 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4043 u8 8),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1533,Z5136,Z1533,Z1533⟩,⟨Z2398,(R (R Z6506 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3178,Z7134,Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3207,Z7168,(R u65 Z32 65)⟩,⟨(R u80 Z824 80),Z4136,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u27 Z1554 27),Z5256,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2438,Z6562,Z2438,Z2438⟩⟩,⟨⟨(R Z296 u69 69),Z3376,(R (R Z7378 u44 44) u108 108),(R Z296 u69 69)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4452,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨Z2656,Z6712,Z2656,Z2656⟩⟩,⟨⟨Z507,Z3633,Z7756,Z507⟩,⟨(R u120 Z1246 120),(R Z4759 u8 8),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5994,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 Z2834 120),Z6871,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z695 u16 16),Z3854,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1429 91),(R Z4874 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2278 37),Z6197,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2981 121),Z7025,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3260,(R (R Z7241 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 (R Z932 u81 81) 82),Z4212,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u91 Z1592 91),Z5381,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),(R (R Z6632 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z350 u69 69),Z3439,Z7648,(R Z350 u69 69)⟩,⟨(R u82 Z1133 82),Z4528,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1834,Z5723,Z1834,Z1834⟩,⟨(R u120 Z2684 120),Z6736,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3670,(R (R Z7781 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1345,(R Z4794 u8 8),Z1345,Z1345⟩,⟨(R u104 Z2055 104),Z6018,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6906,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z714,Z3882,Z714,Z714⟩,⟨Z1501,Z4909,Z1501,Z1501⟩,⟨Z2341,Z6256,Z2341,Z2341⟩,⟨(R Z3077 u44 44),Z7050,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3291,(R (R Z7275 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z989,Z4292,Z989,Z989⟩,⟨(R u80 Z1640 80),Z5496,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u82 Z2577 82),(R (R Z6648 u44 44) u108 108),(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨(R u80 Z396 80),Z3512,Z7691,(R u80 Z396 80)⟩,⟨Z1182,Z4600,Z1182,Z1182⟩,⟨(R u37 Z1882 37),Z5772,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2734 101),Z6770,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u80 Z603 80),Z3757,(R (R Z7829 u44 44) u108 108),(R u80 Z603 80)⟩,⟨(R u91 Z1380 91),(R Z4814 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2137,(R (R Z6075 u44 44) u108 108),Z2137,Z2137⟩,⟨(R u121 Z2933 121),Z6972,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z754 80),(R Z4007 u8 8),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1518,Z5085,Z1518,Z1518⟩,⟨Z2377,Z6458,Z2377,Z2377⟩,⟨(R u121 Z3142 121),Z7115,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z187,Z3317,(R (R Z7346 u44 44) u108 108),Z187⟩,⟨(R u82 Z1027 82),Z4376,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5546,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2618,Z6674,Z2618,Z2618⟩⟩,⟨⟨Z472,Z3578,Z7721,Z472⟩,⟨(R (R Z1225 u8 8) u56 56),Z4676,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z5926 u44 44) u108 108),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6835,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z666 u69 69),Z3811,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1397 27),(R Z4849 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2167 u108 108),Z6130,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2949 57),Z6998,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z808 80),Z4056,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1537,Z5163,Z1537,Z1537⟩,⟨Z2406,Z6517,Z2406,Z2406⟩,⟨Z3187,Z7139,Z3187,Z3187⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3195,(R (R Z7154 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u80 Z813 80),Z4084,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1543,Z5176,Z1543,Z1543⟩,⟨Z2418,Z6528,Z2418,Z2418⟩⟩,⟨⟨Z192,Z3327,Z7356,Z192⟩,⟨Z1032,Z4396,Z1032,Z1032⟩,⟨(R Z1733 u38 38),Z5578,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2639,Z6694,Z2639,Z2639⟩⟩,⟨⟨Z486,Z3595,Z7735,Z486⟩,⟨(R u120 Z1231 120),Z4704,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z1939 101),Z5961,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2792 120),(R (R Z6849 u44 44) u108 108),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z676,Z3818,Z676,Z676⟩,⟨(R u27 Z1402 27),(R Z4857 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2188,Z6148,Z2188,Z2188⟩,⟨(R u57 Z2954 57),Z7005,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3219,Z7177,(R u1 Z39 1)⟩,⟨(R u80 Z829 80),Z4156,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u27 Z1565 27),Z5337,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u104 Z2463 104),(R (R Z6574 u44 44) u108 108),(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R Z321 u8 8),Z3385,Z7384,(R Z321 u8 8)⟩,⟨Z1115,Z4476,Z1115,Z1115⟩,⟨Z1791,Z5661,Z1791,Z1791⟩,⟨Z2667,Z6720,Z2667,Z2667⟩⟩,⟨⟨Z512,Z3642,Z7761,Z512⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4769 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1997 101),(R (R Z6004 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2841 120),Z6877,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z702,Z3862,Z702,Z702⟩,⟨Z1470,(R Z4884 u8 8),Z1470,Z1470⟩,⟨(R u101 Z2310 101),(R (R Z6208 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7032,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3267,(R (R Z7250 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u27 Z941 27),Z4232,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1608,Z5415,Z1608,Z1608⟩,⟨Z2544,(R (R Z6637 u44 44) u108 108),Z2544,Z2544⟩⟩,⟨⟨(R u80 Z384 80),Z3456,(R (R Z7668 u44 44) u108 108),(R u80 Z384 80)⟩,⟨Z1141,Z4552,Z1141,Z1141⟩,⟨(R u104 Z1850 104),Z5742,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u120 Z2690 120),Z6744,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z560,Z3716,(R (R Z7818 u44 44) u108 108),Z560⟩,⟨Z1352,(R Z4802 u8 8),Z1352,Z1352⟩,⟨(R u121 Z2093 121),Z6030,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2907 120),Z6913,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z724,Z3922,Z724,Z724⟩,⟨Z1506,Z4996,Z1506,Z1506⟩,⟨(R Z2351 u38 38),(R (R Z6268 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3102 u108 108),Z7058,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3297,Z7283,(R Z162 u8 8)⟩,⟨Z1009,Z4320,Z1009,Z1009⟩,⟨(R u80 Z1648 80),Z5510,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u82 Z2582 82),Z6654,(R u82 Z2582 82),(R u82 Z2582 82)⟩⟩,⟨⟨(R u1 Z411 1),Z3551,(R (R Z7698 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R u85 Z1189 85),Z4624,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1891 101),Z5788,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6777,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z621,Z3775,Z7834,Z621⟩,⟨(R u91 Z1385 91),(R Z4823 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2143 u44 44),Z6084,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2938 121),Z6982,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4020 u8 8),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1526,Z5115,Z1526,Z1526⟩,⟨Z2382,Z6478,Z2382,Z2382⟩,⟨Z3155,Z7122,Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3200,Z7158,(R u1 Z16 1)⟩,⟨(R u80 Z817 80),Z4100,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1547,Z5191,Z1547,Z1547⟩,⟨Z2429,(R (R Z6542 u44 44) u108 108),Z2429,Z2429⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3351,Z7360,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1070 85),Z4424,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1752,Z5591,Z1752,Z1752⟩,⟨Z2645,Z6699,Z2645,Z2645⟩⟩,⟨⟨Z496,Z3614,(R (R Z7749 u44 44) u108 108),Z496⟩,⟨(R u120 Z1236 120),Z4732,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z1969 37),Z5982,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2819,(R (R Z6864 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨Z680,Z3823,Z680,Z680⟩,⟨(R u91 Z1422 91),(R Z4861 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2214,Z6160,Z2214,Z2214⟩,⟨(R u121 Z2974 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3236,Z7182,(R u65 Z62 65)⟩,⟨(R u82 Z922 82),Z4172,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u27 Z1572 27),Z5350,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u80 Z2471 80),Z6584,(R u80 Z2471 80),(R u80 Z2471 80)⟩⟩,⟨⟨Z326,Z3413,Z7394,Z326⟩,⟨(R u85 (R u82 Z1126 82) 85),Z4496,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1814,Z5675,Z1814,Z1814⟩,⟨(R Z2673 u56 56),Z6726,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u27 Z524 27),Z3651,Z7767,(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4781 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u104 Z2042 104),Z6008,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6889,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z707,Z3868,Z707,Z707⟩,⟨(R u85 Z1481 85),(R Z4892 u8 8),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2317 101),Z6220,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7041,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3274,(R (R Z7258 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u91 Z967 91),Z4252,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1628,Z5428,Z1628,Z1628⟩,⟨(R Z2563 u18 18),(R (R Z6641 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3467,(R (R Z7672 u44 44) u108 108),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1158,Z4568,Z1158,Z1158⟩,⟨(R u104 Z1857 104),Z5750,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2697,Z6755,Z2697,Z2697⟩⟩,⟨⟨(R Z586 u16 16),Z3743,(R (R Z7822 u44 44) u108 108),(R Z586 u16 16)⟩,⟨(R u27 Z1365 27),(R Z4806 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2106 121),Z6058,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2923 57),Z6922,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z745 u16 16),(R Z3980 u8 8),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1510,Z5020,Z1510,Z1510⟩,⟨Z2361,Z6278,Z2361,Z2361⟩,⟨(R u57 Z3111 57),Z7065,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3303,Z7333,(R Z167 u8 8)⟩,⟨(R Z1015 u18 18),Z4336,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1654,Z5523,Z1654,Z1654⟩,⟨(R u82 Z2586 82),Z6659,(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R u65 Z441 65),Z3568,(R (R Z7713 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1199,Z4644,Z1199,Z1199⟩,⟨(R u101 Z1896 101),Z5851,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2760,Z6823,Z2760,Z2760⟩⟩,⟨⟨Z643,Z3784,Z7841,Z643⟩,⟨(R u91 Z1390 91),(R Z4828 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2160,Z6094,Z2160,Z2160⟩,⟨(R u121 Z2942 121),Z6988,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z768,(R Z4032 u8 8),Z768,Z768⟩,⟨Z1530,Z5131,Z1530,Z1530⟩,⟨Z2390,Z6494,Z2390,Z2390⟩,⟨Z3172,(R (R Z7130 u44 44) u108 108),Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3204,Z7162,(R u65 Z23 65)⟩,⟨(R u80 Z821 80),Z4120,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1551,Z5251,Z1551,Z1551⟩,⟨Z2433,Z6550,Z2433,Z2433⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3372,Z7366,(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4440,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1761,Z5601,Z1761,Z1761⟩,⟨Z2650,Z6705,Z2650,Z2650⟩⟩,⟨⟨Z501,Z3619,(R (R Z7753 u44 44) u108 108),Z501⟩,⟨(R u120 Z1242 120),(R Z4752 u8 8),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z1973 37),Z5988,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2830 u56 56),(R (R Z6868 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z690,Z3835,Z690,Z690⟩,⟨(R u91 Z1426 91),(R Z4866 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2221 u108 108),Z6168,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7021 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3257,Z7233,(R u65 Z66 65)⟩,⟨(R u82 Z927 82),Z4200,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u91 Z1586 91),Z5370,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),Z6594,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z347 u69 69),Z3433,Z7643,(R Z347 u69 69)⟩,⟨(R u85 Z1130 85),Z4516,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1821,Z5710,Z1821,Z1821⟩,⟨(R u120 Z2679 120),Z6730,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3665,(R (R Z7778 u44 44) u108 108),(R u91 Z544 91)⟩,⟨Z1330,(R Z4791 u8 8),Z1330,Z1330⟩,⟨(R u120 (R u104 Z2051 104) 120),Z6012,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6895,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u80 Z711 80),Z3879,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u85 Z1493 85),(R Z4901 u8 8),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2329,Z6226,Z2329,Z2329⟩,⟨Z3074,(R (R Z7046 u44 44) u108 108),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3283,(R (R Z7272 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u91 Z980 91),Z4276,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1632 u16 16),Z5467,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u82 Z2571 82),(R (R Z6645 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩⟩,⟨⟨(R u80 Z393 80),Z3508,Z7685,(R u80 Z393 80)⟩,⟨(R u85 Z1177 85),Z4588,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1879 37),Z5763,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2708 37),Z6760,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z593,Z3750,(R (R Z7826 u44 44) u108 108),Z593⟩,⟨(R u27 Z1377 27),(R Z4811 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2124,Z6068,Z2124,Z2124⟩,⟨(R u121 Z2930 121),Z6928,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z751 80),(R Z3996 u8 8),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1514,Z5072,Z1514,Z1514⟩,⟨Z2371,Z6449,Z2371,Z2371⟩,⟨(R u121 Z3136 121),Z7112,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z183,(R u120 Z3308 120),Z7340,Z183⟩,⟨Z1021,Z4360,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5537,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2600,Z6666,Z2600,Z2600⟩⟩,⟨⟨Z459,Z3574,(R (R Z7717 u44 44) u108 108),Z459⟩,⟨Z1206,Z4664,Z1206,Z1206⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5872,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6827,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z654,Z3792,Z654,Z654⟩,⟨Z1394,(R Z4842 u8 8),Z1394,Z1394⟩,⟨(R Z2164 u108 108),Z6122,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2946,Z6995,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z805 80),(R Z4044 u8 8),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1534,Z5152,Z1534,Z1534⟩,⟨Z2401,(R (R Z6508 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3180,Z7135,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3208,Z7169,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u80 Z825 80),Z4140,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u27 Z1558 27),Z5276,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6564,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R Z297 u69 69),Z3378,(R (R Z7379 u44 44) u108 108),(R Z297 u69 69)⟩,⟨Z1095,Z4460,Z1095,Z1095⟩,⟨Z1773,Z5616,Z1773,Z1773⟩,⟨Z2657,Z6713,Z2657,Z2657⟩⟩,⟨⟨Z508,Z3635,Z7757,Z508⟩,⟨(R u120 Z1247 120),(R Z4761 u8 8),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5996,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2836 120),Z6872,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u80 Z698 80),Z3858,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1430 91),(R Z4876 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2285 37),Z6198,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),Z7026,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3262,Z7242,(R u65 Z70 65)⟩,⟨(R u82 (R Z933 u81 81) 82),Z4216,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u91 Z1596 91),Z5401,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),(R (R Z6633 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z352 u69 69),Z3441,Z7650,(R Z352 u69 69)⟩,⟨Z1135,Z4532,Z1135,Z1135⟩,⟨(R (R Z1840 u40 40) u44 44),Z5733,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u120 Z2685 120),Z6737,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3708,Z7782,(R u91 Z554 91)⟩,⟨(R u82 Z1347 82),(R Z4796 u8 8),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u120 (R u104 Z2056 104) 120),Z6020,(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6907,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z715,Z3883,Z715,Z715⟩,⟨Z1502,Z4979,Z1502,Z1502⟩,⟨Z2342,Z6257,Z2342,Z2342⟩,⟨Z3093,Z7051,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u120 Z3292 120),(R (R Z7276 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z995,Z4296,Z995,Z995⟩,⟨(R u80 Z1642 80),Z5506,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2578,(R (R Z6649 u44 44) u108 108),Z2578,Z2578⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3515,Z7693,(R u104 (R u80 Z397 80) 104)⟩,⟨Z1184,Z4604,Z1184,Z1184⟩,⟨(R u37 Z1885 37),Z5773,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6772 u44 44) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z605,Z3760,(R (R Z7830 u44 44) u108 108),Z605⟩,⟨(R u91 Z1381 91),(R Z4816 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2138 u44 44),(R (R Z6076 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2934 121),Z6973,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4008 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1519,Z5101,Z1519,Z1519⟩,⟨Z2378,(R (R Z6465 u44 44) u108 108),Z2378,Z2378⟩,⟨(R u121 Z3143 121),Z7116,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z188,Z3319,Z7347,Z188⟩,⟨(R u82 Z1028 82),Z4380,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5548,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2623,Z6676,Z2623,Z2623⟩⟩,⟨⟨Z475,Z3579,Z7723,Z475⟩,⟨(R (R Z1226 u8 8) u56 56),Z4684,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5954,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 Z2780 120),Z6836,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R Z668 u69 69),Z3813,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1398 27),(R Z4850 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2168,Z6134,Z2168,Z2168⟩,⟨(R u57 Z2950 57),Z6999,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z809 80),Z4068,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1538,Z5164,Z1538,Z1538⟩,⟨Z2409,Z6518,Z2409,Z2409⟩,⟨Z3188,Z7142,Z3188,Z3188⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42675 ok42675)
