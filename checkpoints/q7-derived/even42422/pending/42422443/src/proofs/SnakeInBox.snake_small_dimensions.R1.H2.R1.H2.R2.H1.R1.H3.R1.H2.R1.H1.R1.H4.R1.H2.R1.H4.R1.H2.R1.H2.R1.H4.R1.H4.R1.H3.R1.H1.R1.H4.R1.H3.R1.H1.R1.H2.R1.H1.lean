import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s21862 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 900827138461597726) (lf 548883) (lf 548883)) (node (lf 1044936280432255140) (lf 8412670162993851039802) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 16443416773) (lf 16980549813)) (node (node (lf 945840594210685075) (lf 1135014320964337722) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 864788446912544936) (lf 107761669537806) (lf 864788446912544936) (lf 864788446912544936)) (lf 123709890928797) (lf 70926620958785)) (node (node (lf 10478164982626875818004) (lf 8264898035527627112476) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575583) (lf 129755526299716) (lf 12953575583) (lf 12953575583)) (lf 9003074085041039229124) (lf 3359035)) (node (node (lf 864779649745649816) (lf 7896044219945569435678) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 128106595147973) (lf 7231916388498450808846) (lf 128106595147973) (lf 128106595147973)) (lf 13429788191944442740780) (lf 3162479))) (node (node (node (lf 2483200005) (lf 963877533915988008) (lf 2483200005) (lf 2483200005)) (node (lf 11611185293) (lf 9371846814931498893376) (lf 11611185293) (lf 11611185293)) (lf 14430150809) (lf 8523833403)) (node (node (lf 7822230220957885309074) (lf 1117002671837872200) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 319511) (lf 96767358402586) (lf 319511) (lf 319511)) (lf 140202833862871) (lf 17249018049)) (node (node (lf 1302559) (lf 8264925057125391384604) (lf 1302559) (lf 1302559)) (node (lf 11806492703664302850080) (lf 130856782774366) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 131407277777095) (lf 3260741)) (node (node (lf 55528894341157) (lf 8486276985408123666472) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925339) (lf 87970862596116) (lf 1925339) (lf 1925339)) (lf 17114718383) (lf 3539321))) (node (node (node (lf 891803995751956615) (lf 1116999921515298860) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11879702671) (lf 8412724220483030745172) (lf 11879702671) (lf 11879702671)) (lf 1117015867253227720) (lf 139105067180253)) (node (node (lf 1261038683667218452) (lf 1035951072684589152) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3825541145) (lf 127554087092256) (lf 3825541145) (lf 3825541145)) (lf 6510321697) (lf 3522841)) (node (node (lf 8191075032088930599054) (lf 8265096193911231774748) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1614019) (lf 7231844329804901122060) (lf 1614019) (lf 1614019)) (lf 57731139051561) (lf 3539285)) (node (node (lf 3154452519) (lf 9371846801737359360040) (lf 3154452519) (lf 3154452519)) (node (lf 14832738445) (lf 8117288053041151606810) (lf 14832738445) (lf 14832738445)) (lf 130857723297968) (lf 878288798956634136))) (node (node (node (lf 113261375897743) (lf 900827139937992756) (lf 113261375897743) (lf 113261375897743)) (node (lf 3288719405) (lf 87970325725196) (lf 3288719405) (lf 3288719405)) (lf 14967070931) (lf 141304358985951)) (node (node (lf 120409073901723) (lf 6198817663272125448220) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414197357364863002) (lf 127555160834096) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 55531981545509) (lf 3408175)) (node (node (lf 6509830173) (lf 9298185919634883772444) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 130851279847436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1925227) (lf 3490145)) (node (node (lf 89464347826477860678582308) (lf 8265096202707324796972) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 794697) (lf 7231916400593078714404) (lf 794697) (lf 794697)) (lf 8389599349) (lf 878296495806578716)))) (node (node (node (node (lf 1335429) (lf 1026927928028200990) (lf 1335429) (lf 1335429)) (node (lf 128654538801314) (lf 9371900854828492554298) (lf 128654538801314) (lf 128654538801314)) (lf 9003002017000365523092) (lf 2039929)) (node (node (lf 46732801155093) (lf 963877535526600768) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716797751741415444) (lf 129751902421006) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 9298167940976811344076) (lf 17249067261)) (node (node (lf 121506840682651) (lf 9297915703657241051164) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325179) (lf 122059079008326) (lf 17114325179) (lf 17114325179)) (lf 9003074083391570215076) (lf 3522875)) (node (node (lf 1008911880453079192) (lf 9371783745845017919518) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 876621) (lf 8707655914397899292686) (lf 876621) (lf 876621)) (lf 16980484301) (lf 3309935))) (node (node (node (lf 11074117765) (lf 1116999921246863400) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 8486511190180933402696) (lf 130304007577765) (lf 130304007577765)) (lf 16711868617) (lf 16980598971)) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 120956614574106) (lf 1515671) (lf 1515671)) (lf 140202699579551) (lf 3318163)) (node (node (lf 52228882915343) (lf 9371729701549977747484) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115288670369) (lf 140753461313646) (lf 106115288670369) (lf 106115288670369)) (lf 1044962122311188646) (lf 3293511)) (node (node (lf 125905692598437) (lf 7822257249148155150376) (lf 125905692598437) (lf 125905692598437)) (node (lf 893005) (lf 108861583835156) (lf 893005) (lf 893005)) (lf 16040960233) (lf 3391869))) (node (node (node (lf 3020136461) (lf 878307492130979886) (lf 3020136461) (lf 3020136461)) (node (lf 131403519221903) (lf 9372081013107238862932) (lf 131403519221903) (lf 131403519221903)) (lf 1117015867253129368) (lf 1153060609606975724)) (node (node (lf 10805780631) (lf 1035953271707844708) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 107763145932836) (lf 12416622761) (lf 12416622761)) (lf 17248821471) (lf 3326235)) (node (node (lf 8191210140077751713934) (lf 9371900838335818137628) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 90169349013516) (lf 1613893) (lf 1613893)) (lf 15638257893) (lf 3473751)) (node (node (lf 11745435815) (lf 9298167911833444024360) (lf 11745435815) (lf 11745435815)) (node (lf 778319) (lf 8117459189826991996954) (lf 778319) (lf 778319)) (lf 1007733) (lf 878300893584719896))) (node (node (node (lf 122893) (lf 1026927929504596020) (lf 122893) (lf 122893)) (node (lf 3288703017) (lf 107761535320076) (lf 3288703017) (lf 3288703017)) (lf 16846119067) (lf 1153061708313116862)) (node (node (lf 981886983818403986) (lf 7822131141761518780444) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362592315) (lf 1605700) (lf 4362592315) (lf 4362592315)) (lf 64328745918533) (lf 3375413)) (node (node (lf 53330676293657) (lf 9372062967922403770396) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007083520135) (lf 8707908114877520871436) (lf 127007083520135) (lf 127007083520135)) (lf 1941739) (lf 3539301)) (node (node (lf 10920940896786848227364) (lf 8486529189186280128556) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8043744303020015894674) (lf 9445777891021384646692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389566565) (lf 900827138327379996)))) (node (node (node (node (lf 1597575) (lf 1144021518340046878) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8486511182484352008250) (lf 1417261) (lf 1417261)) (lf 1540278906820018198) (lf 1693419988130267192)) (node (node (lf 99516339658901) (lf 1116999922857476160) (lf 99516339658901) (lf 99516339658901)) (node (lf 134152768102548) (lf 107762072190996) (lf 134152768102548) (lf 134152768102548)) (lf 9298154428528259072156) (lf 17249067233)) (node (node (lf 121506840682645) (lf 8264916049926136627228) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 140750776959046) (lf 1581121) (lf 1581121)) (lf 57731273482279) (lf 3440961)) (node (node (lf 1351843) (lf 9150539910550412492830) (lf 1351843) (lf 1351843)) (node (lf 1679555) (lf 8707745986390446866446) (lf 1679555) (lf 1679555)) (lf 9298226494919463764140) (lf 3539315))) (node (node (node (lf 13221798021) (lf 878300894926897196) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 9150611991234194735176) (lf 1433647) (lf 1433647)) (lf 16711950549) (lf 16846119099)) (node (node (lf 10671562903) (lf 1135023667417153620) (lf 10671562903) (lf 10671562903)) (node (lf 104465954029718) (lf 130852219371546) (lf 104465954029718) (lf 104465954029718)) (lf 9371954918370892693662) (lf 3178765)) (node (node (lf 88521357615247) (lf 9150422815860589019164) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194036617376) (lf 8117206980551277395980) (lf 869299194036617376) (lf 869299194036617376)) (lf 66527500755045) (lf 3293515)) (node (node (lf 125906229436549) (lf 9297996775047603634216) (lf 125906229436549) (lf 125906229436549)) (node (lf 5167947789) (lf 8191345242015231868948) (lf 5167947789) (lf 5167947789)) (lf 16040927409) (lf 3359103))) (node (node (node (lf 112161729912964) (lf 1008913530592428078) (lf 112161729912964) (lf 112161729912964)) (node (lf 16040583343) (lf 9150621013826612281444) (lf 16040583343) (lf 16040583343)) (lf 6241869851) (lf 1153060609204256988)) (node (node (lf 1269787) (lf 1117019164512288870) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 127554355527716) (lf 12953526425) (lf 12953526425)) (lf 1153045214564941984) (lf 3490079)) (node (node (lf 35736342749213) (lf 9371909845535072895004) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681115943859833552900) (lf 96766418878476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16712016101) (lf 3277149)) (node (node (lf 15503515811) (lf 9371972902526925963304) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 8560081971703559094304) (lf 7449862223) (lf 7449862223)) (lf 1666398940121808978) (lf 954870333587488792))) (node (node (node (lf 3288604685) (lf 1144021519816441908) (lf 3288604685) (lf 3288604685)) (node (lf 11879702701) (lf 127552744914956) (lf 11879702701) (lf 11879702701)) (lf 53332555767837) (lf 70927023841377)) (node (node (lf 51129505521691) (lf 9150296715071022415900) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341807) (lf 1900648) (lf 4228341807) (lf 4228341807)) (lf 128108474425541) (lf 3506485)) (node (node (lf 123705863954589) (lf 9150341752166807830558) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486430125394151096454) (lf 87970459942926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1925347) (lf 3457383)) (node (node (lf 128104984289445) (lf 8412616113201252728878) (lf 128104984289445) (lf 128104984289445)) (node (lf 12544308438262509879316) (lf 8781650074967428808752) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 7852564533) (lf 1116999920441557020)))) (node (node (node (node (lf 873787397950718084) (lf 878304193193394216) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 59926403915789) (lf 9150611983537613340730) (lf 59926403915789) (lf 59926403915789)) (lf 14967038151) (lf 1153058410180968632)) (node (node (lf 117110136348821) (lf 963880284506996808) (lf 117110136348821) (lf 117110136348821)) (node (lf 466983) (lf 129752305074196) (lf 466983) (lf 466983)) (lf 53332690001951) (lf 17249050849)) (node (node (lf 990879889489084564) (lf 9371720694350722990108) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705568816) (lf 130856648556636) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 13208337187768711561254) (lf 3547567)) (node (node (lf 1351717) (lf 9298185920734395400222) (lf 1351717) (lf 1351717)) (node (lf 1794255) (lf 8707908115977032499214) (lf 1794255) (lf 1794255)) (lf 13503516619794991923246) (lf 3424633))) (node (node (node (lf 11208351879) (lf 963877534184423468) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567662002214) (lf 9371981927318366765128) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16711950537) (lf 70926889492573)) (node (node (lf 14429708439) (lf 1117010368419266646) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 107762877497376) (lf 8120639541) (lf 8120639541)) (lf 70925010329693) (lf 3408153)) (node (node (lf 122606352326799) (lf 8412616103305648078876) (lf 122606352326799) (lf 122606352326799)) (node (lf 9445602264933327044768) (lf 8117234002149041668108) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 66527500754985) (lf 3244369)) (node (node (lf 8412526037914533249156) (lf 8412616109902717845544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832738501) (lf 8781695095570539806740) (lf 14832738501) (lf 14832738501)) (lf 17248919729) (lf 3506559))) (node (node (node (lf 3154370575) (lf 1135014320159031342) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715618958) (lf 9372063007504822370404) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14967087323) (lf 70927023595583)) (node (node (lf 85232590957988797898440714) (lf 1144050657881211000) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 107763951239216) (lf 16711622809) (lf 16711622809)) (lf 15504007331) (lf 3457321)) (node (node (lf 53330676293663) (lf 9298167905236374257692) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412670172895966150788) (lf 107761535320076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16712016073) (lf 3293535)) (node (node (lf 8486285992611741450374) (lf 8264979109117012951084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893165199) (lf 8117450185926272122912) (lf 13893165199) (lf 13893165199)) (lf 2056419) (lf 1116999920173121560))) (node (node (node (lf 1812111379) (lf 963877535123947578) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766697) (lf 87970459942926) (lf 106114751766697) (lf 106114751766697)) (lf 105180088500219139439820828) (lf 70927023611969)) (node (node (lf 18143888187405) (lf 6862945485923151052828) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341871) (lf 108864805060676) (lf 8523341871) (lf 8523341871)) (lf 128108474179749) (lf 3424567)) (node (node (lf 106113677893785) (lf 9297933719155262193694) (lf 106113677893785) (lf 106113677893785)) (node (lf 57729259987013) (lf 7231862345302922264590) (lf 57729259987013) (lf 57729259987013)) (lf 13429788191944845590604) (lf 3178861)) (node (node (lf 8560118009301034123428) (lf 8412616116499787612212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510330785941) (lf 9445777908613570691140) (lf 121510330785941) (lf 121510330785941)) (lf 16712114389) (lf 878296495940796446))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870333990141982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791341) (lf 8486457139288823463994) (lf 12550791341) (lf 12550791341)) (lf 16443416725) (lf 16443547861)) (node (node (lf 1220629) (lf 1144021520219095098) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 108861181181966) (lf 1482805) (lf 1482805)) (lf 139103322218701) (lf 14167680482238421467232)) (node (node (lf 10478164982626875817996) (lf 8412471988117571960860) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17114341567) (lf 130855037943876) (lf 17114341567) (lf 17114341567)) (lf 9003074085041039229092) (lf 3391803)) (node (node (lf 1008894837821505688) (lf 8264979101420431556638) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15638012103) (lf 8117360104038119899150) (lf 15638012103) (lf 15638012103)) (lf 16980484331) (lf 3211631))) (node (node (node (lf 4630683653) (lf 1008913530189774888) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 9150539933640156676168) (lf 15906218149) (lf 15906218149)) (lf 15101255881) (lf 17114833147)) (node (node (lf 7822230218758660702340) (lf 1135017070347386952) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1396149973103722518) (lf 1261594) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 123710025162911) (lf 17248821441)) (node (node (lf 18144022454295) (lf 8412499009715336232988) (lf 18144022454295) (lf 18144022454295)) (node (lf 106115691323553) (lf 129757942218856) (lf 106115691323553) (lf 106115691323553)) (lf 128108608413863) (lf 3293509)) (node (node (lf 99517413499043) (lf 9150359772062875484200) (lf 99517413499043) (lf 99517413499043)) (node (lf 1053962173398220994) (lf 7305631310497920057364) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 16040714415) (lf 3187075))) (node (node (node (lf 106507) (lf 1135014320024813612) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 9150593983432754987092) (lf 16040468655) (lf 16040468655)) (lf 1008923978503880856) (lf 141304224719085)) (node (node (lf 1261038684137005078) (lf 1117015865977405536) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8120639529) (lf 130852622024736) (lf 8120639529) (lf 8120639529)) (lf 70925010313249) (lf 3162395)) (node (node (lf 8191210140627843104918) (lf 8412670146501176623132) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630403) (lf 7305631306099873546252) (lf 1630403) (lf 1630403)) (lf 66527500509225) (lf 3359063)) (node (node (lf 6912548903) (lf 8265096200508301541416) (lf 6912548903) (lf 6912548903)) (node (lf 15906480269) (lf 120956614574106) (lf 15906480269) (lf 15906480269)) (lf 140753462198448) (lf 878294296514854936))) (node (node (node (lf 927837191354310790) (lf 954870335466537012) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35737416622121) (lf 90169349013516) (lf 35737416622121) (lf 35737416622121)) (lf 16846151899) (lf 1153061709118554334)) (node (node (lf 837756402579759250) (lf 6420178592157042720796) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1414197357364863002) (lf 129754184122416) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 59930430971973) (lf 3440943)) (node (node (lf 53330676293661) (lf 9371972895929856196636) (lf 53330676293661) (lf 53330676293661)) (node (lf 113812943986823) (lf 8560172032700990390284) (lf 113812943986823) (lf 113812943986823)) (lf 7449976939) (lf 3514795)) (node (node (lf 10920940892388331929636) (lf 8265105209906579554348) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1513262256589733960) (lf 7305703376888051138596) (lf 1513262256589733960) (lf 1513262256589733960)) (lf 8121131109) (lf 878297595318222876)))) (node (node (node (node (lf 1597573) (lf 1035935127282958366) (lf 1597573) (lf 1597573)) (node (lf 128655344124076) (lf 8265105217603160948794) (lf 128655344124076) (lf 128655344124076)) (lf 1761367) (lf 1693423836756607080)) (node (node (lf 46732801187861) (lf 1008913531800387648) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 140747018862606) (lf 134702322458773) (lf 134702322458773)) (lf 8265136760400524181660) (lf 141304359002337)) (node (node (lf 86322065875085) (lf 9371702679952213475356) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819226783) (lf 127556637229126) (lf 12819226783) (lf 12819226783)) (lf 9003074085041038983332) (lf 3350935)) (node (node (lf 1008911880453062808) (lf 9298059819944828796958) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 876623) (lf 107761669537806) (lf 876623) (lf 876623)) (lf 16980484269) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1135014319756378152) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 9150593976835685220424) (lf 130304007577741) (lf 130304007577741)) (lf 14430052505) (lf 17114816747)) (node (node (lf 2080579607) (lf 1026937276360065108) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 122056126218266) (lf 1564839) (lf 1564839)) (lf 9371954918371161194702) (lf 3514795)) (node (node (lf 86441664369572614550798358) (lf 7822257242551085383708) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197695665) (lf 5460875833932270125068) (lf 141300197695665) (lf 141300197695665)) (lf 1071984270166769830) (lf 3162443)) (node (node (lf 125906229469349) (lf 8264979106917989695528) (lf 125906229469349) (lf 125906229469349)) (node (lf 630797) (lf 120956211920916) (lf 630797) (lf 630797)) (lf 17248936173) (lf 3416479))) (node (node (node (lf 81000834017453136196747268) (lf 900827139535339566) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745419407) (lf 9298185957018279116896) (lf 11745419407) (lf 11745419407)) (lf 1117015867118911640) (lf 1153060609606975708)) (node (node (lf 10805780629) (lf 1117018065000661092) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 108862657576996) (lf 12416622745) (lf 12416622745)) (lf 15101321377) (lf 3490077)) (node (node (lf 1318945) (lf 8265105201110486532124) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 7231862344203410636812) (lf 55531042054213) (lf 55531042054213)) (lf 16712016103) (lf 3490135)) (node (node (lf 11342766215) (lf 8486529186987256873000) (lf 11342766215) (lf 11342766215)) (node (lf 909391) (lf 6493992592248802672672) (lf 909391) (lf 909391)) (lf 958563) (lf 878304192119652376))) (node (node (node (lf 3288604687) (lf 1035935128759353396) (lf 3288604687) (lf 3288604687)) (node (lf 4362477613) (lf 108861046964236) (lf 4362477613) (lf 4362477613)) (lf 1810525) (lf 1148555359906676926)) (node (node (lf 981886983952621714) (lf 7895918118056491204636) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592303) (lf 1622086) (lf 4362592303) (lf 4362592303)) (lf 59930162274341) (lf 3391797)) (node (node (lf 6510092321) (lf 9372080982320913285148) (lf 6510092321) (lf 6510092321)) (node (lf 127008023044231) (lf 5903624714399380570126) (lf 127008023044231) (lf 127008023044231)) (lf 16040943843) (lf 3359079)) (node (node (lf 97318121824421) (lf 9150611975841031946284) (lf 97318121824421) (lf 97318121824421)) (node (lf 1744981) (lf 129754184122416) (lf 1744981) (lf 1744981)) (lf 8389566549) (lf 954870333855924252)))) (node (node (node (node (lf 1335443) (lf 878296496611885096) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 9150593969139103825978) (lf 26941055082509) (lf 26941055082509)) (lf 1540282755446259734) (lf 1693423836756508728)) (node (node (lf 117108525703317) (lf 1135014321366990912) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098979476296204436) (lf 108861583835156) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 9298167940976408625308) (lf 17249067201)) (node (node (lf 121506840682637) (lf 8486276978811053899804) (lf 121506840682637) (lf 121506840682637)) (node (lf 70922862583857) (lf 122060555403356) (lf 70922862583857) (lf 70922862583857)) (lf 61029942616135) (lf 3473729)) (node (node (lf 15235063971) (lf 9298113863140357341214) (lf 15235063971) (lf 15235063971)) (node (lf 1794253) (lf 8191345238716696985614) (lf 1794253) (lf 1794253)) (lf 1957999) (lf 3252619))) (node (node (node (lf 1105927) (lf 878307491996762156) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 9371972920119112007752) (lf 26941189316623) (lf 26941189316623)) (lf 15101239449) (lf 9372081034554964132026)) (node (node (lf 10268893319) (lf 1144030866671910996) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 90170691190816) (lf 4362543157) (lf 4362543157)) (lf 9371950412022486253726) (lf 3293453)) (node (node (lf 122606352326811) (lf 9297996768450533867548) (lf 122606352326811) (lf 122606352326811)) (node (lf 1153027620231119024) (lf 8707502790911056789516) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 57731273498697) (lf 3342667)) (node (node (lf 6641602578041397330052) (lf 9371783751342576058408) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7315628109) (lf 8560280123490093989908) (lf 7315628109) (lf 7315628109)) (lf 17248936113) (lf 3383707))) (node (node (node (lf 112161730035853) (lf 1026927929101942830) (lf 112161730035853) (lf 112161730035853)) (node (lf 16040452239) (lf 9298194966416557129828) (lf 16040452239) (lf 16040452239)) (lf 6376087635) (lf 2089087)) (node (node (lf 32437673631771) (lf 1135033563021803622) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 130852890460196) (lf 16711688377) (lf 16711688377)) (lf 6913040483) (lf 3375401)) (node (node (lf 35736342749209) (lf 8412724189696705167388) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670172896167502018) (lf 7231916387398939181068) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241481) (lf 3342685)) (node (node (lf 11745419399) (lf 9150620980841263448104) (lf 11745419399) (lf 11745419399)) (node (lf 7449731087) (lf 120957017227296) (lf 7449731087) (lf 7449731087)) (lf 2056437) (lf 963877532842246168))) (node (node (node (lf 270349) (lf 878307492936286266) (lf 270349) (lf 270349)) (node (lf 106114751783081) (lf 129751768203276) (lf 106114751783081) (lf 106114751783081)) (lf 68725987057693) (lf 70927023841345)) (node (node (lf 15944730714125) (lf 9297870667660967264284) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 1933420) (lf 4228341791) (lf 4228341791)) (lf 125909316706469) (lf 3522869)) (node (node (lf 106113677910169) (lf 9297915704756752678942) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486466157489704943750) (lf 8117288046444081840142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056427) (lf 3539303)) (node (node (lf 128105521160357) (lf 9150485876150976970798) (lf 128105521160357) (lf 128105521160357)) (node (lf 12544308438262509764628) (lf 108864805060676) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 7852433461) (lf 1135014318951071772)))) (node (node (node (node (lf 1409392645) (lf 878307491728326696) (lf 1409392645) (lf 1409392645)) (node (lf 11879686309) (lf 9298276008120105762874) (lf 11879686309) (lf 11879686309)) (lf 999917328870719638) (lf 2056315)) (node (node (lf 117110136283269) (lf 1008916280780783688) (lf 117110136283269) (lf 117110136283269)) (node (lf 466967) (lf 130851816718356) (lf 466967) (lf 466967)) (lf 69825498701855) (lf 17249050817)) (node (node (lf 990879889489084556) (lf 6862972507520915324956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705568800) (lf 140752253354076) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13208364209916567142438) (lf 3178821)) (node (node (lf 29140078370853) (lf 9298275992726942973982) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925327) (lf 84672327663636) (lf 1925327) (lf 1925327)) (lf 13503584176538449985582) (lf 3449251))) (node (node (node (lf 13355835527) (lf 1008913530458210348) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567662002190) (lf 9298276015816687157320) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 15101141145) (lf 14020102025499227619436)) (node (node (lf 10330428900450345598996) (lf 1135024766928781398) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 108862389141536) (lf 4362543145) (lf 4362543145)) (lf 8657838175) (lf 3424537)) (node (node (lf 122606218076303) (lf 8486403079600620503068) (lf 122606218076303) (lf 122606218076303)) (node (lf 1153027619828400288) (lf 8559955859918876213260) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 57731273269289) (lf 3293521)) (node (node (lf 8412526040113556504708) (lf 8486403086197690269736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906480325) (lf 87971265249306) (lf 15906480325) (lf 15906480325)) (lf 17248886961) (lf 3539327))) (node (node (node (lf 95668115988614) (lf 1144021519413788718) (lf 95668115988614) (lf 95668115988614)) (node (lf 1450033) (lf 78074720927756) (lf 1450033) (lf 1450033)) (lf 14832853203) (lf 14093889002893577404478)) (node (node (lf 85232590957989897410068490) (lf 1144052856904466556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9150449853405299277976) (lf 108863462883376) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8634112179769926238370) (lf 3506473)) (node (node (lf 35736342732825) (lf 9371954881531346681884) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 108861046964236) (lf 1630279) (lf 1630279)) (lf 16712016041) (lf 3318163)) (node (node (lf 1384489) (lf 8412616112101741101100) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 8117459193125526880288) (lf 16040845519) (lf 16040845519)) (lf 2056403) (lf 1135014318682636312))) (node (node (node (lf 10403094675) (lf 1008913531397734458) (lf 10403094675) (lf 10403094675)) (node (lf 11879686313) (lf 90169483231246) (lf 11879686313) (lf 11879686313)) (lf 105181121517887267174711324) (lf 70926889590881)) (node (node (lf 51129505521685) (lf 7379454319987958022172) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341855) (lf 120959433146436) (lf 8523341855) (lf 8523341855)) (lf 134706081079493) (lf 3473719)) (node (node (lf 123705863938201) (lf 9371720695450234617886) (lf 123705863938201) (lf 123705863938201)) (node (lf 7047028807) (lf 8191093037137563779086) (lf 7047028807) (lf 7047028807)) (lf 13429788191944845590572) (lf 3195245)) (node (node (lf 1044931881915957412) (lf 9371846808334429126708) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14832804037) (lf 8781650087062056714310) (lf 14832804037) (lf 14832804037)) (lf 16712114357) (lf 878297595452440606))))) (node (node (node (node (node (lf 1106053) (lf 963877533244899358) (lf 1106053) (lf 1106053)) (node (lf 15772016813) (lf 9150539925943575281722) (lf 15772016813) (lf 15772016813)) (lf 134705007206597) (lf 16443547829)) (node (node (lf 29139004497941) (lf 900827140743299136) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387172460663054372) (lf 120955809267726) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 139103322218653) (lf 14167680482238421270592)) (node (node (lf 88521223397525) (lf 8486258964412544385052) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 140750642741316) (lf 12819325103) (lf 12819325103)) (lf 8707908163813707907236) (lf 3440955)) (node (node (lf 8265006124671624773784) (lf 9150422816960100646942) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15638012101) (lf 8191147080333092323342) (lf 15638012101) (lf 15638012101)) (lf 16980484325) (lf 3260783))) (node (node (node (lf 4630814725) (lf 1026927928699289640) (lf 4630814725) (lf 4630814725)) (node (lf 15906218125) (lf 9371900862525073948744) (lf 15906218125) (lf 15906218125)) (lf 16711950551) (lf 16980599019)) (node (node (lf 7822230220957683957892) (lf 1144024269602144328) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564857) (lf 107762474844186) (lf 1564857) (lf 1564857)) (lf 140202833862815) (lf 9482770506747171569856)) (node (node (lf 52229017165847) (lf 9150368772665060474908) (lf 52229017165847) (lf 52229017165847)) (node (lf 141300197744817) (lf 130857453863016) (lf 141300197744817) (lf 141300197744817)) (lf 1071984270166999238) (lf 3211591)) (node (node (lf 125906229436579) (lf 7379481348182792060968) (lf 125906229436579) (lf 125906229436579)) (node (lf 630853) (lf 8560009907512451268628) (lf 630853) (lf 630853)) (lf 140203773452463) (lf 3219847))) (node (node (node (lf 122891) (lf 1144021519279570988) (lf 122891) (lf 122891)) (node (lf 97318524477583) (lf 9298167936022699835476) (lf 97318524477583) (lf 97318524477583)) (lf 1117015867253227672) (lf 141304224719069)) (node (node (lf 1261038684137005076) (lf 1135030264486920288) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8120639513) (lf 140748226822176) (lf 8120639513) (lf 8120639513)) (lf 8657838113) (lf 3195163)) (node (node (lf 8191210140627843104910) (lf 9150539909450900865052) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1728707) (lf 8117288045344570212364) (lf 1728707) (lf 1728707)) (lf 13282128667113555558440) (lf 3408215)) (node (node (lf 6912598055) (lf 8486511172588747358248) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 127553684439066) (lf 1695823) (lf 1695823)) (lf 140753462165680) (lf 878296495538143256))) (node (node (node (lf 2214715405) (lf 963877534721294388) (lf 2214715405) (lf 2214715405)) (node (lf 3288719401) (lf 96766418878476) (lf 3288719401) (lf 3288719401)) (lf 14967070875) (lf 1153061709118554302)) (node (node (lf 981871590655615122) (lf 6862900449926877265948) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 137451705688218) (lf 130853695766576) (lf 137451705688218) (lf 137451705688218)) (lf 59930430971941) (lf 3457327)) (node (node (lf 4362346521) (lf 9150620974244193681436) (lf 4362346521) (lf 4362346521)) (node (lf 127008023060679) (lf 8117459182130410602508) (lf 127008023060679) (lf 127008023060679)) (lf 8255299691) (lf 3391845)) (node (node (lf 10920940896786378440740) (lf 9371909854331165917228) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5839167571) (lf 129753378816036) (lf 5839167571) (lf 5839167571)) (lf 8121131093) (lf 878300893853155356)))) (node (node (node (node (lf 1204359) (lf 1116999920575774750) (lf 1204359) (lf 1204359)) (node (lf 128655344107682) (lf 9371909862027747311674) (lf 128655344107682) (lf 128655344107682)) (lf 1540282755446358086) (lf 13872528070710125199416)) (node (node (lf 99516071190675) (lf 1026927930309902400) (lf 99516071190675) (lf 99516071190675)) (node (lf 101167217803412) (lf 90169885884436) (lf 101167217803412) (lf 101167217803412)) (lf 9298167940976811344028) (lf 141304359002305)) (node (node (lf 121506572230805) (lf 6862963500321660567580) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325167) (lf 129755660517446) (lf 17114325167) (lf 17114325167)) (lf 1892455) (lf 3375425)) (node (node (lf 1335331) (lf 9371846796239801221150) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855844362) (lf 8191237152325639897102) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 15906480301) (lf 3359091))) (node (node (node (lf 11074183301) (lf 1144021519011135528) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 9371954905720602493000) (lf 130303739076749) (lf 130303739076749)) (lf 16711868569) (lf 17114816731)) (node (node (lf 5838675991) (lf 1035944475614822484) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 127553684439066) (lf 1564823) (lf 1564823)) (lf 9371954918371161194654) (lf 3547567)) (node (node (lf 86441664369572614550798350) (lf 8264979100320919928860) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 141300197695649) (lf 78074720927756) (lf 141300197695649) (lf 141300197695649)) (lf 1071983720075411622) (lf 3195211)) (node (node (lf 99517413499013) (lf 8412553059507934543912) (lf 99517413499013) (lf 99517413499013)) (node (lf 6241755205) (lf 127553281785876) (lf 6241755205) (lf 6241755205)) (lf 16040960177) (lf 3441021))) (node (node (node (lf 94568470126724) (lf 954870335063883822) (lf 94568470126724) (lf 94568470126724)) (node (lf 16040452263) (lf 9150621011627589025888) (lf 16040452263) (lf 16040452263)) (lf 1794139) (lf 1153060609606910172)) (node (node (lf 12416458905) (lf 1135032463510175844) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 120957285662756) (lf 16711622837) (lf 16711622837)) (lf 15101304993) (lf 3359007)) (node (node (lf 18144022470681) (lf 8412679153700431380508) (lf 18144022470681) (lf 18144022470681)) (node (lf 97926090784102505085681668) (lf 8560027917512914272268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638257865) (lf 3539287)) (node (node (lf 15503532199) (lf 9150611973642008690728) (lf 15503532199) (lf 15503532199)) (node (lf 6375989319) (lf 90170691190816) (lf 6375989319) (lf 6375989319)) (lf 1007699) (lf 878307490654584856))) (node (node (node (lf 270351) (lf 1116999922052169780) (lf 270351) (lf 270351)) (node (lf 4362477609) (lf 120955675049996) (lf 4362477609) (lf 4362477609)) (lf 51133398294557) (lf 2105473)) (node (node (lf 1286173) (lf 8264852999531353325596) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 1802332) (lf 4362592287) (lf 4362592287)) (lf 107598678076773038304280612) (lf 3424565)) (node (node (lf 88521357631641) (lf 6862945487022662680606) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486466157489772093634) (lf 81373390077966) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16846282987) (lf 3408231)) (node (node (lf 128104984289447) (lf 8264979110216524578862) (lf 128104984289447) (lf 128104984289447)) (node (lf 51132995510293) (lf 7305793455477668479024) (lf 51132995510293) (lf 51132995510293)) (lf 8389566517) (lf 1008913529384468508)))) (node (node (node (node (lf 1597587) (lf 878297596123529256) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 9298167921729048674362) (lf 59926672416805) (lf 59926672416805)) (lf 14967038163) (lf 17249018089)) (node (node (lf 99516071190661) (lf 1144021520621748288) (lf 99516071190661) (lf 99516071190661)) (node (lf 134152566636692) (lf 120956211920916) (lf 134152566636692) (lf 134152566636692)) (lf 1826911) (lf 17249050873)) (node (node (lf 121506572181645) (lf 9150359765465805717532) (lf 121506572181645) (lf 121506572181645)) (node (lf 70922862469153) (lf 127558113624156) (lf 70922862469153) (lf 70922862469153)) (lf 13208364209916567371846) (lf 3506497)) (node (node (lf 1368227) (lf 9298122870339612098590) (lf 1368227) (lf 1368227)) (node (lf 1925325) (lf 9445723835731228196878) (lf 1925325) (lf 1925325)) (lf 69826438291503) (lf 3375481))) (node (node (node (lf 4764852231) (lf 900827139401121836) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 9150620998433449492552) (lf 61026184060967) (lf 61026184060967)) (lf 16711852233) (lf 2072701)) (node (node (lf 14429659287) (lf 1008923977362178134) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 96767761055776) (lf 3825639465) (lf 3825639465)) (lf 1843297) (lf 3326221)) (node (node (lf 88521357582479) (lf 9371783744745506291740) (lf 88521357582479) (lf 88521357582479)) (node (lf 1153027620231119008) (lf 5903624713299868942348) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 57731273498665) (lf 3178833)) (node (node (lf 8412526040113757855906) (lf 7822320299542938452008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6241755149) (lf 8560289130689348747284) (lf 6241755149) (lf 6241755149)) (lf 17248919785) (lf 3408255))) (node (node (node (lf 918828892453707908) (lf 1035935128356700206) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131403384938639) (lf 9371981942711529554020) (lf 131403384938639) (lf 131403384938639)) (lf 8255168603) (lf 70927023726687)) (node (node (lf 85232590831888008332066826) (lf 1144040762276560998) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416524441) (lf 140748495257636) (lf 12416524441) (lf 12416524441)) (lf 15504023779) (lf 3408169)) (node (node (lf 4362346527) (lf 8486511165991677591580) (lf 4362346527) (lf 4362346527)) (node (lf 7822338331541218279556) (lf 8117360102938608271372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241449) (lf 3211615)) (node (node (lf 15503581351) (lf 9298194933431208296488) (lf 15503581351) (lf 15503581351)) (node (lf 14966972615) (lf 122056528871456) (lf 14966972615) (lf 14966972615)) (lf 2007267) (lf 1008913529116033048))) (node (node (node (lf 401421) (lf 900827140340645946) (lf 401421) (lf 401421)) (node (lf 11879702697) (lf 130851279847436) (lf 11879702697) (lf 11879702697)) (lf 68725718556701) (lf 70927023808609)) (node (node (lf 51129237069845) (lf 9371657643955939688476) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341883) (lf 1949806) (lf 8523341883) (lf 8523341883)) (lf 130307766132901) (lf 3359031)) (node (node (lf 123705863954585) (lf 7895981169550786134046) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 8560009904213916385294) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 3309929)) (node (node (lf 128105521225897) (lf 9371846805035894243374) (lf 128105521225897) (lf 128105521225897)) (node (lf 14295916741) (lf 129755526299716) (lf 14295916741) (lf 14295916741)) (lf 16980582645) (lf 1144021518205829148)))) (node (node (node (node (lf 2483134469) (lf 900827139132686376) (lf 2483134469) (lf 2483134469)) (node (lf 11879686285) (lf 9372062984415078187066) (lf 11879686285) (lf 11879686285)) (lf 15101255893) (lf 8523849851)) (node (node (lf 6641530511650192507012) (lf 1026930679290298440) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516135) (lf 87971265249306) (lf 516135) (lf 516135)) (lf 69825364418591) (lf 141304224555201)) (node (node (lf 990878240020267148) (lf 7822203199355556839452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705503264) (lf 127558247841886) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 131407277777123) (lf 3195205)) (node (node (lf 55528357437477) (lf 9372080983420424912926) (lf 55528357437477) (lf 55528357437477)) (node (lf 1794243) (lf 7305604288900155785236) (lf 1794243) (lf 1794243)) (lf 17114718439) (lf 3473785))) (node (node (node (lf 13355901063) (lf 1026927928967725100) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 9372062992111659581512) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16711950489) (lf 14020102025499227619420)) (node (node (lf 1261025489527685140) (lf 1144031966183538774) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362543129) (lf 120957017227296) (lf 4362543129) (lf 4362543129)) (lf 6510338081) (lf 3473689)) (node (node (lf 122606218043535) (lf 9150485866255372320796) (lf 122606218043535) (lf 122606218043535)) (node (lf 565315) (lf 84671790792716) (lf 565315) (lf 565315)) (lf 66527500738633) (lf 3391829)) (node (node (lf 8412526040113757855876) (lf 9150485872852442087464) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13758931085) (lf 7231844337501482516506) (lf 13758931085) (lf 13758931085)) (lf 140753462198504) (lf 3309953))) (node (node (node (lf 113260302033030) (lf 878304193998700596) (lf 113260302033030) (lf 113260302033030)) (node (lf 26941189365801) (lf 81373255860236) (lf 26941189365801) (lf 26941189365801)) (lf 16846135515) (lf 14093889002893577273406)) (node (node (lf 102815008792731) (lf 9150395792063801491480) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 120958090969136) (lf 1531963) (lf 1531963)) (lf 1876069) (lf 3522857)) (node (node (lf 53328528777241) (lf 8486529180390187106332) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 120955675049996) (lf 56630687899719) (lf 56630687899719)) (lf 15638012073) (lf 3375457)) (node (node (lf 57727649128485) (lf 8486403088396713525292) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972559) (lf 8560280130087163756576) (lf 14966972559) (lf 14966972559)) (lf 137455329886418) (lf 1144021517937393688))) (node (node (node (lf 14161191059) (lf 1035935129162006586) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 96766553096206) (lf 12953460909) (lf 12953460909)) (lf 139103053766869) (lf 70926889590849)) (node (node (lf 51129505521677) (lf 7822176177757792567324) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575611) (lf 122058944790596) (lf 12953575611) (lf 12953575611)) (lf 130307497435301) (lf 3506487)) (node (node (lf 123708011454621) (lf 7379535385880762466334) (lf 123708011454621) (lf 123708011454621)) (node (lf 7047028805) (lf 8560027918612425900046) (lf 7047028805) (lf 7047028805)) (lf 13429720636300764741676) (lf 3244397)) (node (node (lf 1044936279962468516) (lf 9371846811632964010042) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16443482325) (lf 8707908146763358076998) (lf 16443482325) (lf 16443482325)) (lf 16980549861) (lf 878304192522305566))))) (node (node (node (node (node (lf 1204357) (lf 1008913529518686238) (lf 1204357) (lf 1204357)) (node (lf 102266259734690) (lf 9298113878533520130106) (lf 102266259734690) (lf 102266259734690)) (lf 121510330671253) (lf 16443416757)) (node (node (lf 46731190542357) (lf 954870336271843392) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387172460663054356) (lf 127552879132686) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 139103053717661) (lf 141304359002361)) (node (node (lf 88521223397517) (lf 9150341751067296202780) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 120959567364166) (lf 12819325087) (lf 12819325087)) (lf 9003056068993060733092) (lf 3506491)) (node (node (lf 1008911880453079196) (lf 9297996769550045495326) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127556839325892) (lf 8560081961807954444302) (lf 127556839325892) (lf 127556839325892)) (lf 15906676909) (lf 3285391))) (node (node (node (lf 10000375941) (lf 1035935127954047016) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 9371909869724328706120) (lf 97318390243469) (lf 97318390243469)) (lf 15101255833) (lf 16980599003)) (node (node (lf 7822230220957885309060) (lf 963886881576763476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515687) (lf 108861986488346) (lf 1515687) (lf 1515687)) (lf 140202699612319) (lf 3195139)) (node (node (lf 52228882915351) (lf 9297942725255005323292) (lf 52228882915351) (lf 52228882915351)) (node (lf 141300197744801) (lf 130857722298476) (lf 141300197744801) (lf 141300197744801)) (lf 1071984270166999206) (lf 3227975)) (node (node (lf 99517413531813) (lf 8412499016312405999656) (lf 99517413531813) (lf 99517413531813)) (node (lf 761933) (lf 8117360107336654782484) (lf 761933) (lf 761933)) (lf 9372022478413690945710) (lf 3375485))) (node (node (node (lf 221195) (lf 878300895061114926) (lf 221195) (lf 221195)) (node (lf 105015240155279) (lf 9298185950421209350228) (lf 105015240155279) (lf 105015240155279)) (lf 1117010369560772760) (lf 139104664527069)) (node (node (lf 88520954929301) (lf 1144037463741677664) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526453) (lf 1343524) (lf 12953526453) (lf 12953526453)) (lf 12987084341976450695200) (lf 3277083)) (node (node (lf 8191210140627843072142) (lf 9298113862040845713436) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1859779) (lf 8560009903114404757516) (lf 1859779) (lf 1859779)) (lf 13282196222757233557544) (lf 3424599)) (node (node (lf 11342766243) (lf 9150593959243499175976) (lf 11342766243) (lf 11342766243)) (node (lf 647239) (lf 8117450182627737239578) (lf 647239) (lf 647239)) (lf 140753327947952) (lf 878297595049787416))) (node (node (node (lf 3288457229) (lf 1008913530995081268) (lf 3288457229) (lf 3288457229)) (node (lf 4362477615) (lf 1146892) (lf 4362477615) (lf 4362477615)) (lf 14698569883) (lf 1153061709118423230)) (node (node (lf 981886983952629915) (lf 7379409283991684235292) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564735) (lf 140749300564016) (lf 1564735) (lf 1564735)) (lf 57731139018789) (lf 3506479)) (node (node (lf 6509830169) (lf 9298275991627431346204) (lf 6509830169) (lf 6509830169)) (node (lf 118210990497927) (lf 8560280119092047478796) (lf 118210990497927) (lf 118210990497927)) (lf 16040960235) (lf 3457381)) (node (node (lf 10920940896786848227366) (lf 9371954890327439704108) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14430150867) (lf 8781695104366632828964) (lf 14430150867) (lf 14430150867)) (lf 8121131061) (lf 878307490923020316)))) (node (node (node (node (lf 1335431) (lf 1135014319085289502) (lf 1335431) (lf 1335431)) (node (lf 128655344124066) (lf 8412724206189379584058) (lf 128655344124066) (lf 128655344124066)) (lf 1540282755446358038) (lf 1693423836756607032)) (node (node (lf 117110136283283) (lf 1035935129564659776) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152768102564) (lf 1212436) (lf 134152768102564) (lf 134152768102564)) (lf 9298167940976811278492) (lf 17249067257)) (node (node (lf 88521223348365) (lf 7822194192156302082076) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325151) (lf 130855172161606) (lf 17114325151) (lf 17114325151)) (lf 61029942616163) (lf 3408193)) (node (node (lf 11208532131) (lf 8265096195010743402526) (lf 11208532131) (lf 11208532131)) (node (lf 1695949) (lf 8560172033800502018062) (lf 1695949) (lf 1695949)) (lf 139104127590573) (lf 3391859))) (node (node (node (lf 13221666949) (lf 878297596391964716) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 8486529204579442917448) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101239497) (lf 17114816699)) (node (node (lf 5838725143) (lf 1117009268907638868) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 129752707727386) (lf 1368215) (lf 1368215)) (lf 9371954918371161129118) (lf 3383707)) (node (node (lf 86441664369572614550765582) (lf 8412553052910864777244) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 141300197630113) (lf 7231763265011608305676) (lf 141300197630113) (lf 141300197630113)) (lf 1908841) (lf 3260747)) (node (node (lf 125906229502117) (lf 9150422822457658785832) (lf 125906229502117) (lf 125906229502117)) (node (lf 7315497029) (lf 8560181044298291658772) (lf 7315497029) (lf 7315497029)) (lf 17248936169) (lf 3539325))) (node (node (node (lf 112160656171140) (lf 963877534318641198) (lf 112160656171140) (lf 112160656171140)) (node (lf 12819226767) (lf 9298276029010826690656) (lf 12819226767) (lf 12819226767)) (lf 6376104027) (lf 1139548161054703836)) (node (node (lf 828750302635278484) (lf 1144039662764933220) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526441) (lf 122056797306916) (lf 12953526441) (lf 12953526441)) (lf 17248821409) (lf 3473695)) (node (node (lf 2214846493) (lf 9150548916650155622428) (lf 2214846493) (lf 2214846493)) (node (lf 97926681079912863791333380) (lf 8707601870102859120652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257833) (lf 3195229)) (node (node (lf 11745419427) (lf 9298185926231953539112) (lf 11745419427) (lf 11745419427)) (node (lf 7449731143) (lf 8117360113933724549152) (lf 7449731143) (lf 7449731143)) (lf 811091) (lf 900827138058944536))) (node (node (node (lf 401423) (lf 1135014320561684532) (lf 401423) (lf 401423)) (node (lf 106114751783085) (lf 122055186694156) (lf 106114751783085) (lf 106114751783085)) (lf 68725987057749) (lf 70927023841401)) (node (node (lf 18143888236557) (lf 8412426952121298173980) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523358271) (lf 1818718) (lf 8523358271) (lf 8523358271)) (lf 107598678058756990325784612) (lf 3473717)) (node (node (lf 106113677910173) (lf 7822176178857304195102) (lf 106113677910173) (lf 106113677910173)) (node (lf 7896134315035445444742) (lf 84671925010446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1958123) (lf 3424615)) (node (node (lf 101716705222821) (lf 9150422825756193669166) (lf 101716705222821) (lf 101716705222821)) (node (lf 12544308438262509879364) (lf 8707755012281399296048) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7852564565) (lf 1026927927893983260)))) (node (node (node (node (lf 1597603) (lf 878300894658461736) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 9371954898024021098554) (lf 59926672416781) (lf 59926672416781)) (lf 14430134471) (lf 16712016057)) (node (node (lf 117110136316053) (lf 954873085252239432) (lf 117110136316053) (lf 117110136316053)) (node (lf 516153) (lf 127553281785876) (lf 516153) (lf 516153)) (lf 69825498701911) (lf 141304224751809)) (node (node (lf 720662262378037388) (lf 9297933718055750565916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806208975238511067168) (lf 129757136912476) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 13208364209916567371814) (lf 3522881)) (node (node (lf 1859747) (lf 9298167906335885885470) (lf 1859747) (lf 1859747)) (node (lf 1695939) (lf 8707863079980758712334) (lf 1695939) (lf 1695939)) (lf 13503584176538450182222) (lf 3408249))) (node (node (node (lf 10134610055) (lf 954870334929666092) (lf 10134610055) (lf 10134610055)) (node (lf 11142112670088899641358) (lf 9298194951023394340936) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 16711852185) (lf 70926889558109)) (node (node (lf 10671546515) (lf 1026938375871692886) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 1310752) (lf 3825639449) (lf 3825639449)) (lf 6510338141) (lf 3375385)) (node (node (lf 105014166282383) (lf 8265042150715703230492) (lf 105014166282383) (lf 105014166282383)) (node (lf 1153027620231053472) (lf 81373255860236) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 66527500755017) (lf 3211601)) (node (node (lf 8412490009117514285188) (lf 8265042157312772997160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7315496973) (lf 8707908119275567382548) (lf 7315496973) (lf 7315496973)) (lf 15906709681) (lf 3441023))) (node (node (node (lf 1171471) (lf 1116999921649516590) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 9298276031209849946212) (lf 131404458745999) (lf 131404458745999)) (lf 6376087579) (lf 70927023726655)) (node (node (lf 85232590957989897477251082) (lf 1135043458626453624) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622825) (lf 1441840) (lf 16711622825) (lf 16711622825)) (lf 15772459235) (lf 3424553)) (node (node (lf 6509830175) (lf 9150593952646429409308) (lf 6509830175) (lf 6509830175)) (node (lf 8412634141899923931268) (lf 8707655913298387664908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835899561) (lf 3277151)) (node (node (lf 15503515783) (lf 9371981909726180720680) (lf 15503515783) (lf 15503515783)) (node (lf 16040714439) (lf 127554087092256) (lf 16040714439) (lf 16040714439)) (lf 2007251) (lf 1026927927625547800))) (node (node (node (lf 401441) (lf 954870335869190202) (lf 401441) (lf 401441)) (node (lf 12953460911) (lf 140746884644876) (lf 12953460911) (lf 12953460911)) (lf 105181121531399715726983244) (lf 70927023808577)) (node (node (lf 51129237069837) (lf 6420223628153316507676) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 2097280) (lf 4228243487) (lf 4228243487)) (lf 134705812644037) (lf 3408183)) (node (node (lf 123708011454623) (lf 8264916051025648255006) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899528773) (lf 6493992582353198022670) (lf 4899528773) (lf 4899528773)) (lf 68726792429613) (lf 3342697)) (node (node (lf 828759099802173604) (lf 9150611976940543574062) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14295916693) (lf 8707908145663846449220) (lf 14295916693) (lf 14295916693)) (lf 16712114405) (lf 878294296917508126)))) (node (node (node (node (lf 4630618117) (lf 954870334661230632) (lf 4630618117) (lf 4630618117)) (node (lf 15906250925) (lf 8412616123096857378880) (lf 15906250925) (lf 15906250925)) (lf 16711868629) (lf 8389615675)) (node (node (lf 7822122132367603810436) (lf 1035937878545055816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516119) (lf 90170288537626) (lf 516119) (lf 516119)) (lf 105784551419033653416149022) (lf 17249018081)) (node (node (lf 990879889489035404) (lf 7895990175650529263644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96718788228421268019740704) (lf 129757271130206) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 128108608643271) (lf 3227973)) (node (node (lf 55528894308389) (lf 8412490009113151242280) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925315) (lf 8559982885914686996500) (lf 1925315) (lf 1925315)) (lf 16040911023) (lf 3506553))) (node (node (node (lf 13356032135) (lf 1035935128222482476) (lf 13356032135) (lf 13356032135)) (node (lf 11879702695) (lf 9372081006510169096264) (lf 11879702695) (lf 11879702695)) (lf 16711753881) (lf 141304224768221)) (node (node (lf 10330428900450345598996) (lf 1026943873429831776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120705081) (lf 122056528871456) (lf 8120705081) (lf 8120705081)) (lf 8657838173) (lf 3490073)) (node (node (lf 7010483411371519295630) (lf 9371846795140289593372) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 581699) (lf 87970325725196) (lf 581699) (lf 581699)) (lf 66527500738601) (lf 3490133)) (node (node (lf 1368103) (lf 9298059825442386935848) (lf 1368103) (lf 1368103)) (node (lf 15906611405) (lf 7305631313796454940698) (lf 15906611405) (lf 15906611405)) (lf 1153052362330144944) (lf 878287699444989976))) (node (node (node (lf 113261375774854) (lf 878307492533633076) (lf 113261375774854) (lf 113261375774854)) (node (lf 35737416622125) (lf 84671790792716) (lf 35737416622125) (lf 35737416622125)) (lf 14832853147) (lf 14093889002892771967038)) (node (node (lf 102815008776339) (lf 9371846792941266337816) (lf 102815008776339) (lf 102815008776339)) (node (lf 172631513350203) (lf 122057602613296) (lf 172631513350203) (lf 172631513350203)) (lf 57731139264581) (lf 3359023)) (node (node (lf 4362346525) (lf 9150611967044938924060) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768226848834) (lf 127552744914956) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 9150634525732254580904) (lf 3440993)) (node (node (lf 10920724719606218145828) (lf 9371846803936382615596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16040714383) (lf 96768029491236) (lf 16040714383) (lf 16040714383)) (lf 2007157) (lf 878294296783290396))) (node (node (node (lf 10403111059) (lf 1116999922454822970) (lf 10403111059) (lf 10403111059)) (node (lf 12953460905) (lf 1163278) (lf 12953460905) (lf 12953460905)) (lf 139103322218709) (lf 70926889394241)) (node (node (lf 51129237020685) (lf 7895963154052764991516) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575599) (lf 127556503011396) (lf 12953575599) (lf 12953575599)) (lf 134705543946405) (lf 3522871)) (node (node (lf 123708011454617) (lf 7822257243650597011486) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490512069) (lf 8707601871202370748430) (lf 13490512069) (lf 13490512069)) (lf 13429788191944845393964) (lf 3309933)) (node (node (lf 1044936280432255142) (lf 8265096210403906191418) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 14832803989) (lf 16980549845) (lf 878307491057238046))))))
set_option maxRecDepth 524288 in
private def p21862 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1c5fd47098e321c2236ec7190db91b0638c86c08d4f1e6c35346c98e161b22395c7a50e55000e3d280028e971d8c3a5473f8ec61cfa365c7630d951d9e3c587668ecb1eac3c7475b8f561ea2398c7ab0ec91c0e3d587028dbf1ecc36f46cd8f661b32397c75b0f791c9e3c987268df71e8c37d472d8f461e022e8c7910ba10e36397838c8e571cb41c646fd8e620e3237dc72b07190a8e37e82a28df31bec15146a78df20a8a001c6a70005155e1d78d1285af0b5c2ab4c9f8d26327a1b9c34306e50db61a1836c91bb0afc46e43e9868a0fa21aac34106a9300e2f88c0286df0d0c1b744db868e136a1a9c34106a50d661a0835886af0d041ab425587be0952651c695194531161118c44980f0d046034d27848204c4030839b1881349601d83d90f0f090402f47578f0e1d5a691c21b188134860f881b699c313346704d0d88ba3432670c3b919c1347e2668c4301960ffc194818319a200e4122805f0ca30e3c1cc848a80ff04c43288187001a01fc191832900b6347612282b08f131d6c3c44d1b89e213dc2ee4d19843609040c8820718820e6c2b98d0300c1345e32a859a99af0f7c66b4d15805a06da689c34f185b30b42be4c3b8782044c10e8052982f0ee461d46f78ade090c10441bd8546174460b86f6836b06f400481b484ab00e412a805e9a2317f43274d0f858e0b4404e4d0d88b61772685c2d1058e028a37fc2a30e321bfa684c61508951b163d286c499bb088466e4ced8ae233b2683cbbb167e03c659e80f116b92eee5dd80ef01fa2f0a5ddcbd301ee2eea682c1a903f52fde1a283a28ea3222c44a867511211c863a887870e4118b63168666976f2edc1f68bf6849f093c1584d03860e0b92294c5d90ada14a42d34d018ade082267fc3c715d533f61108cfb832208323b7c79b0edd33e60c3818319ef0b44199478f8f1e1742368c7630da133d623c874f0e6d1d7e3cc875e8e8f1e6c3a34cf3832206e2678c3470ae20e8a2b5c56d0ad617725fdc3cb07922fea677c46501cd33b60cb820e99d700a4110805499d30d1c2ee4ce784423102671c10719c6013a672ccd30311338e1c980e48d6b1c2c35a4ce187f6122a66fc25300bd1d3e3d2874e99bb094c2b78c4099b715bc1074cd98782044c02747758eea0d3a66bc24900bd1b1e3c386c699ab06441074cd3864e0cb415846b38d6615fa668c135026e0ac2667c1c317fd1dfe3ad877e89630ef402a44ad89620e642564c69861231a2666c6290c91332e16b81fe99930244663c2cb05211cce399838c99271c7439b47b199261ec23bdc7a50ef533166358286998717e4660c55b197532fe06982e0997b1ecc3d84cbb85ae186265cc17d066d1c763d2871c8e2f1c5c38c87ae8ddb1e6c3764cb781120a1a380c7b30e0132d65348069150132ce0348b8e9963153c657c1cd0a5132b6387831699570ab40674ca9815e0f942084ca78942199c156841a994b02143c6c78d050d155e2ab861898f70ae463d4ca385ae17d42ad86189943156c63a4c7f8bfa31fa64fc2cf060609fc1994c9d8bca302c609c6110e87324c3a146f38546304c36946ad8d5a1bca5a1c6230cc51cf63d5873c96832d0c1bb8b40993707046434c99991a030264bc2c7192b180414846f58546184437a8c938f661e52643c2c3190d1b663c586d89923162c3264c8f8e221e663cd8798991b1aac3cf4c8b81122a32644c6230c91321e0f38c858c22320e36c878b0f393206163829098ff16143244c7d8586179c0cd8c7b8c220a1462bc6eb0f2d05160398c5682830504156814497372e6c07b8baa98f31ab438b4c7789aa140235dc79b0d751dc63c5877098eb17ec16686188f1b31cc05f46af8d5e1e342e84c738dd61ae2638c089033e2a32637c4d50a5131b629d835d161531ae38786eb8f561baa634c62f0ccd319e35786f505451b5e388879b0dad1dae3d9876a98cb2a5c5488c6386f22a4a630c0bf18bf0a8c60986b698bb1aec3cd871098b70b040f380c318b31b643c586bc98af01a453c46bf95b60ddc56c46ab8d561afa62ac3771591314e31785dc98a3187c16f4c4f80d22992626c7b30e85312e3118664989301a45414c4794d20ddc5354c458ad23102621c4cd019604440c54c418322082261fc18f03b1194622f80e48c9b19442e9864c8a1717fc327450585d60c7c1518c130e1913660e884d90a4d0cee28285d50a150cde19d82a5066d30f603d80e49877044c61cc02b009d30de16a81fe986b043c619c027009d0cae1958325056130c620c836e8eeb1c8c2a286a98d521dd2617c22d078600a40284c2d8efa1c7e3c9871e98570aac19941158782009c08a804e980f00ac6034c29847a1b8e15186e30f361be21b8c34306e1309e01583bd00a1309611380508dcb1e2c3724201839a14aa0fdc1fb054e0802611c1d5184313542934c1f858e0cd260ec7870ea1306e19e83af09d600941a74c1985aa07e260bc7ab0f1d305615186e918271ecc37a468b861e188c34546c38f461b0a359c77f0eb61aca608c4e50af9303e23785eb0c791d863b18760981b0ba416f4c0b87ca103a345c4a50d16199a604c3090c5e0b92603c3bd06ad05661768159063d16962d28c0583aa14b2601c2b303eb068414241ed83ea07b415849ef85d20bac4f74c0185660c625ffc4d30a2d237615982bd11b9) (ReplayFast.packedGroup 6 0x183a01fc6151a2500f601e803e9b730ef41aa4db78f4218421acc02b06b136d600782069b6732140f04cf399e608ba6d8c53d0c2136be1f283f09b1b30741444cab8a7e321a0dec4d30379313e01d83d906dd30a6057840e97d70b4419a47318e621e5a5f2c2d119560cd25cccc5705112e461dc8358971f0ee41a94b7f8bca183a5bec4a5061e19a25bccb8f16f22df42718b7e971f2e3c27384eb17312e3e5c884e5171d2d5e16280ab0d4d13ce279803106b11c4e37287128b03025c5ab457b838a30a21c4c57b07121602128c24d04a20ac228ec5010446141a278c4f10a3a35625efc3af09c60df41a74b2f80de2cba5c4cc4f1b192d5e303829296672e245ab806f16652e2603a806917112da610c8bde84272fac1098be4969b2d342758b689b5b187432d863d0eb61ed21fec48d07fa34322e8c6ad0ba11d7665e875c8a0b098c0e085049b570df41bd8af8989f01bc6274da9842e08545a445578bce155a6d3c7010f4d0d9620d836508951d8e2b183cb0df5124e01d8762891b12341c984929b4b18a406e46b3876e1acc0254da384f6368613a82089aab0f040898d549a77114469d4721844a309a23dc72108f51d4e36487529b3f0c2c1074d9d8d62012a6cdc3c31865364615d8d909acb0f0c6b24d99838614d40f24d97836606dc2a88c749b2b178c3054d938a86321a6c8c1e70daf1b5c18f46278c4a189c1d14d8f8a622ffa6c6ca5b00ea29f212bc257026e01826c5c34107720e8a6c4c3c10226122a6c3c56f1a4536162f386109b0718841704d8185fa0b926a4c17d0669348601d8d488cb7187432d4d198bd60af465b4a358d120c342d08c4a937b179405f8c8d0c1d26ee339877785de0c6a320c59d0cd11626055857d811202fa06ec0dd1a05120e2c484830c9915162a289bd137614c44dc45458a8a14fc29c8a2e8a8b28d429a8a3089f719f415f860f09f3323c18d43db8c46199a1afc45907b60e8a0cbc031032213e469040d786ea0e1c1a08aeb15ae2bc406b821f043a086c5798a671ad62b1c0398a7f156e34641af8af481af0d046138a671ad601cc53f8ab7048234643c08af5158e144c1af8af30ad20824105800f001206540cb82dd00b613ec0908131027233446818aa315de0ca42be862908ae0a04576859103b603dc26e854501ae1b243bb457d87f61334686864109110d7e1d58563043213942be835e9aff12dc1f14d19848215bc1ef8cd70f460e8c00781311a72336a3c0c7811a3135f6314820c9af72adc0368a7e9a3f12fc1f14c258052309260ec6d90ddd1b560f086d509d91ea609c81888e4b044468f407f821201fa36ac7310da911de1d0848a8193033406482b0871b0e3460e84768b2f0f7409c805c86bf144c1e387250e6e1e0c3d4835f07c616642cb80330462125c02d813915dd15f63bd857c9af31ce41f14d6b80d2299a290c33d0a411ece23281468dfb18146b546c78f661bf206cc6c701b135de0138d2a9ae708546b94d7589ba301a6a5c3c31a9535ce2b18d6d1ac535c610e8d70827b04f402e4d718482014402f8395001e08226b7c4630ae60e8a6b6c77f0df90d4601284eb06a135ae0d7828e8aaf0ae4306452189c6155a1a6c3af06990e0e1c185209ad30d0c1c187629acf18bc18486649a8f008c6a34d65845601426b1c4eb1ac3158c2be4d1d87a21bea127c05d1a3a017a125c24b049d34761858d1c9abf043403d80e886af0d541ab84f107e906960d2801881ab115c06a4d5d80620e4c234846709e60d623d4c3cf0f51103e1f2840f07e21cf43a24d5b98ce1b4c0f3403f807e0ac220ac41507d11ef60c887bc9ab3065c26d4d57841208340e4830504b114861eb8520845b0f0c116802900a9355611280529aa70274303809e9aa318a468140a187fe02821afc3cf0a260d7a6a7c607051d192e2dc864a8d6b1ad43994d158a7a241a122c4cd0489004e00981b6814f345414840a1814e001c0504d4d8ad2087c104424580760f643c7805f048a334419480cd03152fde09880628c8f191c3208d0d17ee177263dc13118f5352e11280509a8f0eb46a34d4987b2017a66fc3df19bd351e1f6834c89fb00c427e83588cd70c24317866a9a8b017401b82b09a8716dc28346c78d8e0e32622c5b71a8510061208c4487eb0fd420085dc9a87141c2c84d41860a0b9227dc3bb09f616442ff83589a7f02641484d3d84e60822113c029044e0132684c4cf1a1134ee03c80f501a934e63188d029a6f044c1e080529a6b009c0264d33843a34c4004804c9a63087437b436d88320db20c6c18d05ba083a696c0291a5934be35580c29a5b08840264d2b843a013261cc3bd187134a610e8c269a4f0e0c1b84d13899e112263dc105187930c6381870e8f771c243dd4c0181fe006c025402f805e0d6227fc009041113ce27984ff0bb92fee1f683508f7b086c0db47b38f121662361c6c308a2035400086fa8f5701e406c47a98a260d82394c3610b321e2439447a5877200bc20383588f4709243cdc3df00c11e4e1cd82088f230f6401d80628a4314841b8478f87b200ec02e4775867a1dd23c5c5e718f51e0610d8d268ec70f54618434d867a0d321a8c33d06a10d3e19e834e81b7011c06d40d9808e036206bc04701ad0d7e19f835e86c30cfc1b040d5808e035238cc2e91801012e021804a8e17)) (q (ReplayFast.packedGroup 6 0xdbc1fe8a95155612dc6e387550ef6105c55883af153d105e3a7833d008e11e4395856315350ff6118833d1a6e0f0410283a3089a2bd42b186c70b32011c3c18e31153d0dbe5908acf0ac62f4a089cb09161e2a9c6b98aca819b14a41b0859706ee0dd41d2833d164e2abc5918b0d15322c7c02384571a4e148c28f83d90f1e34841b7850d19a2048409a8231082e033430b86c70ac2044c58b84b706cb11e43a98d3a82270f04266811307fa0e8c23e8364893f14a41bb8375074a0cf46e68cd906c22bcc3938aeb00760f643c78d2106de0dc40908231081614345778a95155612dc24f87550eb21e2466e8ab119cb158c2cc4cdd808e35e43954a9596322aa42b18e368e4f15f4575452986ee0c1c57544cf800a001c09881071c2d11e622883ed01ea11e206cc4cf19c9009671a8a6715ae0364579802506c30f2c1e48e2f0afa2c8206cc0d9074a0d8466e825319be3894690800516122b2c66c8c1b1c362c1a1b0c307161903661e38af306c2009606c8029004903661d2833d1b9a3364723804d00a203b408783950a522bbc54a87271ca2036254ac3a51afe1cdc38e8d47151d036658c8aa9152a158c023845700f20362294c051071e373409c84cb0b2e003c2944e478442009656380251af3158c57a47279632391c566452980a20e4c1ca84af041a18bc6a04361878e0d6c1d283df04ae0954129856f19be3894030800f006600dc0988cdb18120b946a280c90b4e176c29486170a1a153420d836108921c9c25a8d789cbf094c7124e5d819a092a72dc76709d9349e1ec8d269cb3154c1c34d7f879235fa625c68d1895395e70182910c02123272ac1c903f1386e25b83c91c35394e17f83329ca30b7467e4e4f8ac60f3c37d4e4d8d460cda20ac3030cd10fde1fb807d0829166e2cd84ae9c93011c7244abf896e2afa2bfc5630afd166e32982310b35392e3b8879c8edb1d943b68cce827704ec3c74e4988a21d8a71cce3907c5391e2b180249c7738ec3914e4586020cc2012c02509d608546164e43990607926e0c1a71b81390605882b081bf017c1cb839b07ba0064107805b016f02dc06f4e3f8ac630b271ec4a90d4938ee3bf83889ae7011c22b833d1ae538e63b187349c6f011c22b86c69c53011c7144e3595ae38ce03b8ab697a72f4c1d74e318ef60eba183c2531a41037e18380df0285357e1be837716152f4e2cc872d0ef10ff61fe848e96470df4591445f88be357a0d2c1b10349004e003801280f7047c03d811a827b00dc09e45838072093a1dfc3bf0b0616425d0cbd301fe2e82555c451089e2aaa717c3cb078e2c3a716c32f15ed38ae1e383c916112b1656284bf15792f761bb8aba974b2f7407f8ba489272c4c2498b069c53115c37d4e278ad209041054d41841a35041044e2587ba04e40304e238016005c0d9407b80f603aa710c38f07361642705c605051d36c62e985d90a0d35166688d449ac702e41584d1787a2345a38bc6730e2d141615d850486af0e141ab46c3808e1b0a3b1c3a90ec526f616289bc8b130adc2c44d1f8796347a62bc2b918ad07d62f481f49a93178c6d84b69842e2da25fdc2c71a910ebe1d78d628047008c5fd4def8602382a6f1c2b91bdd376e1778de29b7f0bd46ed4cfb8a6a33ea6c2c5e71b7d13c62b884f0832f086c0cb44838d32120a1a8c3af06a1360e15c8d8498030bd46c1425787be095a20ac46108290ed61da8c00999f14d46674c2d875e30b41a742238ad2088a6dcc02b1b710d661de83589ab315c46ac45818596160216bc601199106d62fb82d6814f029c0da4e1f889e127a70ec6050a0112c601584b09ac708546b14e1b99260f8a70cc7990e09385e072839900b938560468018870700ec1c14e138d5e1e9c31e4ce9868a33a2708c56f0415383e25286668213117c0848ce09a7315a410444fd877613f2070c0e11a7134762278d1c9c1b14a41724e0b82e62faa62bcdef18ae155a6c3c07b01c5140e28383bb0a0526ee1218d868e2f187438b89ba9c13187c31e4e078be20a1a702c4990535380e3038097198d38062f1853f1bff0b0c3064dfd87fe0a426ecc2f51bb137ee3cc860e9bf310dc04e4df7815a02fa6fac7010dd1377e2f38dde9be707040f04df18bda0a1a38bc7170c7537be2f382849bdb0b1c6f5c601051d37a604881169a27179c6894de78c3e0b826f2c30d0cd1378e3398de18c3a19726efcc8f1a25317662e80bc9bbb183c31e875b0f2d13ee2f084fa9bb7188432e4293859218140d582929bb3188424d865c9baf0c0419a46d785761b5c0f04dd5859a0a426e9c2cd0bf60a3a6e8c607013232021dbc3b70095373e64783169b9b04c40838ce3009e00341c7805c8e631cc43064419883212aa6e5c39f0b4d124e1a184929b9308840284dc787b200ec3c7836f0242102c24f42af855e07da6e2c2cb05190db61ea836c99e30e7c00c44ff843a13fa676c5250a5617646768cf1055611941724dc389aa14926e0c2c9051936fe15c828883bf0b040ef4d7185e61bfa67dc1c30f27134c28c4223844633ea27fc24109fe014400280090f26017a27fc241071e0e5427f8d70971f0e141fd8b8e8b070efc1d08583092136f60c882069b77305468c4c238a92308a2bec1390f1d0fce15b857c853702bc60540c588de17ac1f940bd818a0a6c05e4d138572) (q (ReplayFast.packedGroup 6 0x2b423d9c2ab054a07da3d4cda705c11e260e0826503cd1c2e1648dea86430724385431d859a37f214bc321052e0c723bec68f0e391dee1598cc50eed1cbe39789e312ee12744f3472f8e5e25d424b897a8e5f126424d89e484272bcc6d4821316a103f61e1872e81f303f407c8baa86cb0eb41b243cd867e0f323bac3a91ac10dbe03a836e8edb0e9c6bf475d82de39122bfc5f30afd151e17a854680470eb4011462b8c560e8a3acc42709651d560878d768ea71264577474f867e393a39ac10f1a691cae1ef872a8e5f08942b4805107460024070820c8e5b158c6b68d608e57337c2b78253001e00441d1806101c2336a392c59f18451c8e31c8af68e3b1684186866484272da410946df8dbe2c02389c30b04b11c2e1858d628df709cc1678e528def0d2c5fc46c78d8e2d3236fc219042e2f8210acb0116a608545a546c789c6139c5a7447d84ea3952050cc43022202846f6847c87eb13541fa46b380a200246a046a9815635c46db459b8cfa315a2ccc285183a07922bfc2b701120a222bcc4d30ed902ce05880b300b915ce5ae8b3701ea2cf22b0c561174a2d1a2b0c56116ce03e45d9456181f603f459d45478c420b7a294c03b07b20dc2050c11101960282290c58f0a11143e0f881b889d303bc5e444c58ac22bb2249cc1d050911e6574804b14cd11b627f845288ab0b2c72b445394ce01cc55b43f9858607821fbc21f1c4d0f46418819f10790df61bb837d17f90ec61208d4c871b27a44cf853913d503ce0798bc287170e2c07c80ef17390e2e5df80f317450d3e075811c80fb0fe403e809e869b2a8c0798a8e865f1ecc07441ef83de07ac15843299afa3502032c0651581091e57b84c509762f5211ec6c1017d08061d08490827b01a40258a8881930fdc2ee404b80e6007c55b402780d22a2a00fc4cf0096348400f8d5f099e012c690801f004e16ec1bb8b10803f007c2d9801f1376133c013801f0b3603241248d2106920e1c2c98057029615d419d857913b627c412d827b04fa26e409e8a1e819316c400fc52901920d24267804b1a420e1c00f802700ae052c12d857506760f4459489f1065e287c175813d1372080451781c5047a1b7c386831f05660afc4fc8dd3146104f617581c1057608f4389831e8193009c00f85bb1651007e09e80c9099e1e0400f85651c7d04f62678781004e03242b1801f0b7630b42758ad481930864064852915a5032629484cf00963484712870b004e084410c80c90ac615d400f83b100860cf456884e3069e2b3c391871b0b7a1dfc3548d1d08aa1bec197857308a60a040ed87750a8e143c2f08e12819338b414085bb03e22b5203fc2ef0dad012e12084ce804f009c267804b06ee0df46928b0a8097012c06489bb00fe009c267801f07622c94393852117be2c841c5813c8193012c01384cf0692091c1248d211c4a0e1c71580c8848f009c2ba866d0b7901fe01384cf003e0ec419e8563079614841a68b150e4e13343928b1d00fe2a5c24f8aac80970844267804b004e19b42ba82458b2616f209ecc930c2d032600f83b10aea0d2419d8565069e276c391871f04fa1dfc39c8a1f071219fc1f1404b8b322bd2013c02709d2133c69283770b622c3a013c52909d21b1c2b184cf003e0ec41bb80c9071a009c3bc86b11ac2012c27580ed15960914566402786ee0cf439680271a2e08c46908b070d062a9a064c3cb06ee158c1ba84cf003e0ec4021833d0192124c31c857f0d661de43be872d0ec61c7c226846d08f20d4456740c9899e1334577859707ba389409e8039048e0ac406483288d8f13a4267821906ee349456544e9899e1e042744685858636ca341c4cd00fd14a63c084ce86530ca43d444e989d218e4341852909d21a0c36385b115a51a0e27484cf0762010c19e82190d06158c3938acf1a3a1cd468f44e98b6213a439586f707621c2c5698c1b0e3e1ce430b8b208d07133c10c859b15a513a637b84cf003e0ec419e85930ac61cac38584e91c7e13ac5678617159a1cd4266807f004e2a7a274c6f70b261cac38585630a5e052c12d801f0762086456786550c2e12ec39b873b0e3a1e24397834f1a2e13a42bb86850d060bac15f8dcf0c211cae26787278482389237bcd25099d0d3631c801f0762010c19e85630afe1acc3bc877d0df61c7c236834c8d8f18e41d8857f0efe1cec68f461789760f8a2cdc2110b33335c00786f68af313ac2718be889731bac65643d189d6138c5f3438d87a20e32227c06914f50e3631c85630762010c19e84b9089e34741c68779069615ce2b185788acb13ac2718ad08ac3113c577452989d638ec60d4523831602c40c344cf80d229fa24fc0f3004e367223ec4cd07fe123223cc3dd0272132c2cd8e24879b0f347144193868e064c00c44558aca115437d44178bfa14221fec65d075f1d74263438387963392012c02515ad0dbe0398ab486c315cc1044113858e0ac2012c0750049009e1e88e28804b38d419e83a514ce00941ba837d06ee009c0898005099e165c5708adb15c62a8456f8d270706348402383c908ae143457282310199044e6e68cd915422b8456d8ae315ba011c01d83d9070615f4690837115562b941b082310a1a03362b186c6804f14a41bb8375074a0cf424f8005001600a401384cf0b2e0d84066811307b234841b882310a1a) (ReplayFast.packedGroup 6 0x13cc705403b8076252c1b940f18596033c16582910c0a3714016832302e605e40f7827d002503be10080f1005a0b2c076827d03da03bc24c845f1b8a0a442a2870b0ac2181419181ef0025117e07780ed005a02346c3845f01d205cc1c98582893309f4076849881df09f4076849903da03c4077817f0196081e076845501e507b6076827d093200b40f682010aa616ec6f78013040e09dc701893d08ee082a385c43b08a9004e6c380e30026371224cc227009a02546e24207805a09dc13e8d070646044c0ca820683e30e441ce848a83db09f40768201005a380c0f8870b1b8a10ec04a848d009a12640f64573819603ce2b98b9b01fe03ca2c1c2cb019e03b401682cb011a30cc24c85830225252e0e8832a927b10ec100493b83821a122eac1c107f20b0c2f28c8484030b2c100802d04fa09dc6de828e848f296c0368a60840303c457885df0baa17ec30282010a56025413e8091009a09fc13b80f104b600b42dd85b10abe37bc6c380cb1a0e2fac15582070a5a003c6b484d1048e255c4808c9b1241160e6c380e902e6160c09f452b84ee09f40168dbd1b890806165852b1c06180413b827d005a0244105839504010a6e24e829a8d8f1b1c5b1452b8a5611540bf80ce81df2d7c5e280ef17ad244e3508c748b070e642c1413f860204fa475c4ad08822bba3a7c74f0a6e150c48242f989fa0be41aa474f91f614e449d472f87d218cc2ee4631868216f62c285008ae30c0c089454582e602da295c179019d149e1b480410f3614aa078c27701e1075617f81d5022503c607881d7805a09f46de413f83ae04fa24cc3010646361c68343bf927a241c29d8964871b0b2c0bc8630865f032c14842f98b7a0e3c1ca85a684c323ec29f893c83230cbc2a240818522175c04040f185960a3c2ea8dc50122023404a8ded1ba6382c297802d0322044c195830106060bfc07180f104220be413089eb0a4d0986108804d071a09845288a5314aa19bc57b4261877e14e44d689a7139e274430f81c50b2a09821dfca1914b227344fb8a570c3e16540e18260871b2bdc1c685350a62241c4d789710092034c59e438d871a14fc4ea866f13ad0e364b289d3009206745a4432f865e14cc2a0853d13a50cbe19785370a762732197c9cb0a86294217cc2cb0a5e07f2078c2cb0a5e07f46e28091011a0c0407182cb051e175404a8ded1ba6382c2978e0301e2149c13e89ea81e30c8c13e804d071a0be41398af3077e2eec0788a2e85f32454298891284e713945634191805a09f413b8db51b8a00b40c88195039509364b28535120d07ae49689310cea24d20ebc32f01c507460e882f88323005c1cf819104e6083a0c8c0170022064413b81d88323075406fc39f002e083a016c2cb05fa00b46e28e0b051e374c6f680950122174c0898d81032a12640f5852f049a08fc0c8839700220e441ce839f187a08246f7817304f2037c0ec81470b6633b20c8c23f0a5e065424c8091011a025470181cb038e075c13e8209072a0e8461e804d005e37bc0b9866d0d261a8c1c38190849b371416580cb066107ae17e802d1b8a0b2c14781130ba606546c08091011a02540f5833102e6338c61e839d049a072a24cc2cb068600f40e5436188ea11cc45441eb85fa00b46e280cb03d62faa17cc1d70395037e0ca803901bd086e6af8afe83d716ec578406594e201945434191891a06440f5853b0a7224f44f98a3d144628ac51d847305f216542f58dac83d7086c0f58a368437150c1f08a4c83d724ec51489dd08e605840248b44832307ac10d8905134206444e2421b8a6e26944db88fb137e27044da82f90b2a11c42f08dac83d7268c48389c7032301240b08b3e81930fe4641860a805b0b2c17e81eb0662064410d802d056208fc1b0402d85960bf40f58331016e0a2c3978499022633a411f802d1a4615c4064472f859618c604880ce893318c416582fd03d60cc40c8821b047e02dc1b084991b0118c617e811283d7032c0f54499851630f41ce863108ce12640e585dd035e075c6ac4499873a0e840e581d3188111062208499129612744ad4499893612644a8444191da23ac24b88f487670ecc03a8b2e87672d4c0348b8084a300e402d41eb85fa05e40f5821b0406069c696811302e60ecc0eb8250876730fc126c039171107ae0bc82fd05960a442e98d2d02263604302817303d6093400680130392094602d8b88842f2fd410b8b58849b05cc0bc82cb0522181417e81130ba636040f58d2d0bf6175c64b817f08aa380c072839907260e8422684651aba1644620825103aa092c12681d3151611041b983750e5e2b5c579821716ba2d6c5ac8b2d166e2d841d98d47008a1d3c38d472f8e5e2bba545c42b06e2106a0f5c1eb047e004c62083a101c902de16580ce805b0bf40c88173028e02dc01c8019005a033a128c2fd058e19ac089819504a23402518c1a51c15072e04a8e14838f072c0e34a2f81962cfa370c7010a8d0986178826104720b7c38186e0943f0ea471c49f99c921de43ba49f1801234c24f5c2431c2127a60d3870a838f071c00c49e7844233f41ca80508dc7072412c42378dc608da4f2c06f14fd11de1ca847693c7121432649db8ad2082a4dcc6311a8107765668b1503ba2b724cfc2c51bed25ee2e985d90a11050e05884a5028525de2a08975833e)))) (q (q (ReplayFast.packedGroup 6 0x1cba0d2c2cb1c16045c01d8113060200f42b88e0303ae07ac0d28201872e372a0f5c79b0081075e302834307ae169c1d0856b034a0d9c1f441a398de0d0c1b48a30827f00bc040852f022e013406780b702260c0401e838f18de1e445c441278a5e30da092c02f192e1a6c10040c58dca08e2040c0810d36031208cc36f14c1031601780810402325a040c117009a033c05b8113060215c40168e030596046437e826103ae0204062412389360492062c92f11de258c4a1895f12a6126c08a81dc8103075c1308117009a033c05b8113060215c40168e03024603140f58325010204fc4ab40c59c0602dc08b804d019e075c06281238bc617bc4a240c59c0600b4017857102260b9c18080b7022e0134067811904c200f416586fd0516075c1df81a3066e03140d381f90b6a08ba062ce03018a048c093812511e1049e7018127125608fc4a34127824a24c44b38dd908de1ee43b08157098d049630581dd0f2a24cc65e8de0824725a44a4893512d623d4485860b058611bc30f81c10f2a1e7c3808c670ec2131c09182e2818b380c2468395088210ac17c81c1018a126c4b489490c160b0c237879518ce04940938bc0818b380c47488f111ce11bc305834b0f3a1e5c3b3873d018a0fbc04185cf1b8a066427742f99216126c47041a39c0600b4017857102260b9c18080b7022e0134067811904c200f416586fd0516075c1df803b064e032c5738dc5052206b40d181a70bae0dac17c842c86d7099447c42f988820dac21582650abe0be447d86f711f910b6132890b03ba241a1b5c4950882106c1a1836b00310efe165894112ae25644ad85ef0c161e543ce8cbd0db2196c2ca8955071a24041618788871b069c2a781f8847f251411f88fc864b25ac1ca895903ba259a0ebc2610596045c02680cf016e044c1808571005e17ec14881d704010a2e48e88e3123624a44938923124217bc24d86711bc207743db89250e8e3814216891e84c300bc078423f8c3e07041618dff0f2a1c0465e8c671bc208b609382e28233045c02680cf016e00f42b8802f005a04620eec675047d046670181dd045a245c4878919121a245430f866f15ee1b843d38c0f023108b64ed8dbd04250806065833683bb36f46e941d78c2a10b42568441163904663518910822b17942f58966819f05e46f4404d871a013204ac25d1275013602683c1022a0c9202ac2c316fd0136026803d059637ac30082d7045a193c3128ce6809b02dc01e8571005e015419b817902fe380c0268941128e25243388af6809b0cdc0bc817f0596032c6e28291033200a42fd8605009a069c0678927012a2482067c119012a259c48489610a7e033a08cc1ef1202255c067c2650ba902562378b1b010319ec338896880ab033c04a82cb022e334c08c802f00aa07dc0d3804c80ab044c6698055019e025408b8119016e0c04173803d0ae200bc0ee86a303ae0464040804e83af0b2c701811903ae366c1308615040109863368aef088210ac1ca83bf1292256c1458260877f0efc4ab894111da254c490893712023654161834b03821e546338125024e2ef21dfc49b11d2239c477834b04c311bc130439592b223cc24d896a8517252449f834b12c5080657f80250645077616586fd0099015606781170226334c08c80b7060200f42b8802f0a5e30dc35080831c06015426e832b041610ec21581ef088207744a288f112ce253c2f7820083bb178c29f88fd11c2242410088fe80ab14bc04a80830596380c0eb81dd051608b402a838f18ee0cac105438f8e9e0efa02ac52f0596380c0eb843b085611041ca86fd0a0231dc02a84d7071e169c2e0439592be23bc4a1896103de25342f0820188de30a20eec52f1c060b2c705832b12862584481820b03ba10ec100437391e20164492432b8656150468a432b92be150c48140cf8596334c067432599d6371208cc0910231045e0898301005a045c1d0838d01cd0c8e191806f00ee2dd208bc38d022d0c8e5e8806d170d098625e8bd8847f182c3d88dbe8417098449c420188de07be4ab89530a7e240208bc03d005a044c1808d8719aa371205bc02f016e03c60bf8e4c816f03b40898301007a00b470182cb01e202dc6c381171a0e123423b8cd51bd507b60f6847108e6291a0f6ca4108ea292a0ebc3590dfa12c208bc113060203b405b802f01e20cdc01e8e03022a30cc1c780610d36045c0eb814f02c2263c23a899683af2b5c0378b70816f03c405b419581da11546e28cef010200ec0798055034600641cb839d095d03c60898301007a00bc01680cb01da11546e280f10052013c1c7839300c2039c07fc0ff022f03bc56b40ff81fe01bc56b40ff96da03d45b740f181da115410380e301ce00341cc8bf701e2019e56e8a6d00ce2a12078ca6701fe2a3a077c06f150902364f28ad681030e3c1c984ae807b0bfc089402f84ee00bc016839504fa082a01dc2cb011a0202017c2010876075c16580f10a56380c705802f011a025401d80ef040200b40ca832506560e1c01e811683af14ac01d80ef040216ec21d81959bde10ac0658beb060623aa09fc66f12b5045e11f819519e2083a078c27703ad00ee01d81790122046408b8dc50782309201dc201005a380c16580f1011a02446c380e91bde05cc09f8399073a0e4c2338469085600ec2dd8387005e) (ReplayFast.packedGroup 6 0xd9e17982e102560d96368870686c709c402f435b89fe35ea19cc61f00250cbe0e481f686570dbc532432587d60bee1d38cf507c50be61128d3885570bb460a822c83ab022c0ea429b858a17846ee428b8bca0a6c3a1860e84c30afc2f281530b1209466398cb6849b056c043867d09f60a7c4de424785a6186211fc5e507ca1d9211cc30b1c8108b62f68284843715fc63983f2841717242e683f0840f02b406141ef893a0bec14d8de10e961ee20f6c5fb1ba907ae2f18610818302b406041d78be2067c6c681e483ab17ac14386f10d5a1cfc3d783f10b9a18f20e9c56307a61cca0e8c4c90831073e0bb805c805300a44f341cb89ba1dd20d8c53512e906b60e18598834b14dc46541a389520c3c05c86670bb6106a0cac2f70156319a0c9ce190c21063e1a283410722123c2044145828a2cd40348b6a828b01cc0368b2a827f18cc67441279a861422092c5c509ea170a091c2ff04ee0ce208bc2c30a86184208ac5070a060d52073cbdb09d22d92071c145048d02de6d5821a81030d745f640718f2e1842035c17300b900be0178bce80cf01745c4404d82520d92020cb3900ea2e9a01dc391073e1642017c07316a900b6038806b16610036165802d005e00ec1558331001a07240658dc5034e36f2006c2cb005e00ec1558331016e0b2c017803b05560cc402682cb005e00ec155833102fe0104199866d02e6052c0168081001a019c50a8a1b130e26c423880550f2a1e7c62687611c0a131c24d80e280cf0104165802f00760aac199866d066205cc0bf814b005a11d40338a13130a1a4c0738a1c80cf010423a82cb005e00ec15583330cda0cc40b9817f029600b403389ab12da039c34989b281cf187424d82fb07f9019e23a82cb005e00ec15583330cda0cc40b9817f029606fc016806701ce21ec56b826904ca27644f686fd0d2607540e981cf141e285c50881cb0a7e380417d8dc505221e540d685d70ed632f40ca87931bc20d6c24e841b1415039e016802f059600ec15583330662052c0bf817308ea019c33680550f2a1e7c62687611c0a131c24d82cb005e00ec1558333005a038e1f0869313fa10ac50640678cda260c02a879f0ec2131c1f0897d0d26262424b842b1301003604082cb005e00ec155833102f205fc701848d0082003423a8aec80270bcc65f400d859600bc01d82ab066619b4198817f037e003452789c901960b0c1658dc5052206643028a4b0a7e390c700400d859600bc01d82ab066205e40bf804102e600b4006821101963714148818f0c0a06dc0098029040d0036020808108e20b2c017803b05560ccc336833102e6052c0068979133625cc37e85e5133214fc08b83e113161a4c4ce849708562652006c0410102034c01782cb00760aac19880cb005a00bc165803b05560cc40b9817902fe380c24684711b8a00341038c39185e2f1c01280fe801b11c407180e7000e00341cc839300ba013c033408180820b2c017803b05560ccc198817302fe00b47018081148a281c4c980d30cda1a4c5248dd90f763002040c2cb005e00ec155833102f205fc701848d00820ccc3368173005a02044e18a43131e27fc2f082f301a6187c1708ad70e0a1c2413487990f5e27847008e090dfa07b2040c041059600bc01d82ab066619b4198817902e600b470184730102264450282f301a6187c1708bc30e12361c3d782910bbe3822040c04108e60b2c017803b05560ccc336833102e600b470185e101020b0c08a853f0a72048c7048dfb0f59048e70182cb10ee2804501860503a20a4208ac5e108e619b40b98dff0f2a1e5c65e875b1c1225fc3498a09019f126c17d8de0810325bc4d482f301a6187c3d48e0880830b2c017803b05560ccc336833102f205cc0bf802d1c06010404080cf022a24ac4748941128a23f42f08dff0f2a32f46ec869312910456165802f00760aac198817902fe033c0408041066605cc0df802d0d26045208bc60b0ebe131a08ac635022a19b408b88e5126a24b449882fb0245045e31a81150296187c08b88ed12ae256c48082f3058637fc3ca8701197a319c116865c822f11bc08b88f112d2126c1d78dd8822f11bc31a81150c161e7c3b084c708820f8408b842b127d045e220849b0856239a067c08100820b2c017803b05560cc40bc817302fe0ccc0168e030d3624cc4a381150d260c92040c2cb005e00ec155804d06610106165802f00760aac1988041009b17ec1974041809a0b2c017803b05560cc40bc817302fe0ccc701804103aa094404080b78196325a040c32b041607bc2468193027e23dc48488e111fa11bc02c869308560be42568b92809b0b2c017803b05560cc4302832e807702042978913010200bc093803a80331fbc00c403d8fd2006201dc125010214bc08b804d019e02dc0898301007a00bc70180f1091a00ec19581ef04160104293805b032604fc47b890911c223f433d846f00b2055c5ca8cd316e504fe29f8961124623bc4a1846f00b204fa0c9c94512ce24941b9890708de04fe1328b8280830104126895e8083010448185311209010629c853f12b900ee08b804d019e0494701802f01e20204297803b016e044c180803d0ae200b41658e0b027e068c0d2819303620184020836711d506c61b1838709fa17020c9c2cb0c0a382c0d88e031462064c1ce839f0856)) (q (ReplayFast.packedGroup 6 0x153e4158673105915163118ce88a570d041a183868a4f2244298888c845b2184159822c89eb1bec64f8200834b13d40d2889c89eb14cc27a451f912e14cc45545058a760e1c44e45039142228c33788a481f703ec42444d789ae20aa27ec3470682005c0058d970bee141a27dc387103913d629888a089d3005c0058c7509cb06d40d944d589aa234a26dc341068602da26bc81b0cfa20a226ac8d10cfa223a263c885114219f4451434f873a00540b6834e897b032c05144b190ce19e443844ad873a0e5c3ac84ae892718040dc436380220e5c1b144838016359419b447d892a106a234cc511bea11021d7c243075d10161e4861687cf1a5c12343e3857a317418f42298a0e08a428043cf8b161a5432643c58dda1e6430684e505090e4e1e7872884730b5411c438d8c4617d4343864883bf0b042f6819b0926077a1c4c39302a212e2197c69b06270b1c144c2771ca5075e314864e81f7216433e885681f3075c07c80fb16b9075e5d08b3e81770adc2f8819f0a820a240eb86f105421aac05d42cb8bca184214ec0ab05da319a14bc2c10bc614fc308426184fa0cda12ec5ed03360a1460e825c849b0adc04285ed0f1907562db864c839b1d0436080bc834f02f462c81de82031a84660409b815a0fca047c08f02020b2c0e6809b13f628f4510867d03aa27f40d382030499075633e85570f2a1c0414941cd947a026c4fd8101011e288414f8a3f0cfa069c0e689c114420a7c51f867d034e0754126c26713e90756510829f147e19f40d3852f0bce0afc0ea8a33040627f4174861f18a21c1438486ed0f5e0a14272863a83ab096c68241cd947a11a429c8263146628e439289f4834f084415f8ad703aa09ec38889c10f320f8a04dc08f144228f404d852f057e0e2451f867d15ee069c56b81d504f616cc38889c10f3214fc29c81cd146628e41538c20834f14bc133826d13ea270416481a708f9026e080808f147a288415f8389147e178433e860d0f4231e412689c1059237040d3809111be059404d424d857e0e2451f867d04da075656b847104e227d2080c08f147a28840808a3f03aa27ec33e85e1057e093430741cd839a1bf451941cd9c0214c44e08a3904f607341c6424d8cfa178449f82bf0f2e1e843ad8c79049a237c2198a2508ea38244fe820304c1093633e82bf0f4231e43cf86ab02b6093414b8a25083a289c6fb80831b8209b44e041d5947a023c49f810103aa28fa130c9f504ce11c20eaca210cfa0afc1308a2508ea0752130c67d0bc2344c15f87970dd60a1c042843311bd040649f808f147a288415f838913f604045128433065e10cc20e88df144e082e0568404820324fc51e8a21011e0e244fd85e7057e0e4c378873f0d961ba4380808b0d32084457b829d078a11ac2348daf1382289c13d8ad7062a0c4c08080d107ce082c4fe8d03131a098421388de8417082c16f43e78c3618a416f89fc8713162c34c8635042212d415f88a50c0227a4666864913820e244fe861b0bc614fc174819305bd0cbe0ad88de859728fc14fc485053b1a6464841fd8b1e34420e3c1650179058e3368c90811f07f44ef84ad13f6071c1658a3d011e1e8463c879d0db228845168681057e0a7c16b89e9127e270437e8deb02c628cc0cc831b0a7e0a740f2429f947a28845168681053d07f60e38a3d095a27ec04787a118f22884516868103fa0a7e3528af685270ba462841fd85ae24fc0b181fc838f071c4e08a2d1442237c0b48a3d095a27ec04787a118f21e7c3558681057e09b418f829f0185071e5168a2111be05a451e84ad13f6023c3d08c790d02071c0d389df03fb09ac14b41c7895a27ec164828f0c0e112a04dc31b052e0bac12d832f13e9023e5108a2d0d020afc4528b7f144a12c446f81690c1e184c2f1852f14660f9c4e08293059206ac047809b038e07f21f3c2bf0c1e178c51985e1147e184c2e486070a7228e439284d513ea0bac1318505063e02b43868a270e020f9c60684830bb912c651082bf145a1a045bf8e03144912b651e8a2d14421a046898a21145a1e8463c8a3d0d0212b40b58296895b28f415f87a118f21a040b5831b05d60ba44fa89fd040609ac4ef44a9890e142a24cc3cb143d1236056821a890718a44fe44778be20a1222fc26705d60c7a1f1c9df0506182412d845f04fa2884689867d0d0228fc51683c5946617f431a89df0b0e229425a8699071319242418af30c4e0e241e2877f0e760ea41f1447185d60c62234ca3d0a7e27ec0cf878a88cf38043ce86d903d1117e51e89fb033e14fc2f182c3190a07a222ec299053a0c7c6478e0084bb09746f9445b838614ec0f244559bce0404365870688930d74583444385461d2c209410382020d34081436781a60d9a0d6c19f0359110615b8df0885b022c04387c8885717c40cf8598832b07140ca44199c96145a202c5e719490a6e33d847305350ff60558d7087df360c64680be87d30b1c19940c7818e003207dc0fb166d0f5e17581c10576356a1e9c05916f10efe2218cc308910ebe66d8c091c1908e60e48238872b11743138490869b020c1a64371803e2bca1a9c3b908b6117468d8353080a0e641d08d0d0a3e136c0078370854b0aa415281468727022c143438f85fa0dce17f820e86df0bf460f436b838a16545ff43698bc632aa05ac0b51515) (q (ReplayFast.packedGroup 6 0xbac0a5809c818b0d1c1a1889f1962207204ec39f002e083c3178c690612125433282e50b26034411d812d0da21b9a048caf70cfa0c4400883970fe21734305809d101a0bb4048887f0c5e31a4184871d092a128433280fb00c622e42c9859d015e13540e282e501a21cbc0a5812b0d9e099c0624091813a2bdc188867d073e005c16e861f028217240a382bb0566135c43680911b8208320a3caf702a21734305880d05da00441cb8147061a379425088b9015e056c420827105be1c1435381bf0e9d056e57b860b04221d620a3c5cd02f620341888011072e051a0a8c5cd02f62034305831100220e5c2d0814781f6018c39741418c3e0c4457b867d0c16027440682ed057a054c05581410d4e04be02b859d0b4213540e280fa80af06fc57b8347068614b426a81c5038603ec26b830d1bca09d424a825900ae04bc1b282de82832bdc33e809d101a0bb43828c50813b2bdc30585cd062219f41a1830f02e2175c37084a5034619042d0887f1172135407d89ef038a02743ec82bd015a1a9c3828de701a2039e3a18140813b2bdc2e6860b094a0c3c0588743028d025e57b867f0cfa0c44005801501da063c04180e70716173430580e9012e1f6404f8c09057a056c43f82e9013a203418785d7083a129432085a11172135407d80ad038a318204ec0ab06721c1435d80be812f03b457b867f01ce0e2c2e6860b01d20c44041867d028620340a883bf05da025c210886d013a22e41598df110fe02bc37486eb0c5e31a463386cd0e1e1c7424a812f062e08cc07d43bf82a2020c4578c0908ea21fc17480d308a90e2e1c58437087a10fc472889a8717020c0768af7068e002c1a280151aa6027c2188435083e18943ea83bf116a314c2a582bd02b6208c056887b1182070c05f82e918bd039e076800b002a039c1c58c751bf10e2e073808315ee19f41888347068a1734305858f09aa100c219841d18a61f6445c887f057a056c05682e9017e1adc3808c670672071440680fb0b42175a04ec08301da002c00a886d013a0acc6f886e90e020ce44068143861e05d40a1434d861e383a073c0ed15ee19f4188839d0722002c00a8491014a027c63a85cd0c1622bc074858f08ea1354076839100160d0c21d84270196131c45c835d009e039a0c7c34d031e18dc0768af70b9a182c074867d0622185c1a186ef0fde1334217838b06ee131a377c8e1083a21b421988b90fb2056c056824c8c6f03b457b867d073a0e4424888af08ea2eaa0c7c34d0f76238c29781ed01da1ec40c78af70a96156c2a888e70c7218dc23a8863115a207c45582b31be2134c0cf8e5b0ddd239e1c8800b009e2ce2472c617115215441a588be91c70d340f680ed031e185c1a188e3087223946318bac91c703b43d8818f06c22eaa3ddc34d01da1ec40c787bb11c62eaa472caf70cfe226c4308897087a0acc6f884250f9e1bc444c815b0d56026a471c0ed0c2e0d0c1b0847501ee22cc21c80e9112e2e741bc8b9e8f770d34076818f06861eec1b0847501ee22cc2a5855901d210944568897173a0d7445347bb81da1ec45d5434d8f7607b40768af70cfa0c4430b85cd0c1603a41a687ef11c222bc04385c9198e1814465834b0876131a470c341068a237e30384088fdf03b457b85cd06220e741c8834100160d0c24884cd086610bc3ec84c702b6013c5a047bb81da2bdc33f87bb031e10b421e8867011622a23ddc67d0622173443680850116172421988ae885b10b443180850fa1063e218818e8f73189444a88930ce2222a3d8c39d0722123c21884908f3718042a247518f361d423d7c4330f9903a61ce801501d21b84072460b8c1619f433b88da8f171e2c43747ad868e0d0470e4741868e0d043a044e5802e002c27281ba8f532bdc242860119121e6a3d3c39f002e09ec3b2820e8f371e6c463867711851e6e340867911b11e46411868110511e3641186791059105e1a38341090a1cec20b877f917e1a04465473b8e7622fc33c838d119d1d9618685a10dc51d861ae8425116d1d7e5be880e8eb718142844759873e005c38e862f04191d3e02e82588e8700441cb805d00be16845be473b868e0d0439d47418bee1544280473b8bee1422399c09f03d91cbe0aa805914f11ca6055872581120fba0c7c39d0bf2063a249c017001617f4249410d83421e2a085c10b021a0cd46eb82fd00f51c2e1c8800b009d1c2602f80e28dfb017c07186f78722002c13080508dcb02ac10d46e1894a31a236fc39f002e083210ac6df04291a5e13e82770411163e1a383430b1d1a1e41588a3119a25dc437459f8b3e1a1c463866f11891a1e33a867b11b5167e46b88d90ce2230a0e7c011072e073a14cc269106507a61a383430b3e30120f1c1e90532078a1e8c3d103360674434463d86822b6231dc5530aa2131a313cdd310dd189631288db0cf22312312c67f0ce6231a2e6c5cd11ae1a044624619904619e451a882c8c2f0d0457441eb858a07aa305c8d90ce6235a2edc34106862fca2ebcaf70b9a19f43398b7d11b1173e57b8893112219bc33d889516fa222a2e6c67d0cfe230a2e4c7d90cfa1f322c8c39f002e394c2c883328b8702dc44d4599816e22122c8c2fd041d163e2ce85248b130a9c6154583868e0d0c46a8caf105915c61a38343111e32bc40d456b870e227a2b0c3871145) (ReplayFast.packedGroup 6 0x3c212fc39f073a002c00a843d0bf633a431982fd17f61cca12ec77306d60a24425423b8c2e0d2c1f585e90016005421e8c75084a1f3c43080a3113202241f28233175907d615b861706961ab436081f5013620d40a582608467139c26f85d10afd06f632980190c2e2bdc3dc8431110e024604e8439111a018e1a588848033185c57b83110032194c33987b90c1610e4218809d114622c41a588cc80330c4457b801911b6024446b8063119a06f429785310b1e13520dec01911b62bdc048831111ae0afc03188cd0bc606f40a9876b0f2a18420dec01911b62bdc04885cd0622235c15f8063119a06f426384231176178c5be880f05da02bc37a8af7068e0d0c0df81690a5a135c26a855d038a171413a80fa837b235c30b8af70a7a0d2c4588d490f2a1e843b58c4d02a62df44078d67110206f420e88ba837b02bc6b8815b95ee0d1c1a181bf0a5a13540e2835d01f6104c24a8de482a7164c2d0859d01f613540e28bfe80c7018c57b83110122006446d81b109aa173446b82bf02a6056c26b8169098e0c342d0866916fa1254250880f11760bb41ae80af0885018e57b83110122006446d81b109aa173446b82bf02a6056c26b8169098e150c008839701f6098c0f382330b262df44078063037908ce36e87a10da61dac28b85cb0c2106f630b834300b206d61bb8a82836315242c741698386070426a81e901f5056e57b83470686155465884d502b6071407d85a10eb209d42c385be82b7235c57b84c7068e0d0c65884d50a6e05a40d8815b116106c629b85e50c221e543b58c4d084e22ec1ae851b1952164c3af418f86ba22ea0b4c8d715ee131c1a383431962135429b87db02b622c416587a1088e0d0c25081a318d2203c1fe888082b715541a383410c06141c0cc81ab0f15054e1a083431cb1024604e8019119a185c04888c50872228c1a584311161024600c88db012e234c4668617068e0d140a9855b0ab220ac451834b116210dc2fc87db18a605a4048888082a7006446d809711a631d443782b30256228c21a88b102a23304214843f0ba622ec3ed877d015a05a442c83f305d6071462f415190de233400b800b105606e40d8412b98ea233430b801700160dd41a588b10bf233040dc8686812f152c2c7409183860ba421b87db057a107c45d80ad18be081a01dc5f902a1006657b8347068619fc04b8091003200ec3f686250b4a1c7404e88c10ba622fc660882302560aec0e185350ab2226c472842b10ce05461668d3e8077006404b80910c2e10c404e843903d2051c212830d0b421c745be86690ba6186c3178495087a330401d814105da054c40f88ad0fa2054445341538696209446487d7116e054615d81c3015a0d74221403b903a225c44e87cf113221d444f82bb038617ac05683e505d206f200cc0970122185c00c803b086205440a98439013a051a0a9c617084a2df41a6861b087a10e404e859302a6207444b889d113216742f583e50af2227a0a9c59d02b60d2c429882511921f5c45b82630a76054a0adc84d103e22b43e8851f114e098c0a9c0ad07ad054630b81b50872051c1a685d31981051e45288cf069622ca01dcaf70cfe185c1a383430c4a21440d182eb116a00ec0da8ca10ab632ec65888bf10ce17e446082b3115207141a5889b087e1f540568dba80772bdc312882302560aec0e082630a5e152c2a88559118222fc44d835d0f261dcc36e81e68033025c0488af70cfe00643128851100e00ec4118151025704ac45f809d828e02720a8c2630a5e156444d88e5086e1f5405583d6825713744118017001631d42c781b910ce06c4460403b85d62bdc33f8617068e0d0c0da8ca10ab632ec65888bf10ce17e446082b3115207141a5889b087e05443ea4019812e024430b8347068610e400c8211013a00ec218812b1942156c658843d02a615dc1be884b1002227c43087cf038a0acc0d080ab0555054e45588531012232443487d705d6071415981519a3202ac60a412b812e024421880190422027421c8617025614bc2a581511156214c404889d104a2324212825f0576070445b80af07ca0d7420887490db2079a0a8c5e90aee05441a5815282a320744258151113d054e426881f115a054612f82bb0382067426986d48257025c00c82110122027421c8617068610f463a84310256357c452881d109621842c782bb04ba14d444f412b915620243eb882510d2054c055819b043502760da855109f9006604b80910c2e005c0058011002a10e404e87e10fd2051c00c834b08621faa04ec097012210e404e812a828f161c3a0412b8c2e04b40a3843d0255051e008839700c6185c0da843102821cbc429834b10990506404834b100504b6008839700c6212c3978800825700441cb8063068604ac3e387fb02a62f72095c3430e5e099c3e087f7084a05944028abb015a0de41eb409d812e024421c8011072e018c1888617068605ec096809d0ff220d4095826700b20a0453e412d8872052c30b834310961f1c3fd842502560af4176884f040e2054355826d0e2a0c5a04ec097012210e4008817b02960e5c031861706860bac04e88010f82109409582bd100a081c3fb80ad0d6e0704633412b8ab6357a04ec097012210e40bd861715ee0d0c1338059013a1f7445280ab14fa2a0c13d837907ae153a04ec05904ce))))) (q (q (q (ReplayFast.packedGroup 6 0x540e7812b02ee05f40728c090fe904ae57b859f10ce1fb43178d67057205e40b7871d0b3a1f5440384f510a22304055882300b20bdc0e28265046d040657b80490cf603b409582fd039e0404076800b0722077e02781bc839f0bf41f4412b8722002c076804f15ee012433d812b10f606f60e78b88825703b457b80490cf60e7c00b820f05fe0fa409581018b3e219c0808cf8825703c40bb817f025616842658414825721c440887dd010a0bcc23441018572052c1a1817303461f5410588b4809303c400c889111b20c0c02482c7066600640a8889080930064448886d020204ac3f8870b10da005c005827d04fe210441481b30092066c5a4412b84b605e43ec827d04ee09fc4208857105207040ef4101803222444368011072e040409587d9088202143f8816f00ba0232095c019112203c446c830319ed040600c889101e22364181810119ee1f62080c0f111b20d0c08080ab015a20340d188b882031bc4355886d056e052c06140f180322bdc32980f10b3e04043378891025621b40c7814b02ee05fc0be880d0fb21fc4055824c831f0cdc0a8c39f002e1a5a095c0f100322bdc080866f1122194c2cf839f002e0b1c095812306de083a095c2c715ee19bc1cf839d002e00540a5817702fe05f440680e50fb21fc4055812b10fe0bf434b83328257187400980d306ce1c1c24e86cb1172040c23a841d115d040657b80f10ca6167c00c839d0722002c00a88930256054421d810102ee05f402780e509221fcc04f80f282032bdc07886530b3e00644498101073e005c0c78bfb19720bf413e820c831f2bdc07886530032224c08082c70b3e0544095839d07220e5c24884d10846375c2594151825622c400c889302020b1c57b80f10ca6167c30b850306962334302813f17f605440bf833482a318140058015013e3202095c10101e2235c00c889315ee194c2cf8dd10fe604ac217850302a209f413f870b108620ac024854314e1054632980191126040430383e9027f0e7c1ce82fd027d04ae57b865301e2167c217865301e20404303801911260b1c46b839f073a0d1c1a1812b11a632c40f4854919d220ac42c88cd0c66070417e836904b60cca095c50d15ee194c07885030b3e0e7c1cb8343025621642d38595161e10740c7412b8032224c189810181e2235c00c889315ee194c1a3834310de0ae40a88cb111a6040429785550aba23342818d490f2a1dac1b586fb10b1040607888d715ee194c1a3834302a232c4469859f020222c421785030a6e0064449827f059e21bc2f382b9025606fc0ff4151820222c407888d710de179c15c8af70ca6167c1a1882b02a210bc2818543083a184445d879d18da1b6446981e90f1221620a8c82b020222c4078886f15ee194c2cf8151085e20ac466852f11ae0ae4281855f1a9207a43ce88590db21e220a8c52f020222c407888d710de179c15c8af70ca6167c2a4855311a6140c0e1812b8866107430887db11761e54056835d0ed6319c32b851a820303c44378af70ca6167c0de88d30202054441581f50aa604aa0fac82b11ae0ae42f3852f0c221e5c37588cd0abe067c21d857f0fb5054657b80f10ca6185c2aa855d119a0d2c2814101837a21bc00c88930ca604040fa81f8820306f4469886f01e2235c57b86530b3e0d0441581510a72070c080819903360cec2c38842820321bc15c85e70c221e5c375882b0d0a361412d810083f300644498af701e2194c2cf82cf04fe07e40cc8337029605dc0bf880f0dca1f6a0fac39f072e07d413f81c90b4e17120fac2a7002e004414481d8837b03c446b886f0bce185c1a38341068632c40f481bd105621642a481c104ca364c2b041bd868e0d0c658882b10de005c00588cd03720d2c29f819f11461534568412b8a0603c446b85e7022e1e7436c81c30a720ae400c889315ee194c2cf83910016116c64381990336096c4218587045e32e402741018032224c04580890fe61f6c0bd833681e3194c57b839d0722002c1cb801501e2040421f84390ab210d43ed8429118a31d44588489117612ac43780a3092e02b404482b718162ec43a684c30479040604e80f1119a194c30b839d072e0d0c451834b025622c40fa854b083e231446988bb0956125c1ae8b0881e302740de865315ee19c407888bf0862097c21e809d10d210e444e84311156002c00a83430fae028c04481010a9623243b08a92820310c445587d7011222741a0834318c903c630e8af70ce206f416986530c2e0e741c8834100160e5c00a85e901e210fc21c8559086a1f542148c751152122445a84ab10ce028c1f2808904662ed45d98655093a0d8431c8bb71772201c3f685ad0eb903c657b8671037a194c1ce8397068603c40f081f5115210dc2fc841f0faa091c08088b50956152c41180ad11820b041ae81c319f62c243b986590dfd07d60de86530862097c21e843110c607d40cc81a1033e20dc40f827d0ab607ea0fac431084a229c0058015014602741a3834303ea207c13f855b196222b4299835d175e10b465c87ea83eb218c00b800b0686076c0dc8acb12ee0d742a588ac83c3226c218889681e3187457b8671037a0b4c329861707d60d2c44d823b0a5e152c2ad889f103a097c43080f1084a2262078c19f056a070c57b86710c2e0d2c44d825d0dba07d40f087cf04b6) (ReplayFast.packedGroup 6 0xae4445805700c622240d1841b084e1ffc20e82ad0f9a221c3348641196e168426a86e9032a03ea031caf70032012407888950026217c2f68891057219ec445805718d221cc03184c70c3e01c404285cf028616842ce80d101f61354178853703260b82042c0710032224457b804901e22254009885f0bda0ae433d888b00ae018c26386170ffe10cc443834b111a06c426a835d0a6e304c654407195ee0064024801310be17b444882b90cf6222c02b8063098e185c3e68071110e134442f834309020ffc3f3808506ee2ea2038c40b07d6111a031c42309a22224235843b085e1f344438089196e36bc39f86f080af006457b88910cf6222c009885f057217b40788895092a128425288890ffe02bc03188730c3e015c3e68071098e034c605809481a7006444882b90e8a1bac65b8095885e221a038c01911220ae40318873015e2bdc038874d0e9635c43cf81691b0614bc29b857080e3006444880af01e2225430b841306ba0de444786a90b3a056a031c0af0032224457b80f1112a0d1c1a2862f18a6359c38e85930b3a03ec26a82f7038a1be415187710e96363c605888d0c06221a02bc01901e2225457b88910cf6222c2508889094a1ffc05784950026217c15c8433110e302c64e87450e9a14bc11f8d710b1e144426a401381e2006444a8af7068e0d1402b88910bc219ec44580630fce01c46748c530c3621cc04a888901be125425287ff01a6004c057814d0e0a1f343a384331816221a06fc01901e2225402480571122178457b867b1116018c07480df01ce1ffa06fc345068e03c400c889500e2314c02b88910bc22bdc33d888b00c61f9c090814f01a502561a2834701e2006444a807118a6015c44885e115ee19ec44580630fce0d0c0d184270ffe034c0a687cc80e3006402480571122178457b867b1116018c3f380f1112a185c1ce83910ba6181c302834d110e124444687ff08ea0d2c263842309a2222424a843b015e103c04387cc80c700644488af701e2225406f888700c6131c211888900e2174c302834d111a1ffc05781010b1e135421d85270f9a0b1404a82ca820300644488af701e22254297855d09ae0b0c3088095993a1e5424a876b02a6198a038c891098e108c4448ce90c3614ac297863b0aba153444684d709aa134c161823f00e1018e00c80df110e224457b80f1112a185c1a3800b06ea0d2c031888d0b1e181408a84d5033206bc0d585371066135c04a816910921a142d0825b0249037e1a083450132120446f40638032224457b80f1112a185c1a3834506962234302855519d2314c26b8873022e1e7436c806319921f32031caf70aaa135c0b4801911220b0c29783410d5207943ff81990b9e16a44bd40578032015c01dcc750c2e02742ac803b00c6223202bc01918ea156444280190fce012430b839d07220274081888d0f9a0d2c44384311116123c239815d157901260788019073a0e441a1814b0092037c44a80571116025c447810302021f9c0c2848f08e6068c05d888918ea156422488848203006406f8049013a223430b810118ea00ec2ac806380c6221a080c0190092037c02b888b0206052c42f81010175040e04e888d0c2e10dc443834b087e221205dc85f013a223430b800b002a1f3405d8887014611bc1a58089110a15642148bb31112139c24640bb813a22341a083450bf210d42048cc1110a020c05d881a8203006406f804900ae027444685e901e2225404b888f073a0e4424484370bf210d43e68cc1110a0adc40d853b0359015e00c80df009210944448101099a00441cb817100ba05ec218861715ee002c00a83430206043c0518c7508722e2444285b700ad040e218888702f61f342f5814b03da217c15b82510135040606f8019009210c444385eb084a22240a587e708ea10f43f3888707ca1f3404381cd07e1037e024839d0722037c218817d092205f400a800b02fe027c1c8804f073a05dc07280f303da1f943f587bf01122a3a06fc0f1073a0d141cb834301be0ab41818301118e2044257841b0ea622f206fc15100920b4c199405795e618e41bb8b068093037c0a880df15ee012433d80f100320d1c1a08011112a222c08087cd058a04ac43980570b9e05c418784a5069a164c2d0859d0b6216b466b80e90292174c07d84d50a0202a417881c5111a1be43b88d8e80af00640248af70cf6222c08087cd025621cc30f82c501e2225406f825b02961ffc05582f3025e015c17980ab058a0a8c3558102825f164c2d0859d01f6135402c857a825703c400c812b1129040657b80490cf6006444580f1112a052c0ba817b01d2302406940df95ee012433d80f10032037c44a888b020204ae2658c6882032bdc024867b0032037c44580f1112a052c1a188730202173c0d181750b42167444487cd01f6135405682c505e2071469782a28203006406f887315ee012433d888b02961ffc069817b02021f32081c2c50185040605582c50c3e040435b80c2820302ac17980f10032225457b8c6700ae16842ce80fb032a1352069c015073a03ac00c87ff10e6187c57b867b11161f9c00980d30e0a1c1c365810308ea221c3d782f301e2006444a8af7015604bc5ab40df95ee012433d8011072e040409581cf0b3e1fb4181816f00ba037c2d0858904b1073e1c8800b02fa077a095c0f1073a)) (q (ReplayFast.packedGroup 6 0x25c12c83050c1a023c173830b0f2a1e843808c79029d04be0a6815b010200642d785b50cda15542ad855d0a5e076c024812f018a228c450889d02560afc269860d0f2a1e8463c818502d605540b2889b10021f3c348843302ba023c44b88990c3a0f943574185857e069c22f82e70dc6212a097c04906862b6c0a6815b010200642d785b50cda156c2978347068632c4024812f11a6234409582bf0c1a1e8463c818502a621520c2c8d1057e00643368470825f0d04024818506ba006433685550ab614bc09782eb033a01640ae880d0346069e15f831f0e221e6430685e10bc623320d1c16b02aa059440384270f810676175866d117222ec45b85e1057e18343ca87a10ed631e41b5831f117a05ac34888b4825f00642d7866d0ab614bc024819d117222ec42785e1057e072412c860d05ce04ba0cec081003216bc336855b0a5e01240ae87b30dc6215c42c87fb0bc20afc17681550c1a064e647831e82b7020400c85af0b6a15542ad855d068e0d0c6588049111a223c442815b02ea06740c98153109106761a0834317da13ac5f7419386820d74444815d0ffe01640c2c3771701057600c8345068605720bac341004a2b620adc55d110a0d1c1a18cb1111e00642da855b00920d14008839702b6009402e85db06ba22240aec0b90836132471e415b8aaa22341a383431962223c269855d110a156c44880190b5e19b4297804902b622241ae8d950f2a1dac62685150a3208d40df82a11092104c04b82590616225424e87fe82b715744428347068632c4447855b112215544468081003216bc29780490f66056c3e681eb0f2a1dac371884906d6225434883e11115056e449839d072210842138489110e222c23780ee829b020400c85b50aba01240ad814d110a05740378a7a82b70d040128ac8829b053404080190b5e16d4336855b0aba01240ad88a102ba099c0b4c15310ad05761a0834317c60ddc5f0415b8ab604ac29782bf0c1a1e8463c879d0ece166c2aa855d068e0d0c658814902a6211c42a885310960b2426984ef0696353c426415383921ecc12c414f8636151c0aa87fc829b020400c85b50cda15542ad852f068e0d0c658804911a6235c46684d3057e178c30687950f3a1e84380876718f213bc012814910b2025c10188db0a8e22020a4c26708be01b45bb4081803216d40408149009208845c441498092050e1a0802515d102060f98199003216d42aa855b0aba14bc1a38343196201241c88341001600441cb80511712009402f805d16020c840a188c9113a20f44468081116d050e00c866d028620fc42088431066134c2f082bf0e6213ba0a1c341068615dc44988d3114622ec040c26b01010126024813f84f60e7c00b8da0803300640098892827b004c07888da825f1e8463c8318819309e469e40498092004c2dd80c882570d1c1a085df0bd2178428488ca824b049464380ab1019049664388c30fb220340ab8c5a822f05940568c5a818702b40b280c28193032408ac341068602dc27d40c98092004c2dc8115068203240cc833b0092004c1a18363016e0e1c44e8057043a044e1a08343070e0cec05b889d02261b1c2b28cb2822b0d0406481990676043e1a08343016e0e1c44e819d106903261c880c9184a012400983410b72043c3d68e2306c611e4089c341160204f4539410f8192002c3de40c98092004c1a3834106862b4402b85b30b72149419d85051191015e29a8541068e0d041a185b30a4a15aa024c347068620ac08988cd00ae043c0648ad10a6a234c29285b30091032602b8113119a032446b81151055043e02b8113119a032446b882b021e04560cf8626821f032446b855900ae0d041a188a318aa2b2a02bc1130192235c4158017001606640dc81b7059a17ec14880570106096c30a8019112609bc087833510b2052c06581c1034e1f6a02bc0c911ae005c089800b037206dc0cc88cd105631d4336825b068e0d0c2d9869f0d4209c429288c51126216402b88d305d605ac29a86d68227032446b8347068217dc0898115045214042dc84e8822b03242a888d68227032446b85f7068e0d0409340c990560454089811710b20704336825b068e0d041a185b30b7216ec6e185010676234c2ef81990a72032208bc113022a0d0400b800b0b7209c42dd87ad03660cea089c019112609dc00c889301e2236c181811510560b0c12d83470682005c0088859009207046b386651102174c178812704fa06c40cc8e2303b2234c089853901521bcc1fc41159056096c466811510b207041b44115905604540e181e911a50456466882b0a7e04543368e010f3a1b64161825b03cd045600c82771125043e181813e82031a443a140fb8bca36ba074c6070639039e29e81ea819f19c406740df8bca045a069c69d13c502ee2fa83e6815f0c0c62540138c6a004a04bc2750ec902560048d4a8037006c24f404980260d041a185b1016e1582009c0130092063a048c2770df9021613b833680e30f4441288170342204a02bc1c103862152009c0f10032185c44a801310be015c04e80970206223444787cd056e01c41a58533110e17e4660881b038610aa038c01900ae01c444581030f9a004c1ce8391110a10d42448167017501c602b801900c710c444380910c2d015e00c801310be17b4078889515ee0d141a188910cf6) (q (ReplayFast.packedGroup 6 0x2ee2c98623068e0d1451a859d0bba205441385fd0bea07144128d8f105102ae08a81430cda004c05d882302e220a41f5800b002a14bc0c7814b02fe05dc0be87c3013e1fdc3ef82c5010e02ac64b83ef102d02160088397010a017a0b8c617013a10e40b88824817719b430b86751052027405d88250ab205c61a5881c8287004c34d8af68103020424d87f6827b22fc46188670bc60532067c26d02d62f3a024c8cb0a722322009c049011a012400981428103125424b8149104100661a08343070e1662009c171010201241a38341068615d4009866d0b6a16ac08a8387016e14941368269113e228c44288350d261a8c3508587114a226c4508191113a178470084d30f2a1e7465e8767019e13b44008199033e067443040138aea02040248013003204f4415830304d20994421885907d2161c0f4886f119a234c15a819f0be214d426981c309da1da436e81e482e305c4040804906820d0c0b481a7034a004c00c813d11460c0c1c3854d0aa6156429788d3119a235c0e183e90bc621bc0cf8684834b05c40248169068e0d041a185b50b560e1c292889f15b6069457041a7905604542da8012834b144c5724171809205c4012808c83470524222419d8602002c00a82c7051e0a34198875d0c0e031c04f408f811e2ad20adc1af02b506163e88165110d05d6461893b10a105c6024863c82d30d041a186be82cf179c0a6415d868e0d042838c2f0a01056e1a383410eb5054e03a8a668257013c5c4408f80da29f2040c12b011e228c1a18081068202da0a7c88b10a21cbc403414d85722e646894149868a0d0c05c841a825f0e741cb8133095d031646c84971185025e16282bd1121023e040834306820e1c040808f025e076c0248011072e136c0628885012e164c2ca85c1109615d40e481490472306402e8259060a088a0a4c7cf1996059415e88a10bc21c5a04bc08f025e012404084db110a0bbc32980130cda196c3da86eb03f6025c0cc82c9045904be0248081011e194c1678097868e0d0c658839f00220e5c0fd81ff0392017c2d38b89185e1702047c01301020d041a1808f0d2604ba047c08f002602041a181db00920d0404b814b02921a3c348852b029a05ac2e1414d8ae222444428537064505260a581db06820d0c44a858302d60c8c463869f11b214dc1c388a4812f023c040809706820d0c097c52b0291025e040834106860e1c04b80130d1e19b404081db00920e441a0800b068602dc5c480c5110a212c450805104ce0bac68281a5034d023e00980810092002c008839700be023c095812f029a16842e08d4b03f6046411185970cd505361a08343029104be1a08343025e052605b88a4825f0e5c008805d00be1a4411c80f08257020429540f181e205940b3888a81e31f340b587d4811f0e5c008805f03920b3c0ff40818102023c078855d059e01240958b8905fa0cc400983910682002c1a2804f186a336408381791b02174c2048d088257020407882fd059e0124008839700be07246a28330811f020407882fd0aaa156c2978347068632c402483910682002c46988d7119a023c33685b50b5e1a4c46d8d950f2a1dac1b58859039209641018175004a014410b884281e3012436f812b0b5e16a430b801301e200943d388da8257157404082cf0aaa156c2978347068632c4047866d0d461a4c095812f11a6235c4668881118a36543ca876b197a0dac6df8dd910b2125c4078321117504be297855d0ab61554040808f0d461a4c0958049025e0c9c16786a30c3a076c008839702920314450889d1136053402e88010dc6033c42587b70ede0daa0a6c0170016004400a875d02e600f414d87ce829300441cb8ad700de052402f805d026a0724669414986820d0c0da8b8a825f02041678049073e005c1b98330825722941f088c6811f020400980f1193e236a040c5550ab615742978347068632c4024839f0722005c00580190cda16d42d78081011e0144095883d107e210441985e3057e18343d08c79029204bc106414980160e44028834100220e5c02f882f07662ccc2758148825f20d40248011072e0c14371802500ba05742ed835d107104ae1cf8341002e08540128d56811f020400c85b50cda156c2ae8347068632c40248011072e05340ad808f004a017c02e820302ba04ac46988a3025e22ea095c0250a5e04ac0a782bf0c1a1e54380829310fa21d40978878829f009446888a1117204be1ae85da811f04bc0a6815b010200642d7866d0ab601241a2834304ce023c15982bf057a21b446b88570fb216040e4809704b2067425688af11b20ab4406841b03de22e2047c12f029a056c1338081003216bc2ad804902d204bc0a6815b04ce020400c85af0092023c0a98858811f0124040814d02b604bc133808f003216bc2da866d0aaa156c2978347068632c41c8800b025618343ca876b197a053c0ae819d10aa214c427818509a60d743298ddb0a321a9424a81bf171207dc0278171054906760e48712830b067442d414f8a5e006433680810ab616d4095860d0f2a32f4024814d02b604bc133808f0b5e053c0c28097033b1a441f08850830b054c42d414f825e05340ad8267010200642d78049068a0d0c6ed849502a61fec24e884f08360aa4157408f803216bc2da866d0ab6157429788a31142212c09582bf0392) (ReplayFast.packedGroup 6 0x2ee24b828b0cbe202c2ca87fa810b052c05d82bf010a21a4467877718d6378a05dc86d11b221fc15987771862151a042c14b057e178c04288d510d61ddc57983c50e21021615f814b01561e5c3d086eb18f2032442e8d85010602141a788770afe1f2a02fc02f15ee004c3448695008200341a383431116224444a805f0b1608bc0cc80bb111a033c65889e9111e217c29385570f2a1e5c3b587010dd60dac6c288490106080c08e887301a23002067c00d111a066457b80130d2a22441cf80170926206c0eb82c31c02083c3ce81e90db2366444740bb802600341a383410bfa14742a983e11109017e006802f15ee017c2da801880bf00bc57b805f00260e7c00b81d70419017e00688330026005c00585fd0c02190c0dd8212805f0034009839f002e19b402f8751192200ba02fc0131946004c3368ad701fe32440068299103500b6020800d002600b405d866d0a8a1d4407c805f002619b400685450ea2042c65180f90f1a027408284bf019d041600988bf01fe0412085cca3002e002c6488d96820b2f2c0cf8dd310cd03fe133826d0c32205207cc09d0026328c0068017001600ec42f8103103622340dc80f101a7067c55940bb805a004c1a3834501a6010408d80d115ee02ec0068013073a01ec34a8689112221fc46c82e90c420b8c38187b50cba125406280f3829222e2069c6290bb902ee01680c715ee02ec08c40c985d20c6a052c49502920292063c609016502ee0098041001a03c404982d70cda02ec0b5888710be179415c8d130f2e1bac08f8083050d02ee009800d01e20b5c445886702aa344c40387970f4236943758c7910f61c641358de3107606642c5822e805b010400680130bbe17f42fa8601023202ec016866d0c86047c04180c702d622fc433813d03320684117883a818f223442f814d03320684117883281770034448816b118500b600985f5001a2bdc3a88119005a222c02fc31515ad00be51a8208805b004c0088397098628d402f802d005d01060068041031603c408c40b3801a004c2a287508157178c298860c80830e7400a804101ca01ac0988b88808300340208d070fce1fb40b58118808315cc02040a59112125c44a4081810220b2020c013001a061c6a885230fce010456b826d04ce1f7c3f182d503920ac2020c39f002e367a006c39f002e0e3c0a88391001601040278013001a1a740de8336801b05441c8800b0082013c006806b865601dc08c400d82a20034009806b1152029445980ab0d360cca055c32d05a62bdc33a88ae814b010403581f1001a1fac0a8801300221a341ed833319f2165c09980b301fd01ae0088397015601ac05280ab008202cc0c18135072e0044125805e8167002c00a8d0e815705441c8800b008204aa052c1510722002c020804f17120d041a280130bfe1024009815107220e7c1a383970c2e191c012409f8c7e1772020c041014a1b7a020c0130082027c00883970c52037406440a79b4a0832052c041014a004a049c0930109029634d8260813f0104009869b0ded01060098391001601040288cd90d363242042c5ff01210106009869b15ee05bc0bc817d001a01042ef85ff0bfa17d445487d1115622bc33a88b3146a327c426881f04ca070429f81248083004c34d8af702de05f4006800b0a8a010464b8091115222cc33a88af19460274042827d0b1633ca042c8a915ee22cc33a88af00e21394042409186820d142438408810b0e741cb84af1152200c459849b159d0106009869b073e005c082811101e5003600980170156076c0208601192e37b4163800d010a044434d8c910c9a161405340858082004c6f6839100163724008804100260e5c1978708801b004c0208c9707d60e440058397002a013c04f800d018e02cc071404181760fac009839100160054048804f03e20294020808501f21a6c1cf80170fca02243df82d10246324410440858082002c1f58015012202941c8804f00261a6c04281448083004c34d83eb017602440f8839f073a005c00a804101a61f9404487bf02e60394079cc910651034e020800b07d6005404880a5017607c41c8804f073a10b40b980e501e5010600583eb002a024405280bb03e20e4402780ab002600441cb80410fda034c02e813101e50106009800b07d6005404880a5017607c41c8804f0156034c009869b15ee00441cb805f04ee12fc020409180261a6c00883970216024419b410b80260e44005816f0216014466c8c9082170e5c008805d0156076c0058013002e2e2413e81b302ee113c53140d383b6005c0058b8904fa06cc0bb8a8c8193017407140bb87d6004c1ce800b002a1a7405d817d090a034c06484830236342c08540bb87d6004c005801502fe325c05d809f055a00320bfc00b01560fac0098015014a05fc0c88177031d064634e8261099a32420bfc0130d3a05fc5f2418f83b6005c00581b307d60054052818f0fca322c3df418f83b6005c00581b3085a2a320bbc1db002e002c0d98347068201c42fe81438b0a1422064c0130d3a05f424280d30906047a05dcc970d3a002c00a8bfb183e05fc04f40af83320d1c1a0886d033e066c46588410bfa1482055c143015619b41cf801701920b3c2c840ab80260d1c1a280ab105a188c057859d01761774413876b0bfa17d43008795104a20a440b85311b05)))) (q (q (ReplayFast.packedGroup 6 0x219c159804115ee0f3c34488c3118e179c30787950f421c0463c854710f63694101880710a2055422f40418026002c1c8802d02c6014201fc01300160e44016805102c6004c57b868902d600b4009803f0092174c314807100ca237402084f900bd0196009800b072200b41e7805080bf183c68986130bc614bc0ae8868809300fc02a801300160e440168051009e12a432785df0bea012446e816b00be080c038831f0e221e64307804080bf2374032805f0e21019618f845f05de216a02fc8dd0f321aec30788af10da1f6404481c6808321b4020887e80af22bc4568531115501261368267007e01541c8800b005a013c00980510952193c2fa85df009214bc225855d102a020441688290406077440c4049805a0154009800b0722013c01f84a90c9e17d41a08343070e112a01fc055009200fa02ac01300160e44016858b00a101260b5801300160e440168051009e0f3c0248055008221b202ac62900e205ac15f84f9014d0126009800b072200b402883cf0c5201c430d816b068e0d140088397068621fc42e8883057e344c3ca80cf197a32c432e8495092e02d443c403f82d6004c0058391005a0144027839d00220e5c32785f5007e21b446c804110fe3694101805d095e203442b80590936099c10e8b8480830acc46c87770e1a32f46df8dd9092a0314079880c807f177c0b582bf0c1e1e8463c803f00e20c6a01fc2bf02d6004c1c8800b005a013c049860f0f4231e422f8051068e0d0c6d2820301761fec658815904da2052016c02d00260d1c1a18041007e17f42fa805515ee16cc2dd8689009101560ed800d002619b43a88a3519220a0201fc041007e00b4009854500aa07540068af706820d0c00c8387016e19e44524055802615141a38341068616cc2dc85bb0d2a1404024c52500aa015c024405586860d1c2d985bb0a4a0d0402f805503860e1c05b889e80bf076c00b800b06c606dc0878ad080ab16ec2dc866d04b600341a0834300ca052c00c8387016e044c452819900fd0106016800d002601042a2813f10361e3402a4041805a00340098347002e002c1a185fd0bea1804020888d1036217c13d8cb1106606ec44781a10a4e2b442dd81d48083004c2fa802d00821e4402acaf70b760452020c39f002e368c016403f805a0034009839f002e222c01f8041029603c40af80b10fda369416b809310f6219c017882304f60832017c25b002600441cb805500be0b64017405f801a222c46180b31bbe1c6202ac8a90be617f42fa8067117d0106006888b005a004c02f886700aa177c2fe85f5117e01044118067833e019a020c27b04ea20ec42882eb0081019e461825b0a7e31f40ba827110750156006888b0566096c0098545118e0bbc18b87110dda019c02a8af70ea2328c04e8823117e067c23b40678b16161441d8c03117d017e016800d002618042a2805f0b7216dc57b8c750ea1017e0098601001a222c016864d00ab151446382ef04b60d1c1a083430cda16cc2dd86950a02149446188bf0122230201fc00d111600b40098011072e0174403815505da00fc3148055029e080c02f86010c96075a02fc83b068e0d1443380410bbe177202ac0130c520034445880705da05541cb801100ba0d0400b800b030e062404982d71152219c2f98041107609ec1388c910b1607f40dc88510b760f4c45f40418566096c1a38341008100fe006888b100e055401f4041862e1c443768c03050a22fc0cc85fd024d00fe00a839d01d600fc683807b0fd900fe006888b100e0bb4016825b0026061c0c4834f01260b5c04188a910ce17cc15984b9050d00be12780e2805b00bc57b802d0082004c1a383430d2a1a2402f803f00aa32c40338ad6814f024c689860f0bca218a033c00d00260e741a28011072e1b7c6d28189095e024c05a826b00cd024615f8193015501c617782e91105015601f8013005a0104006839f002e015416b80a70311019e4208845106e1fe441c82bf05150156020802d005e017c01f805500e22bdc00986890d2a00441cb811d025e024431480dd00cd0246020811d005a0e7400a834f034603aa038c02d0016005425e4055802e002c0d98af700261a2434a814b0bfe02440418055010a01c40b388cb11b217c43bd4085868e0d040a14055906209ac56b403f805e2bdc0098695005a0104006839f068e0d0400b858b045e01542fe851d02b606a40eb8553041e02140c482db007e02e41258b88810b00441cb816d00cd015600980410b1608bc0cc805f005e2bdc3448695005a052c1cf80170016021424981b903ae193c107861b03d2026402a88cb11a2236441481c30a6a0bbc1368d9080ab0afc064805501a21e7406786d911aa36644164055857e233c41288ab019e015204cc0990121034670080ab104d033e17787950f4232f463c865d063e09b404040c9857e208c45f853f04da119a042c0130b1608bc0cc802f15ee1a541a38343196227a404288c3117e219c460853118ad021600989e9068e0d0c65880410b1608bc0cc805f005e2bdc3448695005a052c006839d072e021431480dd03ae080c2858189095e177c10080bb10ae234446c880d04ce165424d8bf0817700441cb8345073a12bc05a82bf0c1e1e543d08cbd18f2032405d845f10b502ee15f82ef092e02ec32f88ad0b2a2132064c45f109d) (q (ReplayFast.packedGroup 6 0xd0c465889d02ca19dc05b81470a5e1a2c2a288090e520102024c03b07d600640168617003e004c1a38341068a0d0c22385f5194602742ee81710c360aec136803f02ca012444e88b7016e14bc2a5811703862322024c34b0bde22641f282070d6e1af435786d909be13840f1403f8f9e0d2c3eb403b8032007c21c8423087600ec15e82bf0fb100ee00c802d15ee007c009803b007e17f402088cb0fae22dc0b28677015a026c46787250d6e1a2c51a852f1012214c2c78195119100fe00c802d15ee004c1a38341007e19dc46585850aa6140201fc0130a8a00fc2a988ce808317f43008868807f004c2a2802f119d00ee1a08343007614bc1c3403b8bde006400f8013007600fc04580890f7e1f6414f86110f8a1e5c3758c02807f00ec04185ef09ba007c0098017001600fc43687d90c02021c3f8829f192a0a5416481b6807f00640168af7002619dc308879f0d5600fc02088bd0f362192020c0c3003100fe00987c90f361f7201dc5ef0032004c01d803f0c221e7c35580490a8a180443280410f9101260168af7003219dc45e87dd008305944cf403f803200b4009886d11721f643008165015a151405f88d90d721aac177873d0e2a36bc2358c91108209ac18b403b803200b40098283007622e43ec8165015a086c0d080af108220a42c5827b0aba171a01dc5ef0c221e5c3758e06803300b430b801f001a004c0318891007600642ef85ff0bfa1804443888d10be0d2c15c8885084610ec30888890f9a1e5c05680890e7a327439280fb092a052c23584d080330034016801f00c6224400c803f0aa622342f1855d10360b0c2a6888f0026151444a803b15ee10bc211843b0c22221c44487cd0f2a02b43b58c9d0caa333a01fc019001a00b400f80631122185c0098341068a221401f881b0aaa22341a5888708fe102420e8433010622243e680ad012e3264073403f801a0064442803f111e00b400f80631122004c1a0834503b60b0c2af80850332116c36d86dd0d561e8406f888708fe102420e84330106222406087cc807f0034016801f00c622441a3834303d232c42a488491036223413281c10bc6364a00cc00d003100ee006802d003e018c0098347068214bc01d85fd0b7900ee29788910a4e223429f8570805f004c1a38630805b004c34c801f808200bc006801f002619b430b802d0ea222443118545146a31fc2ff860110922234443885f0696221401d803f103614fc0cf85d4807f007c006866d0c2e004c01687510a8a17fc44383470c4631fc446834b110a180442f8891146a21240178343196215744478527038a360c3ca876b048a363a01dc88d11220d1c1a1825b04ca206c658855d111e16fc29384d3038a164c20c8d82805b19b400985f50076003400f80c7112200bc445802d00260e741c880170016122c3f3843702c2062c0748ca30e82217c0dc881b01a6223201dc00d003e004c651881b02061f34005802f0e8222340168017002a121c01d888710be06e40518c70805f00b4009839f07220d1c1cb8646803f0104006802d00260e7c1c88347072e00fc243801f029603c418a816b02aa0b5c43388070c8e36940588ad710f60124017813f10450126579861700260e44612841709d62b1a00fc03f0082185c0168013073e0e441a383970c8e2bcc0248ad7003e012c59f8c25179a13ac20b401f95e600b400984870c2e0e7400b800b1b12044400f805103da328c3a0838d0f1a06e4258873b033e2d22028caf30cda185c00f802d073a004c2438d89001a005c00587a90ea2188c63f877f09c613ac5af850f16910126020800d002603fc1338ca30ea228d4428868110ad00fe009802d073a0e4424585ff007e003402085450ea210dc0c58ab6808300b40098347068a2bdc322809e807f057c0b587ec805b00340098391001600b40278051007e180416b809913d215140788041009201540eb807100b21f74459882d057a09b418f83e30e22020c3cc81ed16fe236202cc049007e004c300854500160e440168051009e010402a81d700e2056c16b800d01e227a402e87d5104621ec45f826d00b211741b4405d8026002c1c8802d00a2013c01f86010082012402a864f0c3615140eb807102b60b5c00680f113d2026402f82bd00ba033c43b88ab103e0a5c02c405f8f961f0c13682bb063e1c3465e8dd91b7e1f0424a849702921f4a02ec01300160e440168051009e00fc300804100920154327861b0a8a075c03882d7001a03c44f482bd019e2dfc02f826d00b20f8c02e887e80bf010457b8013007e0e44005802d00a227a441486150229016615e8345068609b418f83e30e221c3404186bb197a32540f682071b7e0aa423e88b880930104009803f0c0215141c8800b005a013c16b800d01e201444f48099111601243e688871036225443982c100b21edc3cc86bb16fe02f4448805d810607b201fc00d007e004c02e889500aa1a24326405d80160e4401680510026162c006803f009221cc42f888b0026193433680590f6e1e6402e800d0c2a006202ecd131121016631082f50ca6376432e80a50ffd0126006888b0026002c1c8802d00a2013c1cf839d068200441cb86291b4a080c0fe805d0ffe2124446815700b229e40838c09112a12bc6738d4b09362e345cb84eb16f500fe009800b072200b4028804f007e) (ReplayFast.packedGroup 6 0x44576800915e6000c228803f074a0cf410e8735151e03d41f68013158e00a44dd82dd15ea1eac36480508027114419e806506a21c8c38d85b31c922bd2008c00915ae000c007c37114cd002656b800f0012000a007c00315ae0164040805906920036200821f07ee0ec403e800f0b6e354468187871b623882005c3d9005a1e3a002c597000a352a004c3c30456014c6178349020e004a003c1070266119407280071a55000e56b800909fe000c540801d15f6002461d806c801300740018afb14d2002457c807300d22ae4540800d00922be40068069150201cc55c878115f22bfc5818513070e02dc0348a8100e62ae4005872716022bf426683b10b72136458284bb145100360348a8100e62ae42d88b030f02002c2db8b00801701cc55c806915021c9c57e800b0d062a92005cac90432158c0398ab9067e0eac00d80a1152100260018d251969000e694801d009e2bb41dc80150e56038c008800d099e0024017800b067e004403f8a5b14e22974022803506f6007c537810914be04a403c84570752090c2b789bb14c600842d98027080a1cdc3628003031a036a004c01109e215bc12183b907f60e145c785b3099a0d5427b80091a1a083c6668488802b0164236801d009e005402c801d15da1a0c1dc8af307f61334025401595da016457a8aeb0ac6299c02b80150f022b1a00ac2411c4a1a0c5518aef07520f343bc801515e1015e1208e250d06065c5638aa30432158c19f83a915de0f3400d87790eea13743d28a8e801b335c00282550b620ee41fd84cd172231bc00683a10ada12242fe85b30c91003612b87a3077209241ef8d8b0b4e16cc006400b8016028200fc3b9003d012e03e83f71aa2038424440318ac6114461c80ed184e08441e583a70f1e15f409080310d8601743bc81ca803b007456b40439cba036200ecae900e2015c27f8057003a019c229401d80ae11b4575805b14ce11ac0258043067e015c12087811c4a2aac57a8ac7003a020c57987630432018a041c0570482389457784b7078e0eec2db83b115e2035c004837b064a0d5202dcaeb00ae299c0218131078e0cfc1d3846b048201f40308e2500b60e641cd800f18f608241088af315ea2a3c26285630d6a0ed2040c13100f901c6574804f9a4a015a018c04f0061015e6948058809f013c1bf836d08c601c2027c04f00ae0dfc1b6866100e101fe544806914e501f612083b1001e016a03dc3c9096e387a038cc0707ea36e2036c06d1571019e2d8804880cb0eb423d835080c71ac41db405f982e38ca01ec03d09310176603835907d60dd417d40599ad629fa006c3990019013e235804e80af0f540e840499a4a012202ac38106a5014602281d2804f009c53b404f89822b12018c4c1157d00be6248a6a802300bc00880e3156e01dc018808e80230044017c5670e56337c007858d005d00462d68b890786159c112809505f2014c2d18107002100c64f88d648023004400b400b8222032c01883b9080e01f42668651001613ca025caa301ee2bb2024c3df19ae1e8c0078039026204dc1d74041820e089a00fc56f003d004e6b28009045615a400986b2807f13fc53f403d86ea35d201dc3c108b20f7400b402f84a6082200ac2190029002e0058394805b002c07e401f80160d7a00cc00b1add005e00583a2801b129c006401587523042009c3290ba61764622401193720832006c00b0c5a18ac333400b803200b457b801f001a004c008800b087210bc21d88af0cee22cc3458a3502021514401884d0bfa180439788ab10c6132c0c08b43053e167441b80570219002e0088019005a007c25a800d00260d041a1800b086210f4651809d084a07840c287d1103e22ac45380b704da1504056854b18b6070c456400b802200640168af7003e004c1c8834100160d0c00a88af112e19dc459868b146a040402c8803109a01242234015803200b430b801f00260e441a08345068617fc23f84330a8a1024041801502ca00bc00b80bd186a1b0435587a10e2a02dc01d85850c9900ee00985450032059415e852f007623640f588ce80770d041a18c4700320bbc03a8316805f0064016805515ed005e0b28bdc802b0064016804115ed00461f58019005a185c57b801f007600fc21e8427005e00440a3867711420d2c46540118076004c00f803f087a006400b800b002200543458a350a8a177c300804b11422004425812d10c20afc176826702f60e2401e404b803e04040098a350d160fac0168617007600fc21e8427005e00641c8834100160d0c1a5814110a6012639784cb02f62d0c02780b70b622e22017c0130bfa1514017804b114900be00985fd005e15242aa8085033200640168af7068619dc45c88a1105223441f282bb04da05a422d835d0b621b4c5878c4d0caa103201fc03b003200b457b801f0092109402c803f00a201063ec86770fb900fe1f58019005a185c57b803f0082051c1a5867711410166016801f00260d141a18623194d014600c802d15ee004c2fe854500a2015645086771149014600983450bfa00bc2a485550a5e02140cc8019057a00b457b801f0686012c33b882911a20594136845b03861b4c62d829d01522034251841a8097004c2fe802f0a9215542a2801911b220b446a85e504da070c6c9404180320af41f5802d0c2e2bdc00f80130682))) (q (ReplayFast.packedGroup 4 0x17426e872b0027002457a89f915450046002800300ee2adc72f80050006017c576800500060ef41ee800100ee2adc7128c27040a005c230844d0032002467f8c3901da017412d85751a361702007c00115d5002e2cb813907ba00dc01c804300c10006000800c800f09cc5784001860e001c002800304b600242ba8a750b82002c0038a6f0f1e0014001825b00d604c452f8457008e0f246908231024200241d48381189e14a4205850d070603343c1878500021b143ab80d500f603b4536805519c1001e18380068017001400180770afa2984183857d184e04ec54e8d2100122b0c0188abd040a00ea003c0050006096c0048575000e1702004caf300121c840028ae8800f0e0460385490a510016003806f000a001c12d802514fd00160028009000e01dc6aa8ab6800b003c003806f14fe00241e18c3500162bb40028377151e351c38f87390eda2bba005caeb000e096c004800b0119003e7198006801b2794003400982a6001e0038ad706b611b40714007800e002456b868318760162004c00715ae30ec56b80030692003c0068058800f2b5c001800900222bcc5768007098a2bbc25b8013154601040838ac709d600fc022833d043a34cc39a8af5151e1d8c38d8022802700fc0268755151d001e56b80110026001c551401395ae) (q (ReplayFast.packedGroup 3 0x2aa419f804700162c4c22b872b0b822c641c28d750e59002e002800300be001c03b8ab701de397c0008005000601dc55b805f000e03bc71282310b2e00cc1ee8b07001e0f8400483bd00562c642b183930032144c1ab8b14800f003c25b800d15de00140018077156e397c0028003000201dc55b800f097e002c19f83dd1872041c6138211077a00ac00c82210012004c1ab80068017002c588400f80120014001800100ee2adc67f8c39020e309c10883bd00be0ea4007833f001a004400a8b131552011c22b872b163200f43964015800200140018077156e30e4083800d0022003c19f8cff01da309c10883bd1556) (ReplayFast.packedGroup 1 0xa2ba4002800300ea299c0008005000601dc55b800904b60ea42ba805f077a309c61c8211020e33fc00380ef160e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21862 : (runProg 6 (evenMask 217) (s21862,get4 s21862 0) p21862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  intro h4 h8 h30 h68 h85 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5985 u4 4) u30 30) u68 68) u94 94)
  have u89 := (R (R (R (R Z5986 u4 4) u30 30) u68 68) u94 94)
  have u59 := (R (R (R (R Z5987 u4 4) u30 30) u68 68) u94 94)
  have u123 := (R (R (R (R Z5988 u4 4) u30 30) u68 68) u94 94)
  have u40 := (R (R (R (R (R Z6831 u4 4) u30 30) u68 68) u94 94) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s21862 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4216,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1041 u68 68),Z5674,(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R u108 Z2157 108),(R u121 Z2979 121)⟩,⟨⟨(R Z455 u89 89),Z4508,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1248 u72 72),(R (R Z6738 u4 4) u68 68),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2368,Z3283⟩,⟨⟨(R Z694 u30 30),Z5081,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1585 91),(R (R Z6845 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2588,Z3589⟩,⟨⟨(R Z824 u72 72),Z5250,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1847,Z7108,Z1847,Z1847⟩,(R Z2779 u56 56),Z3818⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4284,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1127 85),Z5716,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u108 Z2253 108),(R u57 Z3118 57)⟩,⟨⟨Z508,Z4580,Z508,Z508⟩,⟨(R u27 Z1374 27),(R (R Z6767 u4 4) u68 68),(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2414,(R u120 Z3308 120)⟩,⟨⟨Z724,Z5108,Z724,Z724⟩,⟨(R Z1632 u30 30),(R (R Z6876 u4 4) u68 68),(R Z1632 u30 30),(R Z1632 u30 30)⟩,Z2626,Z3637⟩,⟨⟨Z901,Z5322,Z901,Z901⟩,⟨(R u101 Z1901 101),(R (R Z7191 u30 30) u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u120 Z2841 120),Z3864⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4360,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u85 Z1177 85),Z5796,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u108 Z2270 108),Z3192⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4656,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1402 27),(R (R Z6789 u4 4) u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u40 Z2450 40),Z3439⟩,⟨⟨Z772,Z5158,Z772,Z772⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6936,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2663,Z3715⟩,⟨⟨(R u27 Z941 27),Z5381,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1940 101),Z7301,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u120 (R Z2908 u104 104) 120),Z4056⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4432,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u8 Z1204 8),(R (R Z6716 u4 4) u68 68),(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u101 Z2313 101),Z3240⟩,⟨⟨Z660,Z5057,Z660,Z660⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z6825 u4 4) u68 68),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,Z2551,Z3538⟩,⟨⟨(R u8 Z792 8),Z5181,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1788,(R (R Z6990 u30 30) u94 94),Z1788,Z1788⟩,Z2700,Z3762⟩,⟨⟨Z1011,Z5474,Z1011,Z1011⟩,⟨(R u40 (R u8 Z2029 8) 40),Z7502,(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,(R u57 Z2947 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4232,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5679,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2168,Z3052⟩,⟨⟨Z475,Z4524,Z475,Z475⟩,⟨(R Z1331 u25 25),(R (R Z6745 u4 4) u68 68),(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2376,(R u120 Z3292 120)⟩,⟨⟨Z701,Z5086,Z701,Z701⟩,⟨(R u91 Z1592 91),(R (R Z6851 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2592,Z3596⟩,⟨⟨(R Z828 u72 72),Z5257,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1876 37),Z7115,(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R u120 Z2793 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4304,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1134,Z5769,Z1134,Z1134⟩,(R u108 Z2257 108),(R u121 Z3138 121)⟩,⟨⟨Z512,Z4596,Z512,Z512⟩,⟨(R u91 Z1381 91),(R (R Z6773 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2427,Z3326⟩,⟨⟨Z739,Z5114,Z739,Z739⟩,⟨Z1649,(R (R Z6883 u4 4) u68 68),Z1649,Z1649⟩,(R Z2644 u123 123),Z3649⟩,⟨⟨Z922,Z5354,Z922,Z922⟩,⟨(R u40 (R u37 Z1908 37) 40),(R (R Z7239 u30 30) u94 94),(R u40 (R u37 Z1908 37) 40),(R u40 (R u37 Z1908 37) 40)⟩,(R u120 Z2886 120),Z3874⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4380,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1184,Z5816,Z1184,Z1184⟩,(R u108 Z2274 108),(R Z3206 u94 94)⟩,⟨⟨(R u108 Z598 108),Z4676,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1422 91),(R (R Z6796 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u108 Z2467 108),Z3449⟩,⟨⟨Z776,Z5164,Z776,Z776⟩,⟨Z1712,(R (R Z6948 u30 30) u94 94),Z1712,Z1712⟩,(R u120 Z2674 120),Z3721⟩,⟨⟨(R u91 Z967 91),Z5401,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z7364,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,(R u57 Z2915 57),Z4072⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z4448,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u8 Z1213 8),(R (R Z6721 u4 4) u68 68),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u101 Z2322 101),(R Z3262 u123 123)⟩,⟨⟨(R Z669 u69 69),Z5064,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1554 27),(R (R (R (R Z6829 u4 4) u30 30) u68 68) u94 94),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2558,Z3563⟩,⟨⟨Z796,Z5191,Z796,Z796⟩,⟨Z1801,Z7031,Z1801,Z1801⟩,(R u101 (R u85 Z2736 85) 101),Z3783⟩,⟨⟨(R Z1015 u4 4),Z5494,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z2112,Z7563,Z2112,Z2112⟩,(R u57 Z2951 57),Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4252,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5688,Z1095,Z1095⟩,(R (R Z2194 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z497,Z4544,Z497,Z497⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z6754 u4 4) u68 68),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,Z2380,(R u120 Z3298 120)⟩,⟨⟨Z710,Z5095,Z710,Z710⟩,⟨Z1606,(R (R Z6855 u4 4) u68 68),Z1606,Z1606⟩,Z2598,Z3616⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5282,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 Z1890 101),Z7134,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2804,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4320,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z5776,Z1148,Z1148⟩,(R u108 Z2261 108),(R u121 Z3150 121)⟩,⟨⟨(R u91 Z544 91),Z4616,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6777 u4 4) u68 68),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2433,Z3372⟩,⟨⟨Z752,Z5135,Z752,Z752⟩,⟨(R Z1653 u94 94),Z6895,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2649,Z3668⟩,⟨⟨Z929,Z5361,Z929,Z929⟩,⟨(R u37 Z1912 37),Z7278,(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u120 Z2892 120),Z3880⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4396,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),Z5854,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u37 Z2285 37),(R Z3210 u94 94)⟩,⟨⟨Z618,Z4700,Z618,Z618⟩,⟨(R u91 Z1426 91),(R (R Z6802 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2485 u104 104),Z3465⟩,⟨⟨Z780,Z5171,Z780,Z780⟩,⟨Z1737,(R (R Z6971 u30 30) u94 94),Z1737,Z1737⟩,(R u120 Z2684 120),Z3746⟩,⟨⟨(R u91 Z977 91),Z5407,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z7430,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4088⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4468,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u120 Z1231 120),(R (R Z6727 u4 4) u68 68),(R u120 Z1231 120),(R u120 Z1231 120)⟩,Z2342,Z3267⟩,⟨⟨Z675,Z5070,Z675,Z675⟩,⟨(R u27 Z1564 27),(R (R (R (R Z6835 u4 4) u30 30) u68 68) u94 94),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2570,Z3569⟩,⟨⟨Z807,Z5205,Z807,Z807⟩,⟨Z1814,(R (R Z7071 u30 30) u94 94),Z1814,Z1814⟩,(R u101 (R u85 Z2745 85) 101),Z3789⟩,⟨⟨Z1028,Z5545,Z1028,Z1028⟩,⟨(R Z2140 u44 44),Z7680,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2955 57),Z4180⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4268,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1114,Z5695,Z1114,Z1114⟩,(R u108 Z2201 108),(R Z3100 u123 123)⟩,⟨⟨Z504,Z4560,Z504,Z504⟩,⟨(R u27 Z1364 27),(R (R Z6761 u4 4) u68 68),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2389,(R u120 Z3304 120)⟩,⟨⟨(R Z720 u94 94),Z5101,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1628 u30 30),(R (R Z6872 u4 4) u68 68),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R Z2618 u59 59),Z3620⟩,⟨⟨Z883,Z5301,Z883,Z883⟩,⟨(R u101 Z1895 101),Z7167,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2829 u56 56),Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4340,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u21 21),Z5782,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u108 Z2266 108),Z3172⟩,⟨⟨(R u91 Z557 91),Z4640,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),(R (R Z6783 u4 4) u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2438,Z3433⟩,⟨⟨Z759,Z5151,Z759,Z759⟩,⟨Z1657,Z6911,Z1657,Z1657⟩,Z2656,Z3691⟩,⟨⟨Z933,Z5376,Z933,Z933⟩,⟨(R u101 Z1936 101),Z7288,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u120 Z2900 120),Z3885⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4416,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1199,Z5861,Z1199,Z1199⟩,(R u101 Z2304 101),Z3221⟩,⟨⟨Z643,Z4728,Z643,Z643⟩,⟨(R u91 Z1430 91),(R (R Z6819 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2529 121),Z3512⟩,⟨⟨Z787,Z5176,Z787,Z787⟩,⟨Z1763,(R (R Z6982 u30 30) u94 94),Z1763,Z1763⟩,(R u120 Z2690 120),Z3755⟩,⟨⟨Z985,Z5447,Z985,Z985⟩,⟨(R u101 Z1997 101),Z7447,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2939 121),Z4112⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4484,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1238,(R (R Z6733 u4 4) u68 68),Z1238,Z1238⟩,Z2351,Z3274⟩,⟨⟨Z682,Z5076,Z682,Z682⟩,⟨(R u27 Z1571 27),(R (R Z6839 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2583,Z3575⟩,⟨⟨Z815,Z5220,Z815,Z815⟩,⟨Z1821,Z7085,Z1821,Z1821⟩,(R Z2774 u56 56),Z3810⟩,⟨⟨Z1037,Z5611,Z1037,Z1037⟩,⟨Z2150,Z7765,Z2150,Z2150⟩,(R u121 Z2975 121),Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4220,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1070 85),Z5675,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u108 Z2159 108),(R u121 Z2980 121)⟩,⟨⟨Z459,Z4512,Z459,Z459⟩,⟨Z1307,(R (R Z6739 u4 4) u68 68),Z1307,Z1307⟩,Z2369,(R Z3285 u56 56)⟩,⟨⟨(R Z695 u30 30),Z5082,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1586 91),(R (R Z6846 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2589,Z3591⟩,⟨⟨(R Z825 u72 72),Z5251,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u108 Z1852 108),Z7112,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u120 Z2781 120),Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4288,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1128 85),Z5758,(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u108 Z2254 108),(R u121 Z3132 121)⟩,⟨⟨Z509,Z4584,Z509,Z509⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R (R (R Z6768 u4 4) u30 30) u68 68) u94 94),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2415,(R u120 Z3310 120)⟩,⟨⟨Z725,Z5109,Z725,Z725⟩,⟨Z1640,(R (R Z6878 u4 4) u68 68),Z1640,Z1640⟩,Z2630,Z3639⟩,⟨⟨Z914,Z5324,Z914,Z914⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7193,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u120 Z2842 120),Z3866⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4364,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1178 85),Z5799,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u108 Z2271 108),Z3195⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4664,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1403 27),(R (R Z6791 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2451,Z3441⟩,⟨⟨Z773,Z5159,Z773,Z773⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6937,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2667,Z3716⟩,⟨⟨(R u27 Z945 27),Z5383,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1941 101),(R (R Z7347 u30 30) u94 94),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u120 (R Z2909 u104 104) 120),Z4060⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4436,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1206,(R (R Z6717 u4 4) u68 68),Z1206,Z1206⟩,(R u101 Z2316 101),(R Z3258 u123 123)⟩,⟨⟨(R Z665 u69 69),Z5059,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R Z6826 u4 4) u68 68),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2553,Z3539⟩,⟨⟨Z793,Z5182,Z793,Z793⟩,⟨Z1798,Z6997,Z1798,Z1798⟩,(R u37 Z2703 37),Z3763⟩,⟨⟨(R Z1012 u4 4),Z5481,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R (R u40 Z2032 40) u56 56),Z7503,(R (R u40 Z2032 40) u56 56),(R (R u40 Z2032 40) u56 56)⟩,(R u57 Z2948 57),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4236,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5680,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2170,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z478,Z4528,Z478,Z478⟩,⟨Z1353,(R (R Z6747 u4 4) u68 68),Z1353,Z1353⟩,Z2377,Z3293⟩,⟨⟨Z702,Z5087,Z702,Z702⟩,⟨(R u91 Z1596 91),(R (R Z6852 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2593,Z3613⟩,⟨⟨(R Z829 u72 72),Z5275,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1880 37),(R (R Z7118 u30 30) u94 94),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u120 Z2794 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1137,Z5771,Z1137,Z1137⟩,(R u108 Z2258 108),(R u121 Z3142 121)⟩,⟨⟨(R u27 Z518 27),Z4600,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),(R (R Z6774 u4 4) u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2429,Z3337⟩,⟨⟨Z747,Z5129,Z747,Z747⟩,⟨Z1650,Z6884,Z1650,Z1650⟩,(R Z2645 u123 123),Z3661⟩,⟨⟨Z924,Z5356,Z924,Z924⟩,⟨(R u40 (R u37 Z1909 37) 40),(R (R Z7242 u30 30) u94 94),(R u40 (R u37 Z1909 37) 40),(R u40 (R u37 Z1909 37) 40)⟩,(R u120 Z2887 120),Z3875⟩⟩,⟨⟨⟨Z272,Z4384,Z272,Z272⟩,⟨(R u85 Z1186 85),Z5841,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2275 108),(R Z3207 u94 94)⟩,⟨⟨(R u108 Z604 108),Z4684,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1423 91),(R (R Z6797 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u108 Z2468 108),Z3456⟩,⟨⟨Z777,Z5165,Z777,Z777⟩,⟨Z1726,Z6949,Z1726,Z1726⟩,(R u120 Z2678 120),Z3722⟩,⟨⟨(R u91 Z970 91),Z5403,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z7399,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,(R u57 Z2916 57),Z4076⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4452,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1215 8),(R (R Z6722 u4 4) u68 68),(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2329,(R Z3263 u123 123)⟩,⟨⟨(R Z670 u69 69),Z5065,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1558 27),(R (R (R (R Z6830 u4 4) u30 30) u68 68) u94 94),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2560,Z3564⟩,⟨⟨(R u8 Z797 8),Z5192,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1811,Z7038,Z1811,Z1811⟩,(R u101 Z2738 101),Z3784⟩,⟨⟨Z1016,Z5496,Z1016,Z1016⟩,⟨Z2117,(R (R Z7640 u30 30) u94 94),Z2117,Z2117⟩,(R u57 Z2952 57),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4256,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5690,Z1107,Z1107⟩,(R (R Z2195 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩,⟨⟨Z498,Z4548,Z498,Z498⟩,⟨(R Z1357 u89 89),(R (R Z6755 u4 4) u68 68),(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2381,(R u120 Z3299 120)⟩,⟨⟨Z712,Z5097,Z712,Z712⟩,⟨Z1615,(R (R Z6869 u4 4) u68 68),Z1615,Z1615⟩,Z2600,Z3617⟩,⟨⟨(R u65 Z866 65),Z5283,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1891 101),Z7158,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2806,Z3854⟩⟩,⟨⟨⟨Z88,Z4328,Z88,Z88⟩,⟨Z1154,Z5778,Z1154,Z1154⟩,(R u108 Z2262 108),Z3155⟩,⟨⟨(R u91 Z546 91),Z4620,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),(R (R Z6779 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2434,Z3378⟩,⟨⟨Z754,Z5136,Z754,Z754⟩,⟨(R Z1654 u94 94),Z6898,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2650,Z3670⟩,⟨⟨Z930,Z5362,Z930,Z930⟩,⟨(R u37 Z1913 37),Z7279,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u120 Z2894 120),Z3881⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4400,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1190 85),Z5855,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u37 Z2287 37),Z3211⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨(R u91 Z1427 91),(R (R Z6804 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u57 Z2490 57),Z3508⟩,⟨⟨Z783,Z5172,Z783,Z783⟩,⟨Z1759,Z6972,Z1759,Z1759⟩,(R u120 Z2685 120),Z3749⟩,⟨⟨(R u91 Z979 91),Z5409,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1974 37),(R (R Z7438 u30 30) u94 94),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2931 121),Z4092⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),Z4472,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨Z1232,(R (R Z6728 u4 4) u68 68),Z1232,Z1232⟩,Z2345,Z3268⟩,⟨⟨Z676,Z5071,Z676,Z676⟩,⟨(R u27 Z1565 27),(R (R (R (R Z6836 u4 4) u30 30) u68 68) u94 94),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2577,Z3570⟩,⟨⟨Z809,Z5206,Z809,Z809⟩,⟨Z1817,Z7076,Z1817,Z1817⟩,(R u101 (R u85 Z2746 85) 101),Z3792⟩,⟨⟨Z1030,Z5548,Z1030,Z1030⟩,⟨(R Z2143 u44 44),(R (R Z7688 u30 30) u94 94),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u57 Z2956 57),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4272,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1122 85),Z5705,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2222 u123 123),Z3105⟩,⟨⟨Z505,Z4564,Z505,Z505⟩,⟨(R u27 Z1365 27),(R (R Z6762 u4 4) u68 68),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2392,(R u120 Z3305 120)⟩,⟨⟨(R Z721 u94 94),Z5103,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1629 u30 30),(R (R Z6873 u4 4) u68 68),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R Z2619 u59 59),Z3632⟩,⟨⟨Z894,Z5310,Z894,Z894⟩,⟨(R u101 Z1896 101),(R (R Z7177 u30 30) u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2830 u56 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4344,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1172 u21 21),Z5786,(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R u108 Z2267 108),(R Z3180 u30 30)⟩,⟨⟨(R Z586 u4 4),Z4644,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1399 27),(R (R Z6784 u4 4) u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u40 Z2443 40),Z3434⟩,⟨⟨Z765,Z5152,Z765,Z765⟩,⟨(R Z1658 u94 94),Z6913,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2657,Z3694⟩,⟨⟨Z934,Z5377,Z934,Z934⟩,⟨(R u101 Z1937 101),(R (R Z7296 u30 30) u94 94),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u120 Z2903 120),Z3886⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4420,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1201,(R (R Z6713 u4 4) u68 68),Z1201,Z1201⟩,(R u101 Z2307 101),(R Z3233 u59 59)⟩,⟨⟨Z644,Z4732,Z644,Z644⟩,⟨Z1446,(R (R Z6820 u4 4) u68 68),Z1446,Z1446⟩,Z2537,Z3514⟩,⟨⟨Z789,Z5177,Z789,Z789⟩,⟨Z1765,(R (R Z6983 u30 30) u94 94),Z1765,Z1765⟩,(R u120 Z2691 120),Z3756⟩,⟨⟨Z989,Z5467,Z989,Z989⟩,⟨(R u101 Z1998 101),Z7455,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2940 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4488,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 Z1240 120),(R (R Z6734 u4 4) u68 68),(R u120 Z1240 120),(R u120 Z1240 120)⟩,Z2354,Z3276⟩,⟨⟨Z684,Z5078,Z684,Z684⟩,⟨(R u27 Z1572 27),(R (R Z6842 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2584,Z3577⟩,⟨⟨Z816,Z5221,Z816,Z816⟩,⟨(R u40 Z1824 40),Z7090,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R Z2775 u56 56),Z3811⟩,⟨⟨(R Z1038 u68 68),Z5616,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u108 Z2154 108),Z7789,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2976 121),Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4224,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1072 85),Z5677,(R u85 Z1072 85),(R u85 Z1072 85)⟩,Z2160,(R u121 Z2981 121)⟩,⟨⟨Z471,Z4516,Z471,Z471⟩,⟨(R (R Z1329 u25 25) u30 30),(R (R Z6742 u4 4) u68 68),(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,Z2371,(R Z3288 u56 56)⟩,⟨⟨Z698,Z5083,Z698,Z698⟩,⟨(R u91 Z1590 91),(R (R Z6847 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2590,Z3593⟩,⟨⟨Z826,Z5255,Z826,Z826⟩,⟨(R u108 Z1858 108),Z7113,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u120 Z2790 120),Z3822⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4292,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1131 85),Z5760,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u108 Z2255 108),(R u121 Z3136 121)⟩,⟨⟨Z510,Z4588,Z510,Z510⟩,⟨(R u91 Z1379 91),(R (R Z6769 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2418,Z3313⟩,⟨⟨Z731,Z5112,Z731,Z731⟩,⟨Z1641,(R (R Z6879 u4 4) u68 68),Z1641,Z1641⟩,(R Z2641 u123 123),Z3644⟩,⟨⟨Z918,Z5330,Z918,Z918⟩,⟨(R u40 (R u37 Z1906 37) 40),Z7198,(R u40 (R u37 Z1906 37) 40),(R u40 (R u37 Z1906 37) 40)⟩,Z2850,Z3868⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4368,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1180,Z5800,Z1180,Z1180⟩,(R u108 Z2272 108),Z3196⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4668,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1404 27),(R (R Z6792 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u40 Z2455 40),Z3443⟩,⟨⟨Z774,Z5162,Z774,Z774⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6940,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2670 u56 56),Z3718⟩,⟨⟨(R u27 Z954 27),Z5398,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1958,(R (R Z7349 u30 30) u94 94),Z1958,Z1958⟩,(R u120 (R Z2910 u104 104) 120),Z4064⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4440,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u8 Z1207 8),(R (R Z6719 u4 4) u68 68),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u101 Z2317 101),(R Z3259 u123 123)⟩,⟨⟨(R Z666 u69 69),Z5061,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z6827 u4 4) u68 68),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2554,Z3540⟩,⟨⟨(R u8 Z794 8),Z5184,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1799,Z7003,Z1799,Z1799⟩,(R u37 Z2714 37),Z3776⟩,⟨⟨(R Z1013 u4 4),Z5487,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u57 Z2067 57),(R (R Z7519 u30 30) u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2949 57),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4244,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5686,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R (R Z2191 u44 44) u59 59),(R Z3074 u59 59)⟩,⟨⟨Z488,Z4532,Z488,Z488⟩,⟨(R (R Z1354 u89 89) u94 94),(R (R Z6750 u4 4) u68 68),(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,Z2378,Z3294⟩,⟨⟨Z704,Z5090,Z704,Z704⟩,⟨(R u91 Z1597 91),(R (R Z6853 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2594,Z3614⟩,⟨⟨Z830,Z5276,Z830,Z830⟩,⟨(R u37 Z1888 37),Z7132,(R u37 Z1888 37),(R u37 Z1888 37)⟩,(R u120 Z2795 120),Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4312,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,Z5773,Z1140,Z1140⟩,(R u108 Z2259 108),(R u121 Z3143 121)⟩,⟨⟨(R u27 Z522 27),Z4604,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),(R (R Z6775 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2431,Z3339⟩,⟨⟨Z748,Z5131,Z748,Z748⟩,⟨Z1651,(R (R Z6890 u30 30) u94 94),Z1651,Z1651⟩,(R Z2646 u123 123),Z3663⟩,⟨⟨Z926,Z5357,Z926,Z926⟩,⟨(R u37 Z1910 37),(R (R Z7244 u30 30) u94 94),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u120 Z2889 120),Z3876⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4388,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1187 85),Z5844,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2276,(R Z3208 u94 94)⟩,⟨⟨(R u108 Z610 108),Z4688,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1424 91),(R (R Z6800 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u108 Z2474 108),Z3460⟩,⟨⟨Z778,Z5166,Z778,Z778⟩,⟨Z1734,Z6955,Z1734,Z1734⟩,(R u120 Z2679 120),Z3724⟩,⟨⟨(R u91 Z971 91),Z5405,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1969 37),(R (R Z7400 u30 30) u94 94),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2924 57),Z4080⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),Z4460,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u8 Z1218 8),(R (R Z6725 u4 4) u68 68),(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2336,Z3264⟩,⟨⟨Z671,Z5066,Z671,Z671⟩,⟨(R u27 Z1559 27),(R (R (R (R Z6833 u4 4) u30 30) u68 68) u94 94),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2563,Z3566⟩,⟨⟨Z804,Z5196,Z804,Z804⟩,⟨Z1812,(R (R Z7042 u30 30) u94 94),Z1812,Z1812⟩,(R u101 Z2740 101),Z3786⟩,⟨⟨Z1022,Z5525,Z1022,Z1022⟩,⟨Z2135,Z7643,Z2135,Z2135⟩,(R u57 Z2953 57),Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4260,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z5691,Z1108,Z1108⟩,(R u108 Z2197 108),(R u108 Z3095 108)⟩,⟨⟨Z499,Z4552,Z499,Z499⟩,⟨(R (R Z1358 u89 89) u94 94),(R (R Z6758 u4 4) u68 68),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,Z2382,(R u120 Z3301 120)⟩,⟨⟨Z715,Z5099,Z715,Z715⟩,⟨Z1626,(R (R Z6870 u4 4) u68 68),Z1626,Z1626⟩,(R Z2615 u59 59),Z3618⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5290,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1892 101),Z7162,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2824,Z3858⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4332,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,Z5780,Z1155,Z1155⟩,(R u108 Z2263 108),Z3158⟩,⟨⟨(R u91 Z548 91),Z4624,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),(R (R Z6781 u4 4) u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2435,Z3380⟩,⟨⟨Z755,Z5137,Z755,Z755⟩,⟨(R Z1655 u94 94),Z6902,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2651,Z3689⟩,⟨⟨Z931,Z5373,Z931,Z931⟩,⟨(R u37 Z1914 37),Z7283,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u120 Z2896 120),Z3882⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4404,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1193,Z5856,Z1193,Z1193⟩,(R u37 Z2290 37),Z3219⟩,⟨⟨Z640,Z4708,Z640,Z640⟩,⟨(R u91 Z1428 91),(R (R Z6805 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2516 121),Z3509⟩,⟨⟨(R u8 Z785 8),Z5173,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1760,Z6976,Z1760,Z1760⟩,(R u120 Z2686 120),Z3752⟩,⟨⟨(R u91 Z980 91),Z5410,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1995 101),(R (R Z7439 u30 30) u94 94),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2932 121),Z4096⟩⟩,⟨⟨⟨(R u40 (R u8 Z369 8) 40),Z4476,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u120 Z1234 120),(R (R Z6729 u4 4) u68 68),(R u120 Z1234 120),(R u120 Z1234 120)⟩,Z2348,Z3270⟩,⟨⟨Z678,Z5072,Z678,Z678⟩,⟨(R u27 Z1566 27),(R (R (R (R Z6837 u4 4) u30 30) u68 68) u94 94),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2580,Z3572⟩,⟨⟨Z810,Z5214,Z810,Z810⟩,⟨Z1818,Z7078,Z1818,Z1818⟩,Z2753,Z3799⟩,⟨⟨Z1033,Z5550,Z1033,Z1033⟩,⟨(R u108 Z2145 108),(R (R Z7694 u30 30) u94 94),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2973 121),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4276,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1124 85),Z5706,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u108 Z2250 108),(R u57 Z3106 57)⟩,⟨⟨Z506,Z4568,Z506,Z506⟩,⟨(R u27 Z1371 27),(R (R Z6764 u4 4) u68 68),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2401,Z3306⟩,⟨⟨(R Z722 u94 94),Z5106,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1630 u30 30),(R (R Z6874 u4 4) u68 68),(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2621,Z3633⟩,⟨⟨Z896,Z5312,Z896,Z896⟩,⟨(R u101 Z1898 101),Z7179,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 Z2837 120),Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4348,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1173,Z5787,Z1173,Z1173⟩,(R u108 Z2268 108),(R Z3181 u30 30)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4648,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1400 27),(R (R Z6787 u4 4) u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u40 Z2444 40),Z3436⟩,⟨⟨Z768,Z5154,Z768,Z768⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6921 u30 30) u94 94),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2661,Z3708⟩,⟨⟨Z935,Z5379,Z935,Z935⟩,⟨(R u101 Z1938 101),Z7297,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u120 (R Z2906 u104 104) 120),Z3891⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4424,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1202,(R (R Z6714 u4 4) u68 68),Z1202,Z1202⟩,(R u101 Z2310 101),(R Z3234 u59 59)⟩,⟨⟨Z647,Z4988,Z647,Z647⟩,⟨Z1447,(R (R Z6823 u4 4) u68 68),Z1447,Z1447⟩,Z2541,Z3515⟩,⟨⟨Z790,Z5178,Z790,Z790⟩,⟨Z1773,(R (R Z6986 u30 30) u94 94),Z1773,Z1773⟩,(R u120 Z2692 120),Z3758⟩,⟨⟨Z1002,Z5468,Z1002,Z1002⟩,⟨(R u101 Z1999 101),Z7475,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4120⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4496,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u120 Z1242 120),(R (R Z6736 u4 4) u68 68),(R u120 Z1242 120),(R u120 Z1242 120)⟩,Z2361,Z3277⟩,⟨⟨Z686,Z5079,Z686,Z686⟩,⟨(R u91 Z1580 91),(R (R Z6843 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2586,Z3578⟩,⟨⟨Z819,Z5248,Z819,Z819⟩,⟨(R u40 Z1830 40),Z7091,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R Z2776 u56 56),Z3813⟩,⟨⟨(R Z1039 u68 68),Z5671,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u108 Z2155 108),Z7791,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2977 121),Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4228,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5678,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2161,(R u121 Z2982 121)⟩,⟨⟨Z472,Z4520,Z472,Z472⟩,⟨(R (R Z1330 u25 25) u30 30),(R (R Z6744 u4 4) u68 68),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,Z2374,Z3291⟩,⟨⟨Z699,Z5085,Z699,Z699⟩,⟨(R u91 Z1591 91),(R (R Z6850 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2591,Z3595⟩,⟨⟨(R Z827 u72 72),Z5256,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1867 u68 68) u104 104),Z7114,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R u120 Z2792 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4296,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1133,Z5767,Z1133,Z1133⟩,(R u108 Z2256 108),(R u121 Z3137 121)⟩,⟨⟨Z511,Z4592,Z511,Z511⟩,⟨(R u91 Z1380 91),(R (R Z6770 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2424,Z3319⟩,⟨⟨Z737,Z5113,Z737,Z737⟩,⟨Z1642,(R (R Z6881 u4 4) u68 68),Z1642,Z1642⟩,(R Z2642 u123 123),Z3645⟩,⟨⟨Z920,Z5334,Z920,Z920⟩,⟨(R u40 (R u37 Z1907 37) 40),Z7232,(R u40 (R u37 Z1907 37) 40),(R u40 (R u37 Z1907 37) 40)⟩,Z2858,Z3873⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4372,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1182,Z5805,Z1182,Z1182⟩,(R u108 Z2273 108),Z3201⟩,⟨⟨Z592,Z4672,Z592,Z592⟩,⟨(R u91 Z1421 91),(R (R (R (R Z6795 u4 4) u30 30) u68 68) u94 94),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2458 u44 44),Z3446⟩,⟨⟨Z775,Z5163,Z775,Z775⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6942,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2673 u56 56),Z3719⟩,⟨⟨(R u91 Z964 91),Z5400,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z7356,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,(R u120 (R Z2911 u104 104) 120),Z4068⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4444,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u8 Z1209 8),(R (R (R (R Z6720 u4 4) u30 30) u68 68) u94 94),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u101 Z2320 101),(R Z3260 u123 123)⟩,⟨⟨(R Z668 u69 69),Z5063,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1553,(R (R Z6828 u4 4) u68 68),Z1553,Z1553⟩,Z2557,Z3542⟩,⟨⟨(R u8 Z795 8),Z5190,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1800,Z7023,Z1800,Z1800⟩,(R u101 Z2729 101),Z3780⟩,⟨⟨(R Z1014 u4 4),Z5493,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u121 Z2093 121),Z7562,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2950 57),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5687,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R (R Z2193 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z495,Z4536,Z495,Z495⟩,⟨(R (R Z1355 u89 89) u94 94),(R (R (R (R Z6753 u4 4) u30 30) u68 68) u94 94),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,Z2379,(R u120 Z3295 120)⟩,⟨⟨Z708,Z5093,Z708,Z708⟩,⟨(R u91 Z1598 91),(R (R Z6854 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2595,Z3615⟩,⟨⟨(R u65 Z859 65),Z5278,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1889 101),Z7133,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2797,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4316,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u94 94),Z5774,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u108 Z2260 108),(R u121 Z3144 121)⟩,⟨⟨(R u27 Z531 27),Z4612,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),(R (R Z6776 u4 4) u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2432,Z3341⟩,⟨⟨Z749,Z5132,Z749,Z749⟩,⟨Z1652,Z6891,Z1652,Z1652⟩,Z2647,Z3666⟩,⟨⟨Z927,Z5360,Z927,Z927⟩,⟨(R u37 Z1911 37),Z7261,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u120 Z2890 120),Z3879⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4392,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),Z5850,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u37 Z2278 37),(R Z3209 u94 94)⟩,⟨⟨(R Z612 u68 68),Z4692,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1425 91),(R (R Z6801 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u108 Z2480 108),Z3464⟩,⟨⟨(R u8 Z779 8),Z5169,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1735,Z6956,Z1735,Z1735⟩,(R u120 Z2680 120),Z3743⟩,⟨⟨(R u91 Z973 91),Z5406,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1970 37),Z7428,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2926 57),Z4084⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),Z4464,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1229,(R (R Z6726 u4 4) u68 68),Z1229,Z1229⟩,Z2341,Z3265⟩,⟨⟨Z673,Z5067,Z673,Z673⟩,⟨(R u27 Z1560 27),(R (R (R (R Z6834 u4 4) u30 30) u68 68) u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2565,Z3568⟩,⟨⟨Z806,Z5199,Z806,Z806⟩,⟨Z1813,(R (R Z7057 u30 30) u94 94),Z1813,Z1813⟩,(R u101 (R u85 Z2742 85) 101),Z3787⟩,⟨⟨Z1026,Z5529,Z1026,Z1026⟩,⟨(R Z2138 u44 44),Z7657,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2954 57),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4264,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1111,Z5692,Z1111,Z1111⟩,(R u108 Z2198 108),(R u108 Z3098 108)⟩,⟨⟨Z501,Z4556,Z501,Z501⟩,⟨(R u27 Z1363 27),(R (R Z6760 u4 4) u68 68),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2388,Z3303⟩,⟨⟨(R Z718 u94 94),Z5100,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1627 u30 30),(R (R Z6871 u4 4) u68 68),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R Z2616 u59 59),Z3619⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5296,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1894 101),Z7164,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2827 u56 56),Z3859⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4336,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1169 u21 21),Z5781,(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u108 Z2265 108),Z3170⟩,⟨⟨(R u91 Z550 91),Z4628,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),(R (R (R (R Z6782 u4 4) u30 30) u68 68) u94 94),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u40 Z2437 40),Z3432⟩,⟨⟨Z758,Z5150,Z758,Z758⟩,⟨(R Z1656 u94 94),(R (R Z6906 u30 30) u94 94),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2655,Z3690⟩,⟨⟨Z932,Z5375,Z932,Z932⟩,⟨(R u37 Z1915 37),Z7287,(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u120 Z2898 120),Z3883⟩⟩,⟨⟨⟨Z300,Z4412,Z300,Z300⟩,⟨Z1194,Z5860,Z1194,Z1194⟩,(R u37 Z2291 37),Z3220⟩,⟨⟨Z642,Z4724,Z642,Z642⟩,⟨(R u91 Z1429 91),(R (R (R (R Z6818 u4 4) u30 30) u68 68) u94 94),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2519 121),Z3510⟩,⟨⟨(R u8 Z786 8),Z5175,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1761,Z6979,Z1761,Z1761⟩,Z2688,Z3754⟩,⟨⟨(R u91 Z982 91),Z5411,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1996 101),(R (R Z7440 u30 30) u94 94),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2933 121),Z4100⟩⟩,⟨⟨⟨(R u40 (R u8 Z373 8) 40),Z4480,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R u120 Z1236 120),(R (R Z6730 u4 4) u68 68),(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z2350,Z3271⟩,⟨⟨Z680,Z5074,Z680,Z680⟩,⟨(R u27 Z1570 27),(R (R (R (R Z6838 u4 4) u30 30) u68 68) u94 94),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2581,Z3574⟩,⟨⟨Z813,Z5215,Z813,Z813⟩,⟨(R u40 Z1819 40),Z7083,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2771,Z3800⟩,⟨⟨(R Z1036 u68 68),Z5574,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u108 Z2147 108),Z7763,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2974 121),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4280,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1125 85),Z5711,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u108 Z2252 108),(R u57 Z3112 57)⟩,⟨⟨Z507,Z4572,Z507,Z507⟩,⟨(R u27 Z1372 27),(R (R Z6765 u4 4) u68 68),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2404,(R u120 Z3307 120)⟩,⟨⟨(R Z723 u94 94),Z5107,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1631,(R (R Z6875 u4 4) u68 68),Z1631,Z1631⟩,Z2623,Z3635⟩,⟨⟨Z898,Z5321,Z898,Z898⟩,⟨(R u101 Z1899 101),Z7184,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u120 Z2839 120),Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4352,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1175 85),Z5788,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u108 Z2269 108),Z3187⟩,⟨⟨(R Z588 u44 44),Z4652,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1401 27),(R (R Z6788 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u40 Z2449 40),Z3437⟩,⟨⟨Z771,Z5156,Z771,Z771⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6935 u30 30) u94 94),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2662,Z3713⟩,⟨⟨Z936,Z5380,Z936,Z936⟩,⟨(R u101 Z1939 101),Z7298,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u120 Z2907 120),Z4052⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4428,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1203,(R (R Z6715 u4 4) u68 68),Z1203,Z1203⟩,(R u101 Z2311 101),(R Z3236 u59 59)⟩,⟨⟨Z656,Z5020,Z656,Z656⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R Z6824 u4 4) u68 68),(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,Z2544,Z3536⟩,⟨⟨(R u8 Z791 8),Z5180,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1786,(R (R Z6988 u30 30) u94 94),Z1786,Z1786⟩,Z2697,Z3760⟩,⟨⟨(R Z1010 u4 4),Z5472,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z2000 101),(R (R Z7501 u30 30) u94 94),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2946,Z4128⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4504,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u120 Z1245 120),(R (R (R (R Z6737 u4 4) u30 30) u68 68) u94 94),(R u120 Z1245 120),(R u120 Z1245 120)⟩,Z2367,Z3280⟩,⟨⟨Z689,Z5080,Z689,Z689⟩,⟨(R u91 Z1584 91),(R (R Z6844 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2587,Z3579⟩,⟨⟨Z822,Z5249,Z822,Z822⟩,⟨(R u108 Z1846 108),Z7092,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z2777 u56 56),Z3816⟩,⟨⟨(R Z1040 u68 68),Z5673,(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R u108 Z2156 108),(R u121 Z2978 121),Z4212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21862 ok21862)
