import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s38352 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3195163) (lf 107763951239210) (lf 155655)) (node (lf 7315234859) (lf 1026930679290298440) (lf 7315234859) (lf 7315234859)) (node (lf 630851) (lf 9298194935630231552044) (lf 630851) (lf 630851)) (node (lf 131407143526599) (lf 7231817312605183361044) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516071190661) (lf 3162443) (lf 107763951566916) (lf 99516071190661)) (node (lf 1515687) (lf 6346436651858344083484) (lf 1515687) (lf 1515687)) (node (lf 12544308438262509764628) (lf 9150621006130030886998) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114718383) (lf 96767761924122) (lf 17114718383) (lf 17114718383))) (node (node (lf 10478164998020038606868) (lf 3187075) (lf 8560181070686570725444) (lf 10478164998020038606868)) (node (lf 68723839311901) (lf 9371909845535072895004) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853203) (lf 12013797484) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 1153006175593005082) (lf 974935) (lf 974935))) (node (node (lf 55528894341157) (lf 963877533915988008) (lf 1071984262045859944) (lf 55528894341157)) (node (lf 106115557171377) (lf 8265096200508301541416) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585337444088922204) (lf 114361826730044) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457101795695841518534718) (lf 1153042461624369244) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 873787397950718084) (lf 3457321) (lf 891820483057057834) (lf 873787397950718084)) (node (lf 12819243183) (lf 1135024766928781398) (lf 12819243183) (lf 12819243183)) (node (lf 1925315) (lf 7822284277342989189172) (lf 1925315) (lf 1925315)) (node (lf 57731139051561) (lf 936838892378947604) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10671546515) (lf 3490135) (lf 999920075367235676) (lf 10671546515)) (node (lf 3825639449) (lf 7822194192156302082076) (lf 3825639449) (lf 3825639449)) (node (lf 9003002017000365523092) (lf 135800424661012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153052362061512880) (lf 96767358353434) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1302559) (lf 878296495538143256) (lf 8781650085962545086532) (lf 1302559)) (node (lf 106115557138589) (lf 6346436652957855711262) (lf 106115557138589) (lf 106115557138589)) (node (lf 68725987057693) (lf 12013928490) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712016057) (lf 127554087092266) (lf 16712016057) (lf 16712016057))) (node (node (lf 8412490009117514285188) (lf 1026927928967725100) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 6862999537914772619308) (lf 565315) (lf 565315)) (node (lf 141302345474209) (lf 1112519962998456388) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808609) (lf 999889283538305060) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4899282969) (lf 3522869) (lf 127557308317738) (lf 4899282969)) (node (lf 434227) (lf 1144050657881211000) (lf 434227) (lf 434227)) (node (lf 7449731143) (lf 9298059838636526469184) (lf 7449731143) (lf 7449731143)) (node (lf 9150634525732254580904) (lf 96766956240916) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1269787) (lf 3539301) (lf 936856487249608764) (lf 1269787)) (node (lf 16711622809) (lf 9371729701549977747484) (lf 16711622809) (lf 16711622809)) (node (lf 15101255881) (lf 135800424710170) (lf 15101255881) (lf 15101255881)) (node (lf 2023635) (lf 1071953478673088538) (lf 2023635) (lf 2023635))) (node (node (lf 14966579351) (lf 878296495806578716) (lf 999907976175927366) (lf 14966579351)) (node (lf 4362592315) (lf 9298194927933650157598) (lf 4362592315) (lf 4362592315)) (node (lf 139103322218653) (lf 140749501890602) (lf 139103322218653) (lf 139103322218653)) (node (lf 9372081034554964132026) (lf 114361827065916) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15503515783) (lf 878307492533633076) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 9150449846254446313516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162520133) (lf 127557308932200) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304224751809) (lf 8560136017098110894116) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 14161240211) (lf 3440961) (lf 140746079174698) (lf 14161240211)) (node (lf 103915996881045) (lf 7822320290746845429784) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206729) (lf 9150593976835685220424) (lf 15101206729) (lf 15101206729)) (node (lf 13429788191944845590572) (lf 990906277163663380) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 837756402579759250) (lf 3309935) (lf 1153035866433650748) (lf 837756402579759250)) (node (lf 1548349) (lf 7896107269240841109532) (lf 1548349) (lf 1548349)) (node (lf 1117015867253227720) (lf 12013797418) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 7852564565) (lf 9445624763136495632410) (lf 7852564565) (lf 7852564565))) (node (node (lf 1008911880453079196) (lf 878300893987373086) (lf 1071984268622545000) (lf 1008911880453079196)) (node (lf 17114325179) (lf 7379508369780556333096) (lf 17114325179) (lf 17114325179)) (node (lf 69825364353055) (lf 127555160834099) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304224719069) (lf 990900780410830918) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1044936279962468516) (lf 1035935129162006586) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646665) (lf 9298113870836938735660) (lf 1646665) (lf 1646665)) (node (lf 1099005867797004452) (lf 127555362193512) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3547567) (lf 1044949473765949476) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3326235) (lf 122057602613290) (lf 548899)) (node (lf 7315365933) (lf 1144024269602144328) (lf 7315365933) (lf 7315365933)) (node (lf 745539) (lf 9372080991117006307372) (lf 745539) (lf 745539)) (node (lf 9076843046387410583718) (lf 693635713723482132) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6641530511650192507012) (lf 3293515) (lf 990900781484572742) (lf 6641530511650192507012)) (node (lf 1466535) (lf 7822176177757792567324) (lf 1466535) (lf 1466535)) (node (lf 121510330785989) (lf 9150612004428334268512) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040927409) (lf 114359947968538) (lf 16040927409) (lf 16040927409))) (node (node (lf 103914386186389) (lf 3416479) (lf 999913479639646276) (lf 103914386186389)) (node (lf 68723570745373) (lf 9298167905236374257692) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846151899) (lf 98417296883748) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 882795697656070180) (lf 2023639) (lf 2023639))) (node (node (lf 10773348927599370633253) (lf 1116999921246863400) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 141300197728417) (lf 9298167911833444024360) (lf 141300197728417) (lf 141300197728417)) (node (lf 123710025212113) (lf 1044938479656304700) (lf 123710025212113) (lf 123710025212113)) (node (lf 140204578824415) (lf 127554087125096) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 107763146588293) (lf 3309867) (lf 1044942872669356074) (lf 107763146588293)) (node (lf 1071961176731410598) (lf 1117015865977405536) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241755205) (lf 9298185932829023305780) (lf 6241755205) (lf 6241755205)) (node (lf 13282196222757367775272) (lf 96766955700244) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14429642887) (lf 3293533) (lf 1153042462698111068) (lf 14429642887)) (node (lf 8120705081) (lf 8486276978811053899804) (lf 8120705081) (lf 8120705081)) (node (lf 12618104422856248672278) (lf 135801498402836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 958515) (lf 1044919782924959770) (lf 958515) (lf 958515))) (node (node (lf 10551960982613777399830) (lf 878307490654584856) (lf 9445777908613570691140) (lf 10551960982613777399830)) (node (lf 139101174472861) (lf 7822194193255813709854) (lf 139101174472861) (lf 139101174472861)) (node (lf 105181121531399715726983196) (lf 108863664209962) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8389615675) (lf 103365905481788) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368103) (lf 1144021519279570988) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9297969755648862617644) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005126304) (lf 1112511167039520838) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70926889590849) (lf 1153011673150603300) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11745353863) (lf 3473719) (lf 999920069864292394) (lf 11745353863)) (node (lf 1532083) (lf 6346382606463792283672) (lf 1532083) (lf 1532083)) (node (lf 16040730831) (lf 9150593972437638709312) (lf 16040730831) (lf 16040730831)) (node (lf 7449960547) (lf 8117414150532183326740) (lf 7449960547) (lf 7449960547))) (node (node (lf 32437673615379) (lf 3539303) (lf 882808888305942588) (lf 32437673615379)) (node (lf 33539064422427) (lf 7084387479601361141788) (lf 33539064422427) (lf 33539064422427)) (node (lf 14430052505) (lf 882803943590625306) (lf 14430052505) (lf 14430052505)) (node (lf 2056371) (lf 8117414153830718210074) (lf 2056371) (lf 2056371))) (node (node (lf 106113677910173) (lf 878307490923020316) (lf 9445777909713082318918) (lf 106113677910173)) (node (lf 4228341807) (lf 7379472340983537303592) (lf 4228341807) (lf 4228341807)) (node (lf 8265136760400524181660) (lf 107764153450564) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889558125) (lf 103364831313980) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7046766629) (lf 1008913530995081268) (lf 7046766629) (lf 7046766629)) (node (lf 56630687899719) (lf 7896107278036934131756) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 130855843815534) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249018081) (lf 7305793448880598712356) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 46731190542357) (lf 3178821) (lf 114361827196988) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 9298185917435860516888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102157552558725185994768402) (lf 9150611991234194735176) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13429788191944442740780) (lf 1071971070456479764) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 981886983952621714) (lf 3391859) (lf 9445723861019995635772) (lf 981886983952621714)) (node (lf 68723839311931) (lf 9150485866255372320796) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117015867253129368) (lf 135802303807548) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114405) (lf 114359544938522) (lf 16712114405) (lf 16712114405))) (node (node (lf 2885984291) (lf 1008913529518686238) (lf 1153052360450244718) (lf 2885984291)) (node (lf 1581121) (lf 7379562412976084877352) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 12013928556) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153060609606975708) (lf 1071965573703647302) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 32438613270563) (lf 900827140743299136) (lf 32438613270563) (lf 32438613270563)) (node (lf 7047028805) (lf 9298122878036193493036) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 1153049059969204328) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 8560280132286187012132) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 882808885621522474) (lf 1335429)) (node (lf 12617908397) (lf 1035944475614822484) (lf 12617908397) (lf 12617908397)) (node (lf 1695949) (lf 9150485876150976970798) (lf 1695949) (lf 1695949)) (node (lf 66527500755045) (lf 114359947919380) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 1071965574777389126) (lf 7822230220957683957892)) (node (lf 2023615) (lf 9150341751067296202780) (lf 2023615) (lf 2023615)) (node (lf 16443482325) (lf 9298276029010826690656) (lf 16443482325) (lf 16443482325)) (node (lf 17248886993) (lf 87971265871898) (lf 17248886993) (lf 17248886993))) (node (node (lf 121506840682645) (lf 3359103) (lf 1153035866970521668) (lf 121506840682645)) (node (lf 139101174472891) (lf 9298185919634883772444) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956933029675162) (lf 891811143516471332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515448) (lf 1044925284241702948) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99517413531813) (lf 878300894926897196) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197630113) (lf 9371972902526925963304) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321377) (lf 891820490371940420) (lf 15101321377) (lf 15101321377)) (node (lf 9445881521099734106302) (lf 140748226822252) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1368199) (lf 3408175) (lf 990900775847247914) (lf 1368199)) (node (lf 106114751783081) (lf 1035953271707844708) (lf 106114751783081) (lf 106114751783081)) (node (lf 761933) (lf 9298059835337991585850) (lf 761933) (lf 761933)) (node (lf 15638257833) (lf 1071938082556952596) (lf 15638257833) (lf 15638257833))) (node (node (lf 88520954929301) (lf 3277151) (lf 1153043562209738846) (lf 88520954929301)) (node (lf 12416622761) (lf 7379481341585722294300) (lf 12416622761) (lf 12416622761)) (node (lf 14430134471) (lf 1112497969544347668) (lf 14430134471) (lf 14430134471)) (node (lf 111830139851395718072385586) (lf 846773497304154138) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606352326811) (lf 1008913529116033048) (lf 990906280519106630) (lf 122606352326811)) (node (lf 139100905906333) (lf 9297933719155262193694) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709890978005) (lf 16577593386) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 120958091526236) (lf 16980599019) (lf 16980599019))) (node (node (lf 11342766243) (lf 963877534318641198) (lf 11342766243) (lf 11342766243)) (node (lf 55531042054213) (lf 7822257251347178405932) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 135802974470214) (lf 15504023779) (lf 15504023779)) (node (lf 17249067261) (lf 990888686051360804) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13825851550) (lf 3391803) (lf 1044957166320730154) (lf 13825851550)) (node (lf 33538661720085) (lf 8486204919017992585240) (lf 33538661720085) (lf 33538661720085)) (node (lf 1695943) (lf 9150620994035402981440) (lf 1695943) (lf 1695943)) (node (lf 16846282987) (lf 8117450179329202356244) (lf 16846282987) (lf 16846282987))) (node (node (lf 10404369013426501156891) (lf 3244397) (lf 8117459208518689669180) (lf 10404369013426501156891)) (node (lf 105016045559963) (lf 8412553052910864777244) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101239449) (lf 135803645935642) (lf 15101239449) (lf 15101239449)) (node (lf 2007157) (lf 8117450182627737239578) (lf 2007157) (lf 2007157))) (node (node (lf 123708011454623) (lf 1008913529384468508) (lf 120960238583900) (lf 123708011454623)) (node (lf 8523341871) (lf 8412490009113151242280) (lf 8523341871) (lf 8523341871)) (node (lf 9298167940976408625308) (lf 13960085555) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68727329366109) (lf 114362363936836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 128104984289447) (lf 1135014320561684532) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217785703672605851654) (lf 9150485875051465343020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678058756990325784612) (lf 1112516666074136668) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9482770506747171569856) (lf 8560172045895129923620) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 10182981046451145187346) (lf 3293509) (lf 103365905055804) (lf 10182981046451145187346)) (node (lf 9002857884217955877012) (lf 7379409283991684235292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8043744303020015894674) (lf 9298194951023394340936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503516619794991923246) (lf 8560289130689348747284) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 51129237069845) (lf 3252619) (lf 1044938474891575356) (lf 51129237069845)) (node (lf 33539064438813) (lf 8412670146501176623132) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241869907) (lf 13960110240) (lf 6241869907) (lf 6241869907)) (node (lf 16980549845) (lf 8560280126788628873242) (lf 16980549845) (lf 16980549845))) (node (node (lf 15235063971) (lf 1144021518340046878) (lf 8781695135152958406748) (lf 15235063971)) (node (lf 1441222253865320508) (lf 9371810772940340330536) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 8265145767599913156766) (lf 140749300564087) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1139548161054572732) (lf 127557308776552) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10994736881380318609451) (lf 1026927930309902400) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14027399367) (lf 9150593961442522431532) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 140749501890668) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326221) (lf 9445732855025110859812) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1044938474622779434) (lf 1597575)) (node (lf 1360121175480811558) (lf 1008923977362178134) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 1695939) (lf 9150611976940543574062) (lf 1695939) (lf 1695939)) (node (lf 66527500754985) (lf 87970863218708) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5838675991) (lf 3539285) (lf 127557308907624) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 6641602571436743295004) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16443416725) (lf 9298276031209849946212) (lf 16443416725) (lf 16443416725)) (node (lf 140753462165712) (lf 936838892781600794) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 990879889489084564) (lf 3506559) (lf 8781641078763290329156) (lf 990879889489084564)) (node (lf 103916399599773) (lf 9371981903129110954012) (lf 103916399599773) (lf 103916399599773)) (node (lf 51133398294557) (lf 1112516662316040228) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114409) (lf 108862389141546) (lf 16712114409) (lf 16712114409))) (node (node (lf 125906229502117) (lf 954870334929666092) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595480224) (lf 9298275998224501112872) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17248821469) (lf 1112511166905303108) (lf 17248821469) (lf 17248821469)) (node (lf 2105473) (lf 882795691481841700) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751668231) (lf 3391797) (lf 1071965570347876394) (lf 2751668231)) (node (lf 11879686313) (lf 1117019164512288870) (lf 11879686313) (lf 11879686313)) (node (lf 14832738501) (lf 9298194943326812946490) (lf 14832738501) (lf 14832738501)) (node (lf 136904835899561) (lf 114361021661204) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805780629) (lf 3490145) (lf 130853695766636) (lf 10805780629)) (node (lf 12953526425) (lf 8412499009715336232988) (lf 12953526425) (lf 12953526425)) (node (lf 15101255893) (lf 1112516661242298388) (lf 15101255893) (lf 15101255893)) (node (lf 2007251) (lf 990888685380272154) (lf 2007251) (lf 2007251))) (node (node (lf 122608365609119) (lf 1135014318682636312) (lf 1071971073811923014) (lf 122608365609119)) (node (lf 9298023808194401632412) (lf 9298059819944828796958) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139103322218709) (lf 12013371434) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 130853696176238) (lf 17114816731) (lf 17114816731))) (node (node (lf 11745419427) (lf 1116999921649516590) (lf 11745419427) (lf 11745419427)) (node (lf 125907840344261) (lf 9297996777246626889772) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442787) (lf 120960239165532) (lf 15772442787) (lf 15772442787)) (node (lf 141304358969537) (lf 1153018272636993572) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134659219) (lf 3522875) (lf 127550597431338) (lf 10134659219)) (node (lf 103916265447589) (lf 7084360455804573614104) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027448521) (lf 9298113886230101524552) (lf 14027448521) (lf 14027448521)) (node (lf 68726792478765) (lf 8781532965983954173972) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 120407194837147) (lf 3162479) (lf 999913479102775356) (lf 120407194837147)) (node (lf 1126004373065261234) (lf 9371783744745506291740) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711950537) (lf 135800021680154) (lf 16711950537) (lf 16711950537)) (node (lf 8121131061) (lf 8781532969282489057306) (lf 8121131061) (lf 8121131061))) (node (node (lf 123708011454617) (lf 1135014318951071772) (lf 122059750211678) (lf 123708011454617)) (node (lf 12953575583) (lf 9371720700947792756776) (lf 12953575583) (lf 12953575583)) (node (lf 53332690001951) (lf 120958292983900) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852565098911132447113276) (lf 107762877825092) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 128105521225897) (lf 954870335869190202) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466157489772093634) (lf 8265096202707324796972) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134705812644005) (lf 1112516666208354398) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326211) (lf 8560181053094384680996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 99516339626131) (lf 3227975) (lf 114362364067908) (lf 99516339626131)) (node (lf 516119) (lf 8412426952121298173980) (lf 516119) (lf 516119)) (node (lf 12544308438262509879364) (lf 9372081006510169096264) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16040943791) (lf 9445777882225291624468) (lf 16040943791) (lf 16040943791))) (node (node (lf 4093878293) (lf 3449251) (lf 1153024867290677308) (lf 4093878293)) (node (lf 35738221977629) (lf 9371900838335818137628) (lf 35738221977629) (lf 35738221977629)) (node (lf 6376087579) (lf 135804451291228) (lf 6376087579) (lf 6376087579)) (node (lf 16443416757) (lf 1044919783193903130) (lf 16443416757) (lf 16443416757))) (node (node (lf 55528894275619) (lf 878304193193394216) (lf 8781695136252470034526) (lf 55528894275619)) (node (lf 106115691421857) (lf 8486403086197690269736) (lf 106115691421857) (lf 106115691421857)) (node (lf 9371950412022486253726) (lf 1112496872717058108) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726655) (lf 999920074293493852) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 3020251173) (lf 1144021520621748288) (lf 3020251173) (lf 3020251173)) (node (lf 15638012101) (lf 9150611975841031946284) (lf 15638012101) (lf 15638012101)) (node (lf 128108608643271) (lf 720660612706942996) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408153) (lf 1071946878650515492) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286727) (lf 3244315) (lf 108863462883370) (lf 286727)) (node (lf 4094009381) (lf 1035937878545055816) (lf 4094009381) (lf 4094009381)) (node (lf 745549) (lf 9371981911925203976236) (lf 745549) (lf 745549)) (node (lf 131407143297191) (lf 7305604288900155785236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117110136316053) (lf 3195211) (lf 1071964475265761348) (lf 117110136316053)) (node (lf 1515671) (lf 6420223628153316507676) (lf 1515671) (lf 1515671)) (node (lf 14832804051) (lf 9298276023513268551766) (lf 14832804051) (lf 14832804051)) (node (lf 9372022478413690945710) (lf 846764701211131930) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521223397525) (lf 3219847) (lf 891820485607211076) (lf 88521223397525)) (node (lf 33538661785629) (lf 8412724189696705167388) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846135515) (lf 16577200236) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 90170691239972) (lf 2040055) (lf 2040055))) (node (node (lf 10773132750418941878306) (lf 1008913530189774888) (lf 1153049056546488424) (lf 10773132750418941878306)) (node (lf 106115557171361) (lf 9150539916047970631720) (lf 106115557171361) (lf 106115557171361)) (node (lf 193522637217886) (lf 135803646214204) (lf 193522637217886) (lf 193522637217886)) (node (lf 141304358985951) (lf 1044957170078908510) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 11074183301) (lf 3522857) (lf 114362363183146) (lf 11074183301)) (node (lf 16040468655) (lf 1144031966183538774) (lf 16040468655) (lf 16040468655)) (node (lf 1925339) (lf 8412580087702768582708) (lf 1925339) (lf 1925339)) (node (lf 66527500509225) (lf 8117306064141126238228) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14429642899) (lf 3539287) (lf 1044956071641022556) (lf 14429642899)) (node (lf 8120639541) (lf 7895981168451274506268) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 806234503185203220) (lf 1761367) (lf 1761367)) (node (lf 140753059315888) (lf 882790193923702810) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 52228882915351) (lf 878297595049787416) (lf 9445732872617296904260) (lf 52228882915351)) (node (lf 139101174472885) (lf 7379454321087469649950) (lf 139101174472885) (lf 139101174472885)) (node (lf 68725718556701) (lf 16577331242) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 10738303018) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8412526037914533249156) (lf 1035935128222482476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 7084360466799689891884) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 114362498310214) (lf 17248821457) (lf 17248821457)) (node (lf 70927023808577) (lf 1044925280483098660) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1188989886728962054) (lf 3359031) (lf 13959528490) (lf 1188989886728962054)) (node (lf 483379) (lf 1144052852273938499) (lf 483379) (lf 483379)) (node (lf 7449862223) (lf 9371846814931498893376) (lf 7449862223) (lf 7449862223)) (node (lf 1925227) (lf 1153018271563251732) (lf 1925227) (lf 1925227))) (node (node (lf 32437673631771) (lf 3359079) (lf 8117450201319434911804) (lf 32437673631771)) (node (lf 9150449853405299277976) (lf 6862999529118679597084) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711950551) (lf 98418103107610) (lf 16711950551) (lf 16711950551)) (node (lf 2023603) (lf 1153018271965904922) (lf 2023603) (lf 2023603))) (node (node (lf 14966841503) (lf 878297595318222876) (lf 9445732873716808532038) (lf 14966841503)) (node (lf 4362592303) (lf 9298275992726942973982) (lf 4362592303) (lf 4362592303)) (node (lf 139103053717661) (lf 140754065293354) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 990895282852692028) (lf 2072701) (lf 2072701))) (node (node (lf 8486285992611741450374) (lf 900827139937992756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 9298023798844391161900) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162520101) (lf 135805256990824) (lf 59930162520101) (lf 59930162520101)) (node (lf 17249050849) (lf 846766897147379748) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7748434236364146507923) (lf 3506497) (lf 1153052355081388074) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 8265042148516679974936) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008921229322191048) (lf 9298167929425630068808) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13429720636300764741676) (lf 999913476418420756) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 981871590655615122) (lf 3342703) (lf 8560280145480326545468) (lf 981871590655615122)) (node (lf 35738222026805) (lf 8265042150715703230492) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008923978503880856) (lf 16577200170) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 7852564533) (lf 990906277566316570) (lf 7852564533) (lf 7852564533))) (node (node (lf 1008911880453079192) (lf 878304192522305566) (lf 1153049061915361384) (lf 1008911880453079192)) (node (lf 12819226783) (lf 8264979106917989695528) (lf 12819226783) (lf 12819226783)) (node (lf 105785658228184424664186958) (lf 127555362750568) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719037) (lf 999907979665588294) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1044936280432255142) (lf 1116999922454822970) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 57729259987013) (lf 9371900847131911159852) (lf 57729259987013) (lf 57729259987013)) (node (lf 1044961022799544484) (lf 135805256171624) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3383707) (lf 114360216027172) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1161964990027153414) (lf 3490077) (lf 127555160834090) (lf 1161964990027153414)) (node (lf 11068532865973856059428) (lf 963886881576763476) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 876611) (lf 9150422825756193669166) (lf 876611) (lf 876611)) (node (lf 9076870068535266164902) (lf 96767761874964) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 999907980739330118) (lf 7822122132367603810436)) (node (lf 1466519) (lf 8264898035527627112476) (lf 1466519) (lf 1466519)) (node (lf 121510330785941) (lf 9298185957018279116896) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248936145) (lf 990879889287249946) (lf 17248936145) (lf 17248936145))) (node (node (lf 121506572230805) (lf 3441021) (lf 1044949475913433156) (lf 121506572230805)) (node (lf 106115557187765) (lf 9371954881531346681884) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967070875) (lf 98418103189540) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 891802896910827556) (lf 2039929) (lf 2039929))) (node (node (lf 99517145063587) (lf 1135014319756378152) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115288670369) (lf 8486529186987256873000) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212065) (lf 1112516663926652988) (lf 123710025212065) (lf 123710025212065)) (node (lf 140204578693311) (lf 1071984265401319528) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1105927) (lf 3326251) (lf 107759387836458) (lf 1105927)) (node (lf 97318524526761) (lf 1135030264486920288) (lf 97318524526761) (lf 97318524526761)) (node (lf 7315497029) (lf 9298023806540972556346) (lf 7315497029) (lf 7315497029)) (node (lf 15638257893) (lf 882786895388819476) (lf 15638257893) (lf 15638257893))) (node (node (lf 7895918115861830975622) (lf 3342685) (lf 1044957171152650334) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 9150359765465805717532) (lf 8120639529) (lf 8120639529)) (node (lf 12618104419007622332438) (lf 882803943187972116) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007699) (lf 84669643440154) (lf 1007699) (lf 1007699))) (node (node (lf 1288081174635470870) (lf 900827138058944536) (lf 1071964470836559940) (lf 1288081174635470870)) (node (lf 103915996946589) (lf 7895981169550786134046) (lf 103915996946589) (lf 103915996946589)) (node (lf 105181121531399715726917660) (lf 135802974158890) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8523833435) (lf 107763951992900) (lf 8523833435) (lf 8523833435))) (node (node (lf 3154452519) (lf 878307492130979886) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 9371756731943835041836) (lf 1728707) (lf 1728707)) (node (lf 1859683) (lf 1044943977214443590) (lf 1859683) (lf 1859683)) (node (lf 70926889394241) (lf 846773497975242788) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11678236806) (lf 3506487) (lf 1044956066809085994) (lf 11678236806)) (node (lf 1466531) (lf 7084252369413516525592) (lf 1466531) (lf 1466531)) (node (lf 1712335) (lf 9298167925027583557696) (lf 1712335) (lf 1712335)) (node (lf 8255299691) (lf 8560136008302017871892) (lf 8255299691) (lf 8255299691))) (node (node (lf 50031738740763) (lf 3309929) (lf 8781532987974186729532) (lf 50031738740763)) (node (lf 94902964506261946789871642) (lf 7379535384781250838556) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711868569) (lf 1112496870435356698) (lf 16711868569) (lf 16711868569)) (node (lf 1859795) (lf 8560136011600552755226) (lf 1859795) (lf 1859795))) (node (node (lf 123705863954589) (lf 900827138327379996) (lf 1153030364848816198) (lf 123705863954589)) (node (lf 4228341791) (lf 7822194198753371848744) (lf 4228341791) (lf 4228341791)) (node (lf 9298167940976811344028) (lf 135802840809540) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889492573) (lf 1071960076145508412) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10920940896786378440740) (lf 1026927929504596020) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 56629748359175) (lf 8265042159511796252716) (lf 56629748359175) (lf 56629748359175)) (node (lf 64328745918533) (lf 135805659644014) (lf 64328745918533) (lf 64328745918533)) (node (lf 17249018049) (lf 936856485638996004) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 46732801155093) (lf 3195205) (lf 990895283926433852) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 9372080980121890029592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 9298185943824139583560) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 1153035863749296148) (lf 1957999) (lf 1957999))) (node (node (lf 1286173) (lf 3473779) (lf 8560289152679581302844) (lf 1286173)) (node (lf 33539064504365) (lf 9298059818845317169180) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867118911640) (lf 135802840678468) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114389) (lf 1071971070859132954) (lf 16712114389) (lf 16712114389))) (node (node (lf 2886000675) (lf 1026927928028200990) (lf 999920070803832924) (lf 2886000675)) (node (lf 1441187619047702584) (lf 8265006128515753967656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140202833862815) (lf 16577331308) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153060609606975676) (lf 1153030366996463686) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 58827831861283) (lf 954870336271843392) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455614661) (lf 9371909854331165917228) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731273482279) (lf 1153057309863182440) (lf 57731273482279) (lf 57731273482279)) (node (lf 3244301) (lf 990882085223497764) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 891816085010481194) (lf 1597573)) (node (lf 12617883812) (lf 1117009268907638868) (lf 12617883812) (lf 12617883812)) (node (lf 1679555) (lf 9371846805035894243374) (lf 1679555) (lf 1679555)) (node (lf 57731273498697) (lf 990879888884596756) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7822230220957885309060) (lf 3424597) (lf 1153030368070205510) (lf 7822230220957885309060)) (node (lf 1368215) (lf 9297915703657241051164) (lf 1368215) (lf 1368215)) (node (lf 14832803989) (lf 9372063005305799114848) (lf 14832803989) (lf 14832803989)) (node (lf 17248886961) (lf 1071944682580066330) (lf 17248886961) (lf 17248886961))) (node (node (lf 121508719763613) (lf 3383707) (lf 8191345268403510935620) (lf 121508719763613)) (node (lf 103916399665325) (lf 9371972895929856196636) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810525) (lf 114361223118884) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 90170691780644) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125905692598437) (lf 878304193461829676) (lf 125905692598437) (lf 125905692598437)) (node (lf 7121298999747529801888) (lf 9150620980841263448104) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025113761) (lf 1112497972765573188) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445881521099733975230) (lf 1153052357229019246) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1630343) (lf 3440943) (lf 999907975236206634) (lf 1630343)) (node (lf 11879702697) (lf 1117018065000661092) (lf 11879702697) (lf 11879702697)) (node (lf 893005) (lf 9371846811632964010042) (lf 893005) (lf 893005)) (node (lf 16712016101) (lf 846773496901500948) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268893333) (lf 3318163) (lf 127555160866920) (lf 10268893333)) (node (lf 12416622745) (lf 7822203199355556839452) (lf 12416622745) (lf 12416622745)) (node (lf 14967038151) (lf 114361222987796) (lf 14967038151) (lf 14967038151)) (node (lf 2023669) (lf 882802294323183642) (lf 2023669) (lf 2023669))) (node (node (lf 10805829783) (lf 1026927927625547800) (lf 999913479773864006) (lf 10805829783)) (node (lf 7084401006900703232156) (lf 9371720695450234617886) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 121510733455517) (lf 135804584968234) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599003) (lf 122057603154014) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745435815) (lf 1008913530592428078) (lf 11745435815) (lf 11745435815)) (node (lf 11953868503918762827842) (lf 8264979109117012951084) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 15772459235) (lf 1112519963132674118) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002337) (lf 999895885306118180) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 113261375897734) (lf 3440955) (lf 122053039210538) (lf 113261375897734)) (node (lf 93091568025198314593337380) (lf 9297861658262689251352) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040845519) (lf 8265096218100487585864) (lf 16040845519) (lf 16040845519)) (node (lf 137454927306978) (lf 8191237155624174780436) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 10404369013426366930962) (lf 3260781) (lf 891816087560699964) (lf 10404369013426366930962)) (node (lf 138001394393243) (lf 8486340029205837201436) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711852233) (lf 1112510064575086618) (lf 16711852233) (lf 16711852233)) (node (lf 8389599349) (lf 8191237158922709663770) (lf 8389599349) (lf 8389599349))) (node (node (lf 106113677893785) (lf 1026927927893983260) (lf 1071977671552778332) (lf 106113677893785)) (node (lf 8523341855) (lf 8486276985408123666472) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 13960110256) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 990899680899203140) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101716705222821) (lf 1144021519816441908) (lf 101716705222821) (lf 101716705222821)) (node (lf 127008023060679) (lf 9298059827641410191404) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474425541) (lf 1071977669606621276) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162371) (lf 882795694166409252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10182981059645553156114) (lf 3342661) (lf 1071960077219250236) (lf 10182981059645553156114)) (node (lf 516153) (lf 7822131141761518780444) (lf 516153) (lf 516153)) (node (lf 1744981) (lf 9371981927318366765128) (lf 1744981) (lf 1744981)) (node (lf 13503584176538449985582) (lf 999880488385232916) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 4093878299) (lf 3375481) (lf 8781695117560772362300) (lf 4093878299)) (node (lf 68723570860077) (lf 8486457122796149047324) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869851) (lf 13959954551) (lf 6241869851) (lf 6241869851)) (node (lf 16980549813) (lf 990876587665358874) (lf 16980549813) (lf 16980549813))) (node (node (lf 1017911383462019235) (lf 878296496611885096) (lf 9445777921807710224476) (lf 1017911383462019235)) (node (lf 1441222253865320504) (lf 7822320299542938452008) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9371954918371161194654) (lf 140754065686656) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1153060609204125884) (lf 13959954540) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10994736881380184383522) (lf 1035935129564659776) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15638012103) (lf 9298167914032467279916) (lf 15638012103) (lf 15638012103)) (node (lf 108203214755541699262988326) (lf 140754065293420) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227925) (lf 1044925280752042020) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335443) (lf 3326245) (lf 103361341259818) (lf 1335443)) (node (lf 11142328850567594852390) (lf 1026938375871692886) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1794255) (lf 9371972905825460846638) (lf 1794255) (lf 1794255)) (node (lf 57731273269289) (lf 1071944682177413140) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5838725143) (lf 3359063) (lf 13960085612) (lf 5838725143)) (node (lf 1515577) (lf 6862963500321660567580) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 9372063007504822370404) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753462165680) (lf 8560027925209495666714) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 990895282853224602) (lf 3539327) (lf 9445723865418042146884) (lf 990895282853224602)) (node (lf 139100906021037) (lf 9298275991627431346204) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605853) (lf 98417297424420) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114361) (lf 13959954474) (lf 16712114361) (lf 16712114361))) (node (node (lf 125906229436549) (lf 963877534184423468) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933327044768) (lf 9372080988917983051816) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101304993) (lf 1044942877702815812) (lf 15101304993) (lf 15101304993)) (node (lf 70927023841401) (lf 891802890870800420) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 335897) (lf 3424565) (lf 1153030364848504874) (lf 335897)) (node (lf 12953460909) (lf 1135033563021803622) (lf 12953460909) (lf 12953460909)) (node (lf 120960239378628) (lf 9298276008120105762874) (lf 120960239378628) (lf 120960239378628)) (node (lf 16712016073) (lf 990888684977618964) (lf 16712016073) (lf 16712016073))) (node (node (lf 12416393365) (lf 3514795) (lf 140749300564076) (lf 12416393365)) (node (lf 16711688377) (lf 8486285986010308657180) (lf 16711688377) (lf 16711688377)) (node (lf 14430150857) (lf 98416223682580) (lf 14430150857) (lf 14430150857)) (node (lf 2007219) (lf 999895884635029530) (lf 2007219) (lf 2007219))) (node (node (lf 10671579287) (lf 1144021517937393688) (lf 1153035867104739398) (lf 10671579287)) (node (lf 9298010295745849426076) (lf 9371846796239801221150) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123709890928797) (lf 16576774186) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816699) (lf 140749300826240) (lf 17114816699) (lf 17114816699))) (node (node (lf 15503515811) (lf 1135014320159031342) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 7379562415175108132908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8634112179769926238370) (lf 135804451684444) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249067233) (lf 7231970443788607258660) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10403094675) (lf 3350935) (lf 1071984262045827114) (lf 10403094675)) (node (lf 103916265447573) (lf 7379508360984463310872) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206735) (lf 9371900862525073948744) (lf 15101206735) (lf 15101206735)) (node (lf 68726792429645) (lf 936857584076898324) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 102814874558611) (lf 3211631) (lf 1044949475376562236) (lf 102814874558611)) (node (lf 9224227824150620029082) (lf 7822284264148849655836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101141145) (lf 1071955127940530202) (lf 15101141145) (lf 15101141145)) (node (lf 8389566565) (lf 936857584479551514) (lf 8389566565) (lf 8389566565))) (node (node (lf 864779649745649816) (lf 1144021518205829148) (lf 1071978771064406110) (lf 864779649745649816)) (node (lf 17114341567) (lf 7379481348182792060968) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701855) (lf 135804451422300) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768221) (lf 1071964474192019524) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 828759099802173604) (lf 963877535123947578) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7896134315035445444742) (lf 8412670155297269645356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474179749) (lf 122057804054622) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 9445624768634053771300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 117110136283283) (lf 3260743) (lf 990899681972944964) (lf 117110136283283)) (node (lf 93696104730989123072213014) (lf 9150296715071022415900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12544200348022960848916) (lf 8412724220483030745172) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114718439) (lf 1071938082557493268) (lf 17114718439) (lf 17114718439))) (node (node (lf 6241361941) (lf 3473785) (lf 9445804925813288452156) (lf 6241361941)) (node (lf 68723839311925) (lf 8265105201110486532124) (lf 68723839311925) (lf 68723839311925)) (node (lf 6107586587) (lf 135804585508958) (lf 6107586587) (lf 6107586587)) (node (lf 991351) (lf 8781695098869074690074) (lf 991351) (lf 991351))) (node (node (lf 29140078370853) (lf 878307491728326696) (lf 9445777922907221852254) (lf 29140078370853)) (node (lf 106115691323553) (lf 9150485872852442087464) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 891816092325429308) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 1044956070567280732) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 59926403964965) (lf 954873085252239432) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638077641) (lf 9298185928430976794668) (lf 15638077641) (lf 15638077641)) (node (lf 128108608643239) (lf 6051225691885624573972) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490073) (lf 1153011673151143972) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 286739) (lf 3277083) (lf 13960085546) (lf 286739)) (node (lf 59927477723173) (lf 1117002671837872200) (lf 59927477723173) (lf 59927477723173)) (node (lf 876621) (lf 9298276000423524368428) (lf 876621) (lf 876621)) (node (lf 9076870068535266394310) (lf 936833394820726804) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136348821) (lf 3244363) (lf 1153029268558577732) (lf 117110136348821)) (node (lf 2023609) (lf 6862945485923151052828) (lf 2023609) (lf 2023609)) (node (lf 14295916741) (lf 9372081014206750490710) (lf 14295916741) (lf 14295916741)) (node (lf 17248936169) (lf 882793498230161434) (lf 17248936169) (lf 17248936169))) (node (node (lf 103914654638235) (lf 3375485) (lf 9445624786226239815748) (lf 103914654638235)) (node (lf 68723570810925) (lf 8486511165991677591580) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853147) (lf 135805659250798) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 96768030408740) (lf 2089207) (lf 2089207))) (node (node (lf 10773348923201055662114) (lf 1026927928699289640) (lf 9445804950002544263272) (lf 10773348923201055662114)) (node (lf 106115557105825) (lf 9298113868637915480104) (lf 106115557105825) (lf 106115557105825)) (node (lf 193522637217884) (lf 990895284127760444) (lf 193522637217884) (lf 193522637217884)) (node (lf 141304358887647) (lf 122056528986206) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 990899676335603754) (lf 13221666949)) (node (lf 16040452263) (lf 1026943873429831776) (lf 16040452263) (lf 16040452263)) (node (lf 1053962173398220994) (lf 9298023803242437673012) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13282196222757368004680) (lf 8560027921910960783380) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10671546503) (lf 3178845) (lf 120958091100252) (lf 10671546503)) (node (lf 4362543145) (lf 8264916049926136627228) (lf 4362543145) (lf 4362543145)) (node (lf 52232641470535) (lf 1112479277846396948) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007733) (lf 891797393312661530) (lf 1007733) (lf 1007733))) (node (node (lf 1288063580369010710) (lf 878300893584719896) (lf 1044942872938086468) (lf 1288063580369010710)) (node (lf 106115557073053) (lf 9297915704756752678942) (lf 106115557073053) (lf 106115557073053)) (node (lf 105181121531399715726983244) (lf 103366105989162) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056315) (lf 130852622024746) (lf 2056315) (lf 2056315))) (node (node (lf 8412526040113556504708) (lf 1116999921515298860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 15101206689) (lf 135803646296134) (lf 15101206689) (lf 15101206689)) (node (lf 70927023611969) (lf 90167201579044) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 368669) (lf 3408183) (lf 130855843250218) (lf 368669)) (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 14027448519) (lf 8412724209487914467392) (lf 14027448519) (lf 14027448519)) (node (lf 7449976939) (lf 7231970434992514236436) (lf 7449976939) (lf 7449976939))) (node (node (lf 32437539397651) (lf 3408231) (lf 8191237177614407335996) (lf 32437539397651)) (node (lf 1531963) (lf 7084360458003596869660) (lf 1531963) (lf 1531963)) (node (lf 15101255833) (lf 135801498451994) (lf 15101255833) (lf 15101255833)) (node (lf 2056419) (lf 7231970438291049119770) (lf 2056419) (lf 2056419))) (node (node (lf 8191210140627843104918) (lf 878300893853155356) (lf 1044943972449714246) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 9372080983420424912926) (lf 4362592287) (lf 4362592287)) (node (lf 139103053652125) (lf 103366106939452) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889607277) (lf 999902482107449404) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1384489) (lf 954870335466537012) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9371810775139363586092) (lf 1630279) (lf 1630279)) (node (lf 59930430971973) (lf 13960110188) (lf 59930430971973) (lf 59930430971973)) (node (lf 17249050817) (lf 8781496945983028166692) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1220629) (lf 3522881) (lf 882808892869345340) (lf 1220629)) (node (lf 134702859460757) (lf 9298059816646293913624) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 9371954905720602493000) (lf 5839167571) (lf 5839167571)) (node (lf 13429788191944845393964) (lf 1044949472692207636) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 981886983952629915) (lf 3482023) (lf 990895279363031100) (lf 981886983952629915)) (node (lf 35738222026797) (lf 8412616103305648078876) (lf 35738222026797) (lf 35738222026797)) (node (lf 1117015867253227672) (lf 12013928608) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 7852433461) (lf 999913476821073946) (lf 7852433461) (lf 7852433461))) (node (node (lf 1008911880453062808) (lf 878307491057238046) (lf 130855843250284) (lf 1008911880453062808)) (node (lf 17114325167) (lf 9150422822457658785832) (lf 17114325167) (lf 17114325167)) (node (lf 105785658228184424664121374) (lf 127555160957032) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224522429) (lf 1044943975939375174) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1044936280432255140) (lf 1135014320964337722) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 4899528773) (lf 8265105209906579554348) (lf 4899528773) (lf 4899528773)) (node (lf 1099004218327990436) (lf 1071984266676387944) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178761) (lf 1071971071530221604) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 11812044842) (lf 1106053)) (node (lf 103915728511141) (lf 1008922877850550356) (lf 103915728511141) (lf 103915728511141)) (node (lf 876635) (lf 9297996778346138517550) (lf 876635) (lf 876635)) (node (lf 9076870067985174806694) (lf 846764700808478740) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822230220957885309074) (lf 3162451) (lf 1044943977013116998) (lf 7822230220957885309074)) (node (lf 1564839) (lf 8412471988117571960860) (lf 1564839) (lf 1564839)) (node (lf 117112149942421) (lf 9150621011627589025888) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248936113) (lf 999887088542007322) (lf 17248936113) (lf 17248936113))) (node (node (lf 121508719730843) (lf 3506557) (lf 114362363510852) (lf 121508719730843)) (node (lf 106115557187757) (lf 8486529180390187106332) (lf 106115557187757) (lf 106115557187757)) (node (lf 14698569883) (lf 882803944261713956) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259515496) (lf 114360216453156) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 99517413499043) (lf 1144021519011135528) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197695665) (lf 9150611973642008690728) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321425) (lf 103366106382396) (lf 15101321425) (lf 15101321425)) (node (lf 140203773386943) (lf 1153049058694135912) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 581639) (lf 3440941) (lf 1071964470836232234) (lf 581639)) (node (lf 106114751783085) (lf 1144037459110920259) (lf 106114751783085) (lf 106114751783085)) (node (lf 630853) (lf 8265042167208377647162) (lf 630853) (lf 630853)) (node (lf 16712016103) (lf 114359141744660) (lf 16712016103) (lf 16712016103))) (node (node (lf 1253401) (lf 3162463) (lf 122057602728030) (lf 1253401)) (node (lf 8120639513) (lf 9297933718055750565916) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856248573974) (lf 1112496870032703508) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007667) (lf 1071941381091835930) (lf 1007667) (lf 1007667))) (node (node (lf 10805829787) (lf 954870333587488792) (lf 1153029265337188420) (lf 10805829787)) (node (lf 139100905971885) (lf 8264916051025648255006) (lf 139100905971885) (lf 139100905971885)) (node (lf 105181121517887267174711324) (lf 13959061546) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8523833403) (lf 108863463620678) (lf 8523833403) (lf 8523833403))) (node (node (lf 6912548903) (lf 900827139535339566) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 7084387488397454164012) (lf 1859779) (lf 1859779)) (node (lf 6913040483) (lf 1112516664597741638) (lf 6913040483) (lf 6913040483)) (node (lf 70926620958785) (lf 882802294994272292) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13825720454) (lf 3522871) (lf 120953527566378) (lf 13825720454)) (node (lf 1466515) (lf 7379400274593406222360) (lf 1466515) (lf 1466515)) (node (lf 14966972615) (lf 9371954901322555981888) (lf 14966972615) (lf 14966972615)) (node (lf 7449960491) (lf 7305793440084505690132) (lf 7449960491) (lf 7449960491))) (node (node (lf 10404224882845128286226) (lf 3178861) (lf 9445615774628938547260) (lf 10404224882845128286226)) (node (lf 94905178124558541550665770) (lf 7822257242551085383708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101239497) (lf 1112497969947000858) (lf 15101239497) (lf 15101239497)) (node (lf 1859763) (lf 7305793443383040573466) (lf 1859763) (lf 1859763))) (node (node (lf 106113677910169) (lf 954870333855924252) (lf 999920077514719324) (lf 106113677910169)) (node (lf 8523341883) (lf 7895981175048344272936) (lf 8523341883) (lf 8523341883)) (node (lf 9298167940976811278492) (lf 108863665078342) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889492541) (lf 1153024869438324796) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 97318121824421) (lf 1035935128759353396) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217821735768226848834) (lf 8412616112101741101100) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930162274341) (lf 140751448465536) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303956119745) (lf 8117450188125295378468) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 46732801187861) (lf 3227973) (lf 999902483181191228) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 6346391615862070296604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 9371972920119112007752) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 8560280123490093989908) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1946378261) (lf 3506547) (lf 999902478617788476) (lf 1946378261)) (node (lf 33539064504349) (lf 9371846795140289593372) (lf 33539064504349) (lf 33539064504349)) (node (lf 1794139) (lf 135802974896198) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 1153035864151949338) (lf 16712114357) (lf 16712114357))) (node (node (lf 6644129827) (lf 1116999920575774750) (lf 9445732885811436437596) (lf 6644129827)) (node (lf 11806492703664705601592) (lf 9150449844055423057960) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140202699579551) (lf 130853897633902) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345000124) (lf 120960239009884) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10994520702001000833058) (lf 963877535526600768) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 13490512069) (lf 8412724198492798189612) (lf 13490512069) (lf 13490512069)) (node (lf 61029942616135) (lf 130853897093228) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260685) (lf 8560289139485441769508) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 114361826246698) (lf 1204359)) (node (lf 103365905588388) (lf 1135023667417153620) (lf 103365905588388) (lf 103365905588388)) (node (lf 1794253) (lf 9298122879135705120814) (lf 1794253) (lf 1794253)) (node (lf 57731273498665) (lf 999887088139354132) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1237015) (lf 3473749) (lf 120960239140956) (lf 1237015)) (node (lf 2023591) (lf 9371702679952213475356) (lf 2023591) (lf 2023591)) (node (lf 16443416773) (lf 9372081019704308629600) (lf 16443416773) (lf 16443416773)) (node (lf 15638077617) (lf 1153009475872882714) (lf 15638077617) (lf 15638077617))) (node (node (lf 121508719730837) (lf 3408255) (lf 8560280149878373056580) (lf 121508719730837)) (node (lf 103916399665309) (lf 9150620974244193681436) (lf 103916399665309) (lf 103916399665309)) (node (lf 68725987057755) (lf 135803646017572) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259417144) (lf 11812470826) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99517145063557) (lf 878307491996762156) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445602264933595545776) (lf 9298194933431208296488) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490593) (lf 114362364092484) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881518900173848766) (lf 96768029442084) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 1044943972181000234) (lf 13355901063)) (node (lf 12953460911) (lf 1135032463510175844) (lf 12953460911) (lf 12953460911)) (node (lf 14027432133) (lf 9298122885732774887482) (lf 14027432133) (lf 14027432133)) (node (lf 15638241481) (lf 882802293920530452) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805780631) (lf 3375457) (lf 1071984266475061352) (lf 10805780631)) (node (lf 16711622837) (lf 7895990175650529263644) (lf 16711622837) (lf 16711622837)) (node (lf 14430036119) (lf 135803645886484) (lf 14430036119) (lf 14430036119)) (node (lf 2056437) (lf 891809493577941018) (lf 2056437) (lf 2056437))) (node (node (lf 12819112095) (lf 1035935126880305176) (lf 1044949476047650886) (lf 12819112095)) (node (lf 9298023808194401697964) (lf 9297942726354516951070) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139103053766813) (lf 127555362160682) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598971) (lf 127555161292904) (lf 16980598971) (lf 16980598971))) (node (node (lf 11342766215) (lf 1026927929101942830) (lf 11342766215) (lf 11342766215)) (node (lf 11953940561512800755778) (lf 8412553061706957799468) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15772475619) (lf 1153030368271532102) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002305) (lf 1044931881579905060) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1204243) (lf 3473723) (lf 1071978764487606314) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 6346436649659320827928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827023) (lf 8412670170690432434248) (lf 1827023) (lf 1827023)) (node (lf 68726792478821) (lf 8560172037099036901396) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 87421711769747) (lf 3309933) (lf 9445624781828193304636) (lf 87421711769747)) (node (lf 138001528610971) (lf 9150422815860589019164) (lf 138001528610971) (lf 138001528610971)) (node (lf 14295834777) (lf 1112511164086730778) (lf 14295834777) (lf 14295834777)) (node (lf 8121131109) (lf 8560172040397571784730) (lf 8121131109) (lf 8121131109))) (node (node (lf 123705863938201) (lf 1035935127148740636) (lf 1153042464845594716) (lf 123705863938201)) (node (lf 12953575611) (lf 9150359772062875484200) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034775) (lf 13960085623) (lf 53332690034775) (lf 53332690034775)) (node (lf 114852675792889672658419772) (lf 999906880153960516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 128104984289445) (lf 878307492936286266) (lf 128104984289445) (lf 128104984289445)) (node (lf 127007083520135) (lf 9371846803936382615596) (lf 127007083520135) (lf 127007083520135)) (node (lf 125909316706469) (lf 1153057309057876060) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227907) (lf 9445615761434799013924) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10182981059645553180693) (lf 3162439) (lf 1153024870512066620) (lf 10182981059645553180693)) (node (lf 466967) (lf 7895918118056491204636) (lf 466967) (lf 466967)) (node (lf 46734814781461) (lf 9298276015816687157320) (lf 46734814781461) (lf 46734814781461)) (node (lf 13503584176538181550126) (lf 1044916484659019796) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 6241361947) (lf 3408249) (lf 9445777904215524180028) (lf 6241361947)) (node (lf 68723570860061) (lf 9150539909450900865052) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376087635) (lf 16577593504) (lf 6376087635) (lf 6376087635)) (node (lf 16443547861) (lf 8560289133987883630618) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351717) (lf 878297596123529256) (lf 1153042459476721756) (lf 1351717)) (node (lf 1441222253865304120) (lf 8265042157312772997160) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 9371954918371161129118) (lf 882808885621522483) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 130855843659886) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 1116999922857476160) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 9371954890327439704108) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118569510) (lf 1153052358504087662) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3277077) (lf 8781695104366632828964) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597587) (lf 3375401) (lf 1071960072789655594) (lf 1597587)) (node (lf 1360147564766552102) (lf 1035945575126450262) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1925327) (lf 7084387492795500675124) (lf 1925327) (lf 1925327)) (node (lf 66527500738633) (lf 792723704303091732) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10671562903) (lf 3408215) (lf 130855843790958) (lf 10671562903)) (node (lf 4362543157) (lf 7084324429206577840156) (lf 4362543157) (lf 4362543157)) (node (lf 121510330671253) (lf 9372081021903331885156) (lf 121510330671253) (lf 121510330671253)) (node (lf 130857454665904) (lf 738675008532152346) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 990895282651873428) (lf 878287699444989976) (lf 8560289157077627813956) (lf 990895282651873428)) (node (lf 139100906021021) (lf 9372062967922403770396) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057749) (lf 135800692768804) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018089) (lf 120957017227306) (lf 17249018089) (lf 17249018089))) (node (node (lf 6641602578041397330052) (lf 1008900880973979692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602263833815416992) (lf 7379481350381815316524) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345474257) (lf 1112516664463523908) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841377) (lf 114360215486500) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 598041) (lf 3473717) (lf 120960238452778) (lf 598041)) (node (lf 12953460905) (lf 1144040762276560998) (lf 12953460905) (lf 12953460905)) (node (lf 1695823) (lf 9372080998813587701818) (lf 1695823) (lf 1695823)) (node (lf 16712016041) (lf 999895884232376340) (lf 16712016041) (lf 16712016041))) (node (node (lf 12416458905) (lf 3391845) (lf 1153052358302761070) (lf 12416458905)) (node (lf 12416524441) (lf 9150368772665060474908) (lf 12416524441) (lf 12416524441)) (node (lf 16711868629) (lf 135799619026964) (lf 16711868629) (lf 16711868629)) (node (lf 2056439) (lf 1044931880908816410) (lf 2056439) (lf 2056439))) (node (node (lf 12819095707) (lf 878288799225069596) (lf 8560280150977884684358) (lf 12819095707)) (node (lf 9298023808193998979228) (lf 9298122870339612098590) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139103322218701) (lf 130853897093162) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846250171) (lf 882808891795603516) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745419399) (lf 1144021519413788718) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 8265006130714777223212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 122059750793310) (lf 1876069) (lf 1876069)) (node (lf 17249067201) (lf 936852087592419364) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 14161191059) (lf 3375425) (lf 1153049056546455594) (lf 14161191059)) (node (lf 134702859493557) (lf 7379562404179991855128) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 9298122893429356281928) (lf 14027432137) (lf 14027432137)) (node (lf 68726792429613) (lf 8117459186528457113620) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 102815008776339) (lf 3260783) (lf 114361826639932) (lf 102815008776339)) (node (lf 1126003273486450842) (lf 8412580074508629049372) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711950489) (lf 1112519960179884058) (lf 16711950489) (lf 16711950489)) (node (lf 8389566549) (lf 8560181047596826542106) (lf 8389566549) (lf 8389566549))) (node (node (lf 1008894837821505688) (lf 878296495940796446) (lf 1153043564357222494) (lf 1008894837821505688)) (node (lf 12819325103) (lf 8412499016312405999656) (lf 12819325103) (lf 12819325103)) (node (lf 52232909938719) (lf 122057804611678) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224768189) (lf 1153029267484835908) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8560118009301034123428) (lf 1008913531397734458) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486430125394151096454) (lf 8486457131592242069548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705543946405) (lf 135804585082974) (lf 134705543946405) (lf 134705543946405)) (node (lf 3416479) (lf 990906278237405220) (lf 3416479) (lf 3416479)))) (node (node (node (lf 99516339658901) (lf 3293511) (lf 999906881227702340) (lf 99516339658901)) (node (lf 1515699) (lf 9297870667660967264284) (lf 1515699) (lf 1515699)) (node (lf 12544308438262509879316) (lf 9298185950421209350228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16040911055) (lf 738678310154043418) (lf 16040911055) (lf 16040911055))) (node (node (lf 51131384569877) (lf 3506553) (lf 936857587298123844) (lf 51131384569877)) (node (lf 35738221912093) (lf 9150548916650155622428) (lf 35738221912093) (lf 35738221912093)) (node (lf 8255135771) (lf 127555362619496) (lf 8255135771) (lf 8255135771)) (node (lf 1040503) (lf 9445777885523826507802) (lf 1040503) (lf 1040503))) (node (node (lf 55528357437477) (lf 900827139132686376) (lf 1071978764487721054) (lf 55528357437477)) (node (lf 141300197744817) (lf 9298059825442386935848) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010329693) (lf 114361826246707) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457138711704186634616894) (lf 120957017358428) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4094009387) (lf 963880284506996808) (lf 4094009387) (lf 4094009387)) (node (lf 1044949476249747652) (lf 9371972904725949218860) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407277777095) (lf 792718206744870932) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522841) (lf 9445804912619148918820) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 548883) (lf 3293467) (lf 120958090969130) (lf 548883)) (node (lf 7315234853) (lf 1135017070347386952) (lf 7315234853) (lf 7315234853)) (node (lf 876623) (lf 9372062976718496792620) (lf 876623) (lf 876623)) (node (lf 9076870068535266394278) (lf 8117261028144852451348) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136283269) (lf 3260747) (lf 114362498285638) (lf 117110136283269)) (node (lf 1564851) (lf 7379454319987958022172) (lf 1564851) (lf 1564851)) (node (lf 14295916693) (lf 8486529217773582450784) (lf 14295916693) (lf 14295916693)) (node (lf 16040927441) (lf 891800697484918810) (lf 16040927441) (lf 16040927441))) (node (node (lf 121506840682651) (lf 3391869) (lf 990906280384888900) (lf 121506840682651)) (node (lf 68723570810909) (lf 9150593952646429409308) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967070931) (lf 140754065555584) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 846766900637040676) (lf 2023655) (lf 2023655))) (node (node (lf 10773348927599370608674) (lf 1035935127954047016) (lf 1153052355081388140) (lf 10773348927599370608674)) (node (lf 141300197728433) (lf 8486511172588747358248) (lf 141300197728433) (lf 141300197728433)) (node (lf 15101321437) (lf 1112510066856788028) (lf 15101321437) (lf 15101321437)) (node (lf 141304358756543) (lf 1153043561135997022) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 999906875724562474) (lf 13221798021)) (node (lf 16040583343) (lf 1035951072684589152) (lf 16040583343) (lf 16040583343)) (node (lf 1679437) (lf 9371846808334429126708) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 738671709997269012) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14429708439) (lf 3277149) (lf 1071977669405294684) (lf 14429708439)) (node (lf 4362543129) (lf 8412490002516081475612) (lf 4362543129) (lf 4362543129)) (node (lf 52232641372183) (lf 98418103058452) (lf 52232641372183) (lf 52232641372183)) (node (lf 958547) (lf 114359544397850) (lf 958547) (lf 958547))) (node (node (lf 1288081172555055126) (lf 878304192119652376) (lf 8781695121958818873412) (lf 1288081172555055126)) (node (lf 139101174472877) (lf 7379472335485979164702) (lf 139101174472877) (lf 139101174472877)) (node (lf 105180088500219139439820828) (lf 135802839924778) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8523849851) (lf 140748226822186) (lf 8523849851) (lf 8523849851))) (node (node (lf 8412526040113757855876) (lf 1135014320024813612) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1614019) (lf 9150395803058917769260) (lf 1614019) (lf 1614019)) (node (lf 17248821409) (lf 990900781685899334) (lf 17248821409) (lf 17248821409)) (node (lf 70926889590881) (lf 1071946878649974820) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 147339658756124) (lf 3424567) (lf 140751448047658) (lf 147339658756124)) (node (lf 1482931) (lf 6198808653873847435288) (lf 1482931) (lf 1482931)) (node (lf 14966989007) (lf 8486511185782886891584) (lf 14966989007) (lf 14966989007)) (node (lf 7315742763) (lf 936852086518677524) (lf 7315742763) (lf 7315742763))) (node (node (lf 50031738724379) (lf 3457383) (lf 8560172059089269456956) (lf 50031738724379)) (node (lf 34638710399019) (lf 8412526031313100505116) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711868617) (lf 1112492472388780058) (lf 16711868617) (lf 16711868617)) (node (lf 2056403) (lf 936852086921330714) (lf 2056403) (lf 2056403))) (node (node (lf 88521357631641) (lf 878304192388087836) (lf 8781695123058330501190) (lf 88521357631641)) (node (lf 8523358271) (lf 6862963506918730334248) (lf 8523358271) (lf 8523358271)) (node (lf 9298167940976811344076) (lf 135802303938620) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68727732019293) (lf 1044938478381236284) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7046766631) (lf 963877534721294388) (lf 7046766631) (lf 7046766631)) (node (lf 56630151028807) (lf 7822320301741961707564) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930430971941) (lf 16577593452) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224555201) (lf 9445579732637779984420) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 29139004497941) (lf 3547567) (lf 891816092124102716) (lf 29139004497941)) (node (lf 134702322458773) (lf 9371846792941266337816) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107619411) (lf 8486529204579442917448) (lf 6107619411) (lf 6107619411)) (node (lf 110016824868412175078228012) (lf 114359142285332) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 981886983818403986) (lf 3359091) (lf 8781641074365243818044) (lf 981886983818403986)) (node (lf 35738222026781) (lf 8486403079600620503068) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117010369560772760) (lf 16577331360) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980582645) (lf 1044949473094860826) (lf 16980582645) (lf 16980582645))) (node (node (lf 1335331) (lf 954870333990141982) (lf 140751448047724) (lf 1335331)) (node (lf 17114325151) (lf 9297996775047603634216) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862871) (lf 135805256728680) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664395965) (lf 108862389452870) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 32438747504683) (lf 1144021520219095098) (lf 32438747504683) (lf 32438747504683)) (node (lf 7047028807) (lf 9150548925446248644652) (lf 7047028807) (lf 7047028807)) (node (lf 1099005867796758692) (lf 1112519965414375528) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178765) (lf 1153035864823037988) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 140749300564010) (lf 1204357)) (node (lf 11812577444) (lf 1026937276360065108) (lf 11812577444) (lf 11812577444)) (node (lf 12175328519692063703106) (lf 8412580084404233699374) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 1908841) (lf 882793497827508244) (lf 1908841) (lf 1908841))) (node (node (lf 7822230218758660702340) (lf 3375445) (lf 108863463194694) (lf 7822230218758660702340)) (node (lf 1564823) (lf 8486258964412544385052) (lf 1564823) (lf 1564823)) (node (lf 14832804037) (lf 9298194964217533874272) (lf 14832804037) (lf 14832804037)) (node (lf 16040730801) (lf 1044923084815794202) (lf 16040730801) (lf 16040730801))) (node (node (lf 103914654638229) (lf 3539325) (lf 1071971073677705284) (lf 103914654638229)) (node (lf 106115557187741) (lf 9150611967044938924060) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846119067) (lf 1112496871106445348) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950943288) (lf 990882088713158692) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 125906229436579) (lf 878297596391964716) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695649) (lf 9298185926231953539112) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821471) (lf 1071960077420576828) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106334) (lf 130852622024812) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1237127) (lf 3359023) (lf 114362497417258) (lf 1237127)) (node (lf 11879702701) (lf 1144037463741677664) (lf 11879702701) (lf 11879702701)) (node (lf 7315628109) (lf 9150485882748046737466) (lf 7315628109) (lf 7315628109)) (node (lf 15638257865) (lf 81371108556820) (lf 15638257865) (lf 15638257865))) (node (node (lf 1261038683667218452) (lf 3211615) (lf 1071978768916922462) (lf 1261038683667218452)) (node (lf 12953526453) (lf 6862972507520915324956) (lf 12953526453) (lf 12953526453)) (node (lf 14967038163) (lf 891811142442729492) (lf 14967038163) (lf 14967038163)) (node (lf 811091) (lf 1153006175592464410) (lf 811091) (lf 811091))) (node (node (lf 105014166282395) (lf 963877532842246168) (lf 9445804930211334963268) (lf 105014166282395)) (node (lf 139100905971869) (lf 9150359766565317345310) (lf 139100905971869) (lf 139100905971869)) (node (lf 105181121531399715324264476) (lf 13960110122) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 17114833147) (lf 13960085664) (lf 17114833147) (lf 17114833147))) (node (node (lf 6912598055) (lf 954870335063883822) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 7379535393577343860780) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 108863664521286) (lf 6778806307) (lf 6778806307)) (node (lf 141304359002361) (lf 114361021792292) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13825851526) (lf 3359035) (lf 1071977664975962154) (lf 13825851526)) (node (lf 1482805) (lf 8412417942723020161048) (lf 1482805) (lf 1482805)) (node (lf 16040714439) (lf 9298185939426093072448) (lf 16040714439) (lf 16040714439)) (node (lf 16040943843) (lf 936856484565254164) (lf 16040943843) (lf 16040943843))) (node (node (lf 10404368998033204142098) (lf 3195245) (lf 936857586761252924) (lf 10404368998033204142098)) (node (lf 94905178124558541550665754) (lf 8264979100320919928860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950549) (lf 114361223036954) (lf 16711950549) (lf 16711950549)) (node (lf 9224480056518695862450) (lf 936856484967907354) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123705863954585) (lf 963877533110681628) (lf 1044956073788506204) (lf 123705863954585)) (node (lf 4228243487) (lf 8264916056523206393896) (lf 4228243487) (lf 4228243487)) (node (lf 9298154428528259072156) (lf 135802975027270) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889361469) (lf 891820489096872004) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 128104447402149) (lf 1116999922052169780) (lf 128104447402149) (lf 128104447402149)) (node (lf 98530627489893313900199942) (lf 8486403088396713525292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 140754065948800) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17248821441) (lf 8191237164420267802660) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10182836931263069331474) (lf 3260741) (lf 1044938479454978108) (lf 10182836931263069331474)) (node (lf 9002839869819446395028) (lf 6862900449926877265948) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 9150620998433449492552) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182222) (lf 990873289130475540) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 33537051025429) (lf 3539315) (lf 9445732868219250393148) (lf 33537051025429)) (node (lf 68723570860085) (lf 8265096193911231774748) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376104027) (lf 13959954483) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 8191345245313766752282) (lf 16980549861) (lf 16980549861))) (node (node (lf 11208532131) (lf 1135014319085289502) (lf 1044956067077619804) (lf 11208532131)) (node (lf 11806492703664705601592) (lf 9298023796645367906344) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9371954918371161194702) (lf 140749300564019) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153060609606779068) (lf 122059750637662) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10994736874783114616866) (lf 1008913531800387648) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 128106595147973) (lf 8486511174787770613804) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029808365639) (lf 135805658841196) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293453) (lf 999889284478255140) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 990895278289027114) (lf 1335431)) (node (lf 1433647) (lf 1144030866671910996) (lf 1433647) (lf 1433647)) (node (lf 1925325) (lf 8486529190285791756334) (lf 1925325) (lf 1925325)) (node (lf 66527500755017) (lf 1044923084413141012) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2080579607) (lf 3490133) (lf 122059750768734) (lf 2080579607)) (node (lf 2023575) (lf 6420241642551826022428) (lf 2023575) (lf 2023575)) (node (lf 14295802005) (lf 9150621013826612281444) (lf 14295802005) (lf 14295802005)) (node (lf 17248690353) (lf 7231862351899992031258) (lf 17248690353) (lf 17248690353))) (node (node (lf 846764701413228692) (lf 3473791) (lf 990899677409542212) (lf 846764701413228692)) (node (lf 139100906021045) (lf 9298194926834138529820) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555816989) (lf 1044933530847346724) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018101) (lf 107762877497386) (lf 17249018101) (lf 17249018101))) (node (node (lf 125906229469349) (lf 900827139401121836) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595545760) (lf 9371981909726180720680) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101305041) (lf 135803646279748) (lf 15101305041) (lf 15101305041)) (node (lf 9408965512754617893054) (lf 846766893926006820) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 108858899480618) (lf 13356032135)) (node (lf 106114751766697) (lf 1144039662764933220) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832771277) (lf 9298185936127558189114) (lf 14832771277) (lf 14832771277)) (node (lf 15638241449) (lf 891809493175287828) (lf 15638241449) (lf 15638241449))) (node (node (lf 101715631349909) (lf 3440993) (lf 1153049059767877736) (lf 101715631349909)) (node (lf 12953526441) (lf 8264925057125391384604) (lf 12953526441) (lf 12953526441)) (node (lf 9076798001593970114710) (lf 1112511163684077588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007267) (lf 114361021710362) (lf 2007267) (lf 2007267))) (node (node (lf 14966595743) (lf 1116999920173121560) (lf 114362497728582) (lf 14966595743)) (node (lf 9298023808194401697948) (lf 9297996769550045495326) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709890928845) (lf 135805256138794) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114816747) (lf 11812470892) (lf 17114816747) (lf 17114816747))) (node (node (lf 15503532199) (lf 1035935128356700206) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565911115702338) (lf 9150422824656682041388) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15504007331) (lf 1153057307581481030) (lf 15504007331) (lf 15504007331)) (node (lf 17249067257) (lf 96768029982756) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1812111379) (lf 3506491) (lf 1153043558988234794) (lf 1812111379)) (node (lf 93091568007182266614972436) (lf 9297933715856727310360) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1958095) (lf 9150539933640156676168) (lf 1958095) (lf 1958095)) (node (lf 59930565189677) (lf 882786898073387028) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 102815008792731) (lf 3342701) (lf 990906279848017980) (lf 102815008792731)) (node (lf 855787295844221082) (lf 9297996768450533867548) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711852185) (lf 1112516661644951578) (lf 16711852185) (lf 16711852185)) (node (lf 8121131093) (lf 882790196608270362) (lf 8121131093) (lf 8121131093))) (node (node (lf 123708011454621) (lf 1116999920441557020) (lf 1044957173300133982) (lf 123708011454621)) (node (lf 12953575599) (lf 9297933724652820332584) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701911) (lf 16577593520) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658288700) (lf 1044942876427747396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128105521160357) (lf 900827140340645946) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023044231) (lf 7896161321232462676012) (lf 127008023044231) (lf 127008023044231)) (node (lf 134705812644037) (lf 1044957171353976926) (lf 134705812644037) (lf 134705812644037)) (node (lf 3318163) (lf 936857585150640164) (lf 3318163) (lf 3318163)))) (node (node (node (lf 99516071190675) (lf 3211591) (lf 891820490170613828) (lf 99516071190675)) (node (lf 516135) (lf 8264852999531353325596) (lf 516135) (lf 516135)) (node (lf 51132995510293) (lf 9372062992111659581512) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114718443) (lf 8781695095570539806740) (lf 17114718443) (lf 17114718443))) (node (node (lf 51131384569883) (lf 3424633) (lf 1071960072790048828) (lf 51131384569883)) (node (lf 35738221977645) (lf 9298113862040845713436) (lf 35738221977645) (lf 35738221977645)) (node (lf 8255168603) (lf 120958292852828) (lf 8255168603) (lf 8255168603)) (node (lf 16443547829) (lf 999883786920116250) (lf 16443547829) (lf 16443547829))) (node (node (lf 29140078338083) (lf 878300894658461736) (lf 1044957166589247582) (lf 29140078338083)) (node (lf 106115691421873) (lf 8412616109902717845544) (lf 106115691421873) (lf 106115691421873)) (node (lf 9371954918370892693662) (lf 882808889044140092) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023726687) (lf 140751448309888) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 33538124898341) (lf 1135014321366990912) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035269) (lf 8486529189186280128556) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777123) (lf 1153057310265835630) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375385) (lf 9445777891021384646692) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597603) (lf 3424553) (lf 1153024867290284074) (lf 1597603)) (node (lf 11879702695) (lf 1117010368419266646) (lf 11879702695) (lf 11879702695)) (node (lf 1794243) (lf 9297996781644673400884) (lf 1794243) (lf 1794243)) (node (lf 66527500738601) (lf 7231862348601457147924) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14429659287) (lf 3424599) (lf 140751448440960) (lf 14429659287)) (node (lf 3825639465) (lf 7379472334386467536924) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 98417029316628) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753461969072) (lf 9445471640749164757018) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 990895282853224596) (lf 878294296514854936) (lf 999906876664299588) (lf 990895282853224596)) (node (lf 106115557138605) (lf 9372080982320913285148) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332555767837) (lf 1153019921904435236) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018041) (lf 122056528871466) (lf 17249018041) (lf 17249018041))) (node (node (lf 8412526040113757855906) (lf 1008913530458210348) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1597507) (lf 9150368781461153497132) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 1071964475467087940) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023841345) (lf 990882084149346340) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 598057) (lf 3506485) (lf 122059750096938) (lf 598057)) (node (lf 864788446912544936) (lf 1135043458626453624) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6375989319) (lf 8412616123096857378880) (lf 6375989319) (lf 6375989319)) (node (lf 15638012073) (lf 1044931880506163220) (lf 15638012073) (lf 15638012073))) (node (node (lf 828750302635278484) (lf 3457381) (lf 7305793462074738245692) (lf 828750302635278484)) (node (lf 16711622825) (lf 9297942725255005323292) (lf 16711622825) (lf 16711622825)) (node (lf 14430150809) (lf 98417029365786) (lf 14430150809) (lf 14430150809)) (node (lf 2023651) (lf 96767358894106) (lf 2023651) (lf 2023651))) (node (node (lf 14966579355) (lf 878294296783290396) (lf 8560289158177139441734) (lf 14966579355)) (node (lf 1564735) (lf 9298185920734395400222) (lf 1564735) (lf 1564735)) (node (lf 123709890863261) (lf 135805658841130) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846119099) (lf 891816091050360892) (lf 16846119099) (lf 16846119099))) (node (node (lf 15503581351) (lf 878304193998700596) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 8412580083304722071596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139264581) (lf 135804585902174) (lf 57731139264581) (lf 57731139264581)) (node (lf 17249050873) (lf 8117414159328276348964) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10403111059) (lf 3408193) (lf 130849266565162) (lf 10403111059)) (node (lf 101716973625493) (lf 7822284261949826400280) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 9371909869724328706120) (lf 15101206733) (lf 15101206733)) (node (lf 13429788191944845590604) (lf 8560181044298291658772) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 120409073901723) (lf 3285391) (lf 1071971073140834364) (lf 120409073901723)) (node (lf 1126004372998078618) (lf 7822320292945868685340) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711753881) (lf 135800693194788) (lf 16711753881) (lf 16711753881)) (node (lf 8389566517) (lf 891797395863027738) (lf 8389566517) (lf 8389566517))) (node (node (lf 8265006124671624773784) (lf 878297595452440606) (lf 127557308350568) (lf 8265006124671624773784)) (node (lf 12819325087) (lf 9150368779262130241576) (lf 12819325087) (lf 12819325087)) (node (lf 69825364418591) (lf 135804585640030) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 114362498154566) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1044931881915957412) (lf 1026927929907249210) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8486466157489704943750) (lf 9150539918246993887276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099005867797004484) (lf 1112519964743286878) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3514795) (lf 999913477492162596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 117108525703317) (lf 3342663) (lf 1044942877501489220) (lf 117108525703317)) (node (lf 1564857) (lf 9371657643955939688476) (lf 1564857) (lf 1564857)) (node (lf 12544308434414017740820) (lf 9298185951520720978006) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16040911023) (lf 87971265331226) (lf 16040911023) (lf 16040911023))) (node (node (lf 6241624093) (lf 3539321) (lf 8117459212916736180292) (lf 6241624093)) (node (lf 68723839311917) (lf 9298122869240100470812) (lf 68723839311917) (lf 68723839311917)) (node (lf 14967087323) (lf 135805256597608) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 1071941381092376602) (lf 974951) (lf 974951))) (node (node (lf 55528894308389) (lf 954870334661230632) (lf 1153043558988349534) (lf 55528894308389)) (node (lf 141300197744801) (lf 9371846801737359360040) (lf 141300197744801) (lf 141300197744801)) (node (lf 193520556818524) (lf 114361827221564) (lf 193520556818524) (lf 193520556818524)) (node (lf 115457138711701987074490430) (lf 1071977668331552860) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 59927477723179) (lf 1008916280780783688) (lf 59927477723179) (lf 59927477723179)) (node (lf 647245) (lf 9150620983040286703660) (lf 647245) (lf 647245)) (node (lf 128108608413863) (lf 6936669407425293664276) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162395) (lf 103365904662570) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p38352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92416d530ba61615d216cc24905b14c3e05c815ca61b05840ae82b907294c1e0069306a6171a0402848e991d21ac2984c01703414c1e00b819ca60b005402648139176204a981c5bd0cc54c0600c8424a5ef10e497b52ff851e0e4a97bc3a725ee151a97ec49b09124baa97dc12100a14be601283c2a5ef126c24492ec8fe723c43f952f591ee22da979c7ff25e32404434489f91f2227a977c4bb0ae14a2627f9288a5db1094975c6510c9e1b3a974c1a325cf097c14c52e5a272110c89952e3886e167c23152e1803a1092959c59525654b7e3c68574a5bb14d421251d78872475a96dc73505b14b661d686cea5af02f40b152d587f6118a969c57d0a5506261278188a5a3097c04752cfa556058a966c85b0fe14b2e2478548a59313fc2ba52c78de21daa962c05b23b54b0e02d850b01c54b0638487050af14afe20a8411257b1c24382856e9ff317142e48ff8a5770a243668606a57317240e488cb91960ed295bc11302c94ad6111804e900b237c40252b38f0a15d23aec75d0ec61b3a958c0b9092e022a957c20d047d4ab694b88a8a5570dfc1c78298a55309341258020a54f467c33252a59166235433252a38bfa0fbc1ee52a1826e15c294fc025087212741de529d826604d414c529b835a17c294cc433008e467c3315297916623522bbc027078115ce2bb841b0ae54a5620e84230ae1482e382836124151e4e3828792a5270c6c39a876aa523091c03e82b304d90b5e12482d6a51f02e40b2528d81ea3cc2945c59b0a994a262c5854ca50f222c20742d786be0b5a91bc26103bd244691b8910919f240c4675285a41a09527cac17b1f294a0e1ad87bd07350b3e12180c3059d4a0612182cea4ff217493ec913122149ee38182bf0e4549e6147839aa4ef055c1cc486b920621aa93ac0cf24e7468c3f352718fe2216c439483b91f220ea937c06b04a9213e489884ea4db08e4107526b9ea603d474252699ca203d470052678c6e487a932c63124c706dc3045261872e0a3c05f44ab8136119425552018e060afc900525f8e0a159c3c9828f096d49760339213a426095292dc7030c721c8a92cc1f91fc5491e923839aa4af1c0c900525589061b3a929c6ef0ed1489637d82a32449494605c8088a49f18f490b52438e060afc3739242a49b1bbc3b5524b856e0d6c11e8394a4930e54923c28d03b5491638182bf248718f43915241810615228d4c6fb0dae465c389889ba46e226a420c34306d5207613d91a910391f863f0884084ab090412a523f8e0a1cbc3c7523d91ea22464848890a477091c19182af0de609b291cc7070c56483a421c27b0e26210c91bc91311e520864728820a46b092439d82dea467092418682d6a463218447bc8f911ed388e17b92269bf7388c07a8dfaa45f1f7c47e4271848e09c2916c72f0ed548ae41088e511f548a612382af04d9489e15586fb04821b640bd92258e26094c911c83911e9488611d8398a43f1bbc2ef8e498d8a1da26ffcdff01ea392278fce8d05923c7a90ec6f30ed921963f088649bf31fec6fc521b8b2e151a90cc065015d231e47288c6a42f1c0c37682b50e45485603580aea427484405747e391361f8c3fb80ae91cf1f8c47386b0a42320e43fc520f8b621822906c85f1073242441c520b8e761e4a904c7e3108609ea3eec8390fba217c1b5520790c2207e47c881e9187244c461520584f646a43fb5203837e19fc30552018dce1c8a8ffc6c9053147f637b826e8ff703d470947df8fbe1fea8fdc2490e0a1cec36751e38dfe16b48f1426b848e09aa137c24704dd47e684091f78e9641ea8f6d1ed23eb07e4103900ca3e740348f8c2091ffd47be1a481e70e520b3612182cca3db3edc1008f94a3d7083c18f81a2a3d310cc10086470cc9479e489889aa3cb1cbc3c851e3879217ca8f0c59b017204440b251dda3ba01c28efc16f0385477643787f591be1fd28edc50501c51dce12482d90d7a0a62134c24704d11dbe3b986b50edd476636285e096e3092416b45e786860dcc13d91a910b9178e38381bb0b6e181a1cec5e30d6e179a1ccc39d04fe0e625b6cb7116d61e845b651a5881e011c8d28880a3af044424e8548a3ab1bd42ef51d3857a078a1c6c38d06fa0a628e8c4b307b5232e43886270faf1f5c46551cfa37e47048e6c8d110db23c443651cb856e078c8e4c28d072912b638084ac843b0874419c27b106623e442343dd87520f7248bc6fd06a21dfc10e8917106b239441a41e5836e182a0efc1df050207928e3c5930aed47160df85b10c0d470e48088248fb71f6c43f51c1874210ac2e283b4a37f10ac2e28662a37b0abc1cb51bb8fda46e646f88a6a36f0e8421585cd076946d62e381c9030946ce37786ce90531f5c41451b187420ed40c391af90e220664598818a35b24244744875920221d28d5c27b106e46a64898842a343007c00891a0a34f20948d2c9010fcd464e1b3872f2325468e48087fea34310d41df519f91aa22cc3f7519d8fd6205e4788816a337112c027427984ea09e41b748b9917622e28ccc3410486079c17282cca32f119425451958a3e16028c9c7050ad61ecc3c951918e0e06dc14c518f86c21cec16d518d88ae014a8c5c1bf0c19462614e824103020bdc12941d183b2074414c4c818dfe1c046404c0b86820d0c60545f18b5a17c2386c6fb0e19) (ReplayFast.packedGroup 6 0x15c069531f8bda0f4298ac6712617238443e52df80b6038a3edc7db087a4b7c95ac13721b2110c21f90df219e00cc95a9068a5df10e4012849d07854b7e3ed9197a32e41a296dc4f924e94b5e05880b705314aee2fb85baa573088c959c45700a14a8e1c88160a53f11440198052a537016c04552258a02140c2ea86ce8bfb17f41ee51d188a200cc02651c787164b5a8cbc43d00a20134111803321be1104867491388ae4c2a484c45525dd232e1d088ca920f1af498a490387d24ae2480c6d9244923e622992b291e3114c96f44ab8e0212aa477c6ff25351fee07687fa91db11348e848eb888e471a2f8c6ff0be117ce37f85f28beb1bfc2fa43b387420eca1dbc3a1076d0ed61d083b48597090c16544a98e0212a2474c701232d1c4637d87108e2b1bec38a470f8df61c3a389c6fb0e251df637e877c8eff1bf43bf47818dfa1e023bdc6fd0ef50f361d183cc87a30e8c1e842538482094a12bc24104ad0f3e1d183ce91cb040c98f48bb84924b6a449c4552641219e22792a290b3219c42c482390ce208a3fec8670ff9211647c884490b723e4449400b90b6002a415c85b1055206e42d881a9013216c404488192062202450c8bb1141225e45d8896901722ec40548bf91ca22fa46cc90911d122f64848906915b242445e485192122142417c913105d2036489880c8fab23c43ea487991e221e2234c90108d1212648088488fa724043e9488d92022362444c90111591ac647786b0910f23b4358488591d61ac2234c88d08d1103e443840e9107221420748819106103a425c889081d2126440840e84f7212c13d4847909209ea422c84704f51f66422827a80171f6400547d58faa002a3e9c7d3001549961d083e90b8a10ac9a052638e0e498a92dc70724c9479638291e4a4970afc92d4577874e15da901c7072405483e383920ea4871ef492551c58e0e47120f2c70703c947061f491c087bf0ea41ef43d987520f623c7c7050f1d0b7e12482de85bb092416e47978e0a1e5a3c8c7050f2111c61d584708e471c0c39143bd874e0ef23cac7050f29018e126806284db091c13646098e0e18228c5c70723151836383860c8c0b1c1c30251898dc64622303c7070c0d182e383860a87b70ea41ed45bb875a16ea1ddc3a707750f0e1d383c287830e9c1e043bf874e0efa0b9c24b02e512de38484b6a1830e9c860422588ae0892361c6c32575360e1d3929e9aff1efc9214c818df632023edc7db219e41a486e8d831afe10cc0198451009e013410b821f044604840968137253a405486f8ec721b20e2c323820109f24d5c9ad8165016e49d4723535b8af61684870877711bf19cc2b288dd91ba22c646f88b0a4eb03b493a535781d60444723927580ae49d40235335853202dc12f8088a59717e436750c1804e10e424d85dd07853ef62cd87f09117140c99a47f188724b2a3edd06921ba360c6bf87db0fe203ac4458e4711ab166c8f080b909260e2c0ae929d0062087c02788b38822106c2a4488b81d6360c6bf80ed1d8e166c9a847f1805a43041f28fbd08660e8c2cd933d008e1fbc3f888b310b62354439888b076611cc80a8647081e199427687430a954d4609691db02c2005402f837b0716012c950c21f0531238645988e09f7b10cc1d181071d8e4cf402387f110b6222c43f83cf0946166c80a8647081e13b427c90d908aa4a823edd0dd0fb60e442d08fbd01d605940b0812d1d8e03b49ad50db8ba6175c3674fbd9f7a436c9a8935726b14d6e05c8e46a6b310e41d3848f07854d5e2de901525f3191c10092988fb743743ed83e721b64be47de47dba5f21f6a9aac7770ce51f6e86e8fbd0fb54d3622a84ff0b164a827dec439074e0fe4247933b07760ef47de85bd001a081c9a647dba1ba436c3ed935108720e9c2cd848f0a9215441e1850324991f6e86e90db02224d440838ec70872166c24787daa6a300340138fbd040e171c9a6d2990c8a437c3ffc45725691f6e7238057074e437421983c30b7a1f6c7de8207008e4a643f3840d0c8a240486f87ff08ae088c97d80ce8fb716f401690dd1b0635fc2ee934d0fb6074c0e6929d26a2058c05a8299044201449a9c4570d314d4694e837b04620a64017804a8fb71f6c11f934f84461a623edc3a30716054c9148723033a13940b384a300160f3c3ed87d8a69b07d494c934b8c8e40529a4c02303414d1e056812102b94be621c83a701d6166c24785510a9214142818ec70ed603b437792f91c8d4d163228672a68717b43125341876a4cfe8e68662a67b080480a533b874e10e42478027077946b63a9852a834f09ec35891ad1089067e0eb82988023069c008819e844b00c4112804ea6730abc15c8088a66f04ec14c53358a021b3a972d2e5087e11048ad533385720abc047533181e63a22426c27b10ce2132997c71d09d520064818800a65b0e9c21a83bca643142c09f9320a6573d0c07a8e828fd3240c3f44d859b0a361c14c5329874e009c1df5327a1861d2c866518f8492463a992c9ef13f21e844fa48a7914e237c437532389fe1522990d30501c53bbe07980ff1ddd4c7e09692c4a63b1ce43c952f197322e243d08b9a9ceb39d423b9124904b4bc4412531b811e047297fd2ff017d0b6e124835f05b54c6607f80f31d154c5e263856ea62b1b1432886090d054c4e3408574a623)) (q (ReplayFast.packedGroup 6 0xe2c0b25471826a346468b8031253a4b5c0b2838b1f6951be1d988a70a4d51a63bb8b0a8163346468b80eb28d23c447da8fe1089651bc74d80f301ea3f047f483850b3e05940b080b1016e4a84018929ca8df03ac68c8d1711ca04b47f4804d00a203fc01882211f824b5c1c2815aa8db112ca35c12d009951a671280eb01f603b407c8fe91d363f047888fb5025a0e140b0859f1fc1519e12d8088a8cb191c0f943cf805a0f3aa31c44b00ca0ebc9bd83e51fb20ea401991d107ba0f6c02780a7096200a4788812d00c600842db945aa51713e4945546184023e8aa2fc19d034218cc90b545d8daa1c32a2dc67f037e181a954c099054202bc3fb87f923ce20e425486a704a906e601092a903720a62903d20706e51cce39887330849516631a94578772177aa2ac3510ef5514e30885f0a8a3003400b81a4a89f089ca26c13500a1512e1d3843908491ece39787b30ed1512636c8712a88f1cb4940531186aa4c42a22c6dd0a461d5aa21c15706420e5a9bfc03326fd510604d8559095950fe393877aa87b1b7415382fb24dd50ee7c48f8d0e963deaa1cc7b106ca1a048f24c6f8dae02bc917871098d30d1c1b74c678cf61e525bcc32f25210b6e06b82da96ef319c5bd8b790c222dda633cc690c3e18646334c6998de18546345437868a127e3d482a9093e1c42a1ac72f0f254b4e27792d288a713fc2298424a82b0e8ca0a54338c4e1f5c43e543186ce1e5aa17c7430a8d433e22a8137219d4a562a4855109da1d0c42488cd0cc9107620e92950ade0d9c3c8542d904220f2a15c35f117550a609b816291ab044446a5427820e4d42a12c1070a0a152224fd23106d9123624f848ca84702f405a8298a843103c8dc8524a83f040c09892dea83b07e40b480470faa1faaa0dc455026e01329dfc455277d506610b8050a82f0e440b250df80ae13cc86f481b9036235aa0ad31f0c8a21e2a09c169030950463ff80312815503e2c88570a6db015c9b6540d826e4ae29b7c13726dd502e95c8223253a0e2c0e9823ea813080480c53c1a7821092961c13f25854fbe37b93eea80f016414c535ba6b6212aa02c7352621500e24b83f90779500624b808ea35f46bc0c253ff804201e40d2538d88824e329fed369076905060a0804ca7f716c436753eba7d6033a9fcd29710954fde2848424a7eb17341db53f38c8e212243cc87911054fc625a83daa7df066413553d7892e4f5a9f6c64703dd4fae00281eea7d31ddc57653e785461c3a9f2c2930451209641283b4a7c710ac1d953e1911222929efc54d0a921bc439886ce8bfb0fcc2fe53dd87520fcc47653db8e760d843c853bf827e142c0268051084a005411093bf01d14f6624793d787da0ef29eac5db03454f4e2218670a7a3161c2a353cfa59a011a9e6c6ef0bc146fe32391bea797110c42452a1809a4a8402753c9856609b29c8d391008d4f1e1ae82d8a78b007c0d053c38282050c14c52a186c64a827a0c10b00b6039a278c4f11e814f0607393bf8e7a0b629dec4ff0a8d4eee1de83bf0ba64daa9dcc24f030d4ede0c78020a76b13e406753b38b32151a968c0bb25a14ec632681eea75f115c02653ad805e00c414c53ab804e1054287850d26be0f0a98fc441263d4cde09e9336910f016c96f854f09fb039c09e88ba89f713ec27e847d112e221a44ac8bf11294ea61b0873b05b102ce05d80b305314e9e011826aa74b00dc14c53a388e6015c03853a1895e11c29cfc6450cc54e760d982288bfb113c2fe539b8afa14929ccc0890df2022a9cbc73505b54e5627c9380a727124c04643cd888217b41e65391a4e20ed29c7c08901161be4135418988e60ec40c4808ca71b1934440538b8c3a2a42457c881115d4e26011808aa693006c0d04093a69209b2046c093001e02329c3c03308a24744027821f253a0e2c05e8164a70b14343674d7d825a35f29c1c35d11754e06076928aa5630094958537b88524dea9bfc451009d4df62e483b4a6f711dc1d9537987f20efa9bbc3610e761e5a442c5b10c0d173e2e788bf11094dd694e804d00a200bc1108298a6e701340178298a6e3125c1e141e983d2034a9b7c4550ae94db627c92871012033a9b5c485092a1b3a9b4c87510d11f9643a87e4a6974d2c052536781724cbe2d3932e814b015c07880ce814302840528020a517015c067465991764a2a32bc477085e196432b852d114e4d729a5d2f326b94cf60b481eea56b1bd42f05197801207ba86fc64702d243760059286a1b3058c0568070a1af0f941d950cf801a0132834c5a702c1405641592869d8f19742964e4787e60f726bec10325bd13c6278843d256a465c27847db90a2217a278d0dd267a1f6c86b843309e204840968ec701ea35f46c0c7e7008d35f63ed90d701ea4374219934b26ad13c686e87db21ae41a421992b921be4cf427893631c8e011c07580f51d8e016c96f80e10ea3106c39f805104420b62278c6451afa36043f792cd252e238441486650cc61d1c3a890cf042e19cc33890150b5a07bc0f88009069a4a1c27886b109e6216494050cf809601440198455219e43641d184ef250d4d960b78020891b1234367491b90b2246a9b1c0fb008d4d8601283c2a537040c94d535f8baa1774367535d88ee0eda99ac02326694d6e4708670a6af468c27980cf000e21229a0c4f32643) (q (ReplayFast.packedGroup 6 0xf461e885a51eb10f461e8868f22561a5c8968695224a2e1c88183e7088217b4458887d11c2311c33787750eee447c2238463082a15d409b8f58970f0f44347912b0d2e44b42228463086e445c019902b0c9a3d64476911f08861ddca7f84ef11bd2dae00693088c53005c2f183dc87a31a3c8958695224a0f841f89103088217b4458887d11c24c541e886950d1e1a5c89683e108c218a489283f12256440c2f68b6b08b211743d0879b170e187c64383851eb1321e6468a27191e321c399924c991b181435b86c50b621dac6454b87a24a44ac88185ed170e260c5c486050e661adc7ac83850ed52dae8959125220617b4458887d11c21104623866f0f421e8c5b54c478c9a40aa5b5cb6b188e187c30285b1188918a6347912b0d2a449431485ed191922c622094dc8c5311841f0868f22561a5c8968695224a0f4476b919b2a02003400b802b0062440c305931f088221f447087d70c5218940e485bd1fa6068c0d09217047622c498ad02b0c9a19ba76bc3e10d1e44ac10b902b0c9a3144646c3f122053146220931529b922c662887a5191921ee2d8860487a30f448868695224a08cc1f393948fcb1114a6643d187a2445c886868f22561a5c8968695224a3d64119844b2336540402881370056440c090911f263e1104a7f84ef0eee21ec458856487a34434347912b0d2a44947ac823d0466167ca8287e502ca058c083811102423b5c72b83d1272b540488143d1888217b401683d110ee50a44009395223d1f9621b9125038a02b4a6f9103088217b401683d100871f940215505a24a0f84971844507ce440aa81c0ad0af6058aa80c033233553fe2be910d0d2e44b2a7ec385256d53ee2048007081653d416494f9900e53de41481f2a9eb0b2407b80d2a9e70ac413454f184c20672a77c1092585531632694c4a9db1c2c90b86290c4a07142de801091bf01340278121042e237aa75c2a304ad53a63a98645254d539e121834b109917ce0d685f28eff0d4c3bf45f38b5a17ca300c457006618041ee52e18a1e0b4c97054e58c8e4992994c4352651173e322864b0b9d212e32381ff0592103c42588051052034c0029464a9771634a5d5419a346470c06881ed02425062a71c42d076552c61fc848f29615386110821f28464a740b154df888a165ca6654dd805a0f42a6dc58908c553664538524a9af01340b1802f00624aaaa1ed42302c546ae8d5943ca9ab18ac8e254d3825a4742a68c41508c5533e0308470a99b0fc423148ed826e4742240c3a907da23b223dc4810d4e11ea90ac2a12429532e04d88e8a993147436e8480a98f0a8c38853a5806a4e929d3c08d00b61bb415a93a7011553163bb866ea98723fc3894c2183962b6e915871294bf18743894a5988ca11f2525cadb149601a40338c209497292c52c806d14bd53062d681a6a97f00cc22883daa97b0ae41cb52e1a5c2039aa5dc44708c5498615c9260a973488c12b54b788720f0aa5ac023011e006c0d14adb94962b140358adaa96700b43e954b188720eeaa57c44b009952b63b385dea957045404654a98dae1c42a53c5390de21da2a52c56b29470d9c3ca54a18df60ab404b8844a93f4d7ca4ec0270785526e17e830305e230725d0cba129322a641718a9ca9332e8417382ed17453e961048fa4a4e749cc82c8209203149ce10081fd21e12eb602b80d324e6011a5d0ca9b17420be45d651f383fa47caa4bc11306713e5e10382011f2d3e960fe82031f495236a468bc317520b8c5dc548da91a2eb41778ba2a91b0ba417d8ba0a3e308048f846698106523210ec1af0439198633084050cd15256088849d004a0242a49c1130eca152aa48c7090e061392a47c0a30041240e1d08902a91b1be4137548b8412081c7d54fb7a0e2080c7db46ada4fa1bf41a894550d5a4822a44c727287e1d5c45e8914a90f124444554858fc21ac2a40d27d1169518e0d585e6a8c30fa41f390fca7cf1b649f3542b909e2412a03c02301114efe2e285c71a194e8e011808d0116091ca035351896e0f4c2754ff3806623b27f4c0f509e6033a7ecc86b26f51546279852a8a97152c20a85509fa304fc9df801900993ed610092a6816302c47884e9b81ce50ac0714e258896118a68cc7770ac9345e40388e3905207c2339c64d086608043398047259a238a058cfe128c63fa42cf94631fd23f447da8fe11fe610cc34b8ff729023f6471280b11a32345ca308047254e1fac3a1874d0fe63f04089838502ca4d442a880ad27463a6aa31cfb51fc21a5c7fb8ff3290202c43a59461254f10cc95380469fa33ed47f08ff308661a5c7fb94811fb2389421a843708ba3f447f494630e9621c494b94610cc9520e08391daa9031a3c7f986451fe951fe28581310ae151f69a0807305de14b2a3dc7530a59029627980a4a8f3229c29654778b4e0e240b25471901222aa7eccfd91e213fb609c81629fb33ed47f0844b28e2040c74d81111fd213cc218810f1f823fb495c91d100a23fd47ec8217074611047d1864d03fa0b24943882b03e13fb67e08e9b0162048409b8fed28f24dfc7ec843f28ee1a3c7fa54779f4610c4a3b54798862088c7fa8fa3088651de32681fd28eb4d5c6c054719fc23c44a3885a51a32345c0b0815d1f6a112c028821f06f64b5aa38cd191a2e112c09985a528e23ed49509473816e) (ReplayFast.packedGroup 6 0x17347a64f118b9a171478855d79a2e0332aeac2470496068aae9c4db09aa151a134c19105620cac13455d1848e092c35d86cd0bbe068aae7c10901cd573608a8548ab97191c0fd933cab934cdc96255c78c8a4cfaae2c4f301ee212aae1c35d045157062b687d0a9570984a5552e782164b1402d8091027604f49734f4388a23d0a982c455027e4c1407455bf87d24262aded3a90ae9073e1f29086833f073c0cf55bb90a21f62adcc25909e156de28280e4a7bf4f7c21253dda3a24f749bf55b5821a152aa43c3e907ca44d23b3d3150a921d9c44553158a9a521c2a54f418a0a4c52745c5051e8137e607c8e108ff71fec6fc80fb1d154ede0cd93b6a693003c9a455b3848e092c0d255b183a6097c00855af81fe3db2ad6c1fd04063e72ab8c11f2ae2046aad4c42d01ea56a4ad5d1bb008d05060178140ab5313cc07a852a8af31c1438481370af1569e1c2833ca6eb008c9ba801128a206940e681d32b42092c9b95375848e097c9ba82932b4b00c495055a384420142acec03323a204cc9504f438e0e1c2401983de9c1b3d0c07f80fb1c193d0e7a180f91c253d2e7a580ff1efd19660968505020e476c07280152b421962938c04724e20eca7e2d59d1f8a07f47d355a1844204d402552f3a6f64bcc052559f870a0e440f7559d840607e480e559ba6f649c49b155998b9205a47a655979ef603ec70b55958e0e0f7a9d8c1692761564e22083ce89fb016c27e92deab2313e4424558f87d20f841f28ff32269563600894512b1708cc02753cb89de19349e55589805a558aab9c1d32ae5561e27984ef1dc95616126824901cd560e026813b2541560607f84f0aaff115409f804caafb22f4418557b820e04b498291daaaf3016c084802304c202429c2c50f27094c56962810b26294e2605c9388aaef115409b8050aaeb004c00f819caae70964008557180b603a2ab7c6f704d54dce94e9372aadb1c240538298aad70cd406b833c920717b4481535588864d52ab4c3e30769553e04e92a0aa0f098400854e9841253a2a31c2a528c54eee1fc93baa98b48fcaa7549b88865312a4cd49b29312eb60768bac98df0ab463754378da650da32bc40d0cad488e1519222a9f71654a835443801253ea52fc6d514bd47ce17091f29f2f08247cb4469855e510a1d2c3a508d124061208900a7070d649c1552f854654baa8cc34d2a3117ce30a85f2a9d71b64a7554938b42524aa01c02528054fd621593f4a8930a8ca245447869a511aa27c457289d4e8628393a0a7af00949eb536388624d8a9a0c0f1268123be30a88eea67f10ac99f83b4aacf11540a1836500a554b6191952c8cd30acc3344b798de62de2925c6e92495559632681f28127024c00842458c9a0912ab1c3e3263d0916121824503fa07caab0c3e50769557e157839aa8d315f4a34530f8b4a4c3a68cc57d1a31557637b85deaab74b5ca3355598b161522a78c02329e14b1608592c4aaab10dc2cb8e24a7a313fc9e8412f820a0b4409780e0aaa704c4285810501c5537e21b94dea83f17b433853dd86c608a29ecc86b11b5232e2f688caa6e323dc42950f98b4a3892870c44326b507be87081ef21f14bb603b80208bfb00cc2fe52e7a6ca4b9a96cc03327b943d61d592d8a0eb0e9c244853125d91206019848083df41d434a868f03de43d28d7c3a309de10fc42450fb8ad61e4a877c3e7282943a62de83baa1ab00949b850cd8a16507a80fc505020e3ef27e3c43927b13d368d783b483df43ecaa98fc70c8a10cc7a6901f04024994866843503de23343f386630cca011c2de874301d64ca41f083eb21aa1104016941509da146c874859f0a9907be22591c310ea43bc0f7821726fe466c86a802b27cd43be43a843500060024aaa92e3225643a4877955789de4f2aaaac3e107d64c7c86a5553a1f607242e382070866191433188d1102e504c80f53e787ce4c7a895c44722554e0e0a694bc92370c6c9c1477b869a1cb4166891b0ef5488ea97922327cd554602d80e0a6cb0ea401b9364aa9f1e54905835b067155363948756aa971b8c12a47558db61d52995d319265555262ac94caaa8f1be404193c8aa8b1b5430f954385561c3a3aac65d0e520bcc3aa5541855a52a2a9fc49304d954f60d291ecaa2b0d34a8a553ba3ce2412a9cc4d7011154de04c80aea33b4674a09553584023ea2a99c1ab039554c636f8254aa5f1b64129552d855e54ae379826aaa5301f408b55278f5a531e36c94c6a4ff49fca1f55258e524a02a91c3650f295486393877caa3f0d7416f520d86d6483412941eda386468c0f881ed081a0014069551d917a23d224fc6d3093d546e3b2854caa331cb43be551785621bdc0cb826eaa2b1cb42ad877caa270d641cb5207854a481c0e55511856a09b2a87c2b50dda09aaa86c6c50bbd542e10095098866011a441c86d11054bfe15c815325fd541e3c381390ae9237633a88dd0ac55416192839887a30f4484054978712525aa80c7670d9d533627f8447299953fe0198020a9eb09640eb819ca99b16242ba541989e60b24a7a800528314e562108682a62b04f402d93c09fe70ea47f953098b4a118a895c59308c544961598268a23f18d41ce50c984c2016ca034ed788420082647c22326fd0f461e8910c991b080c0234c878dda4a42623d02b03fa43225c3c2fd06d5)))) (q (q (ReplayFast.packedGroup 6 0xe149474ff5991632643d68c4e99bb17342e28ff499b7336c66e8298a843110ca1056678e96578ab32d217034501d643787f500e9598e2f28640acc346e429654218e96191421683a10afa13bcaab9421119a0ec4b2c565f8d8e1da294ac59f086e4a52947c5a5251d569e08896509d5b167c21b854c977f1d0c5df95a70f52485c5fc4e318cc21d0c3a58e3101da413c2cf84370bde3ab2b2ec5cd0b8a02c2b2dc4610d315966322865ea80f0984a0356578b361922af9c24704920ccaa6ed4dd207d4a5621683a10c8a199495388d101d621b4af99294a80f501ca785633a08e07b477656078c8a57baaecc5cd2bb246daaf7c74d01f24a9aaeec0f9008d56fe3a6820d09e1541e1069506ab031d3407992a6a9d303ac02353cf90e603ac9e754ddab963f7a9fac743254d4ef60b2809d02c14d363229264a4ab03d49e750c981fe53a2226c4b3089a15c20f6c2c901e607b46c04d5581d6058228dc42d10e64b34023886907421914af6851b2be9126605d849909d5124624892549aa300cc1ed48878a8e153423980eb24e1220e37e86ff0cdd17be282810d0a99173e0858505110d157689f96371db9155621b8589277913ee07696371b01075e7b985cd1e1906262e7963680bf426cb2a8f2f03ae426c21683a109f638e405c85550bfa4b6484e90970c8a017c7d7855d0fce20544348047236e4fd401f80eb03111576aab9637212a239475b405f8aba017c0234555806642642e285551f5e56fc8db887111da4744414812d2bba220c75b4555885a1574adf939089f73cbc0eb8451213610b41d084fb0bfa4b6484e90970c8a15543f787e70fd6017c94b95572c6e21b47d790951d6e4fd42e6859b020e11ccaf786668aab011c9b1965680bf4b6484b85fd213a110c84d86450066391c2ff8d571aa61f9caab96371092425475b84ed025a580c083929f001e03941ae805e89f7114484c95bf0b8a10b41da88732cb24f3a0ebd09b2caa3cbc84d842d03ae3ebc2e684fb1c72073c8db887110e620a4966804701d6155484e96330c8a57d43a1851b2ca242522aac0eb0172355c6a984572bba513c1128015001a4dccb078089212a096cac044fb839e10b48db959b10e64254966859b2c0e011a0ebcf2f210e35446aa909b085a0e840e781d7213a191422085551c72157402387e70fd621d4424886d29ba13b41da94e30bde35f42e58eb709e613ea2aec0b901d6157484a80f501fe3adc86484f08abb02e4a0c88e509e203cc75b4555885a0e84acd90950b36581c02387e710ea21241e784a30aaa4d3484b4555ac923adc2aa855d025a041c53b5607ab364254075965901da03e4208841b1d6e13c42a6812d01ca0c440b041d79e5e426c843965b2132073c6ab8d5308ae513c112937328461c840eb965d1c72008c12f82c30706597c00b9606acbf089422b944f26e60e0c12f8023050601341088149033a006c99a565d844a115c6a98d57289e4dcc3909423085a566cb2c9095008e166c3f387eb10ea21b4a71847309ca128c1e7843f212e4c4e9899576acb7355c6a9842d07c655a44348873234621d4966804701d6562484e8457289e08949b994230506596471c802304be587c99a808d024204b402a84931d6e3fa484a5659ab36595e07690952af63adab2ac2012009232e2e288caabbb115caee804eaad310b42e29568919710b41f188caaca740fcb1b8ea6ab6f041cadb547b88ee13bca3d53d380663dc472392d90bd24f4c7b756518b36124c2a5564f8e420b0ab07c0b90926583ab26c0fb2c971d2c95352d180464b42b24c43f2b21591e99b929eac8b0eb40b880209fc317342e28fe08c97521412944f78c9613dc42456438dde1792a40d4810b01590612c82c28c93044c2a545cf8c92173ab1fc2af05314d2e279934aac7b001406750e189f243829eec03308a20f749bf81bf27b958ee12d808cac7358dc43448e391c621c2b1bc4432b2158d60889334ac6710ac1d08faf213a421c8db95ed10d1220e21583a1212e3ebc84e84431105585e3229616ac631d0c19b562f826e36fc6de929ca68b115409b805282bf11049a684ff094615d4ac9877510fa23849a2405fa84604b42cd9603020e006c02f815f0532067c1c182af2c0d58b624c8267011d4c4e2c8813708ae13fc989535b8c8a4d6aa38d61d28e20292b15c1bf045158a69568660910713e43228882ac4f4aac0b056258996058ab11c38909aa0592b10c647267d587e026801501120abc0ad561d89e611dc0788526a59f169c967561b84be0232b0cd0a3211217b48535617ab2221a2b0ac7090e0a15cab09c225289e115c12382af26e5220627c888111b5584610b95769107220c8db560f8222022ab06c0b92c17043c130808cac131ce43c84e4788a2391ab03c211033958163da91e4ac0704b4a415601aa8e09b4379854aabff043c1c1825b02ca133404655fd86ae0e52afdc70309d157e627c9414abef0d5c11455f588560ed48e68666abe711cc9f155f18c8a555aaf7c7430a95501e00d9406abdb19142208848abd719142208880abcb1f3c1cc54ab86b61e52243c4872bc9506624994aa81ef03dca0c55e9895e1b3aaf3c73d05b9579602e93a0abc7191433255e184be52d2aefc8d9118a23baaeec2172b964012aedc32b03454f9614793e4abb321c494b86609e9b) (ReplayFast.packedGroup 6 0x416c2e283b510e221a4437929710ea46e420388eba33601440188d3f1a7a407466e929c880f112c3cc821f044234fc81c8d3d203a4dcc1c282591a5a197c20383cf094623ac82a85a528460594a7e80eb25a6413a475c44b026e164c47596090ae134b63a1874b067a044c8274c3f9102082410086730aca112c21683a10c8a30fc2e283b5239a21c443487430e96238443a8d2d233655dc028802b025a4c7c7529637206534b610b93551a5a56248194d2da83600ac98f9013206213fc0898eac987f082410085650896057c61f919b00a200c409a8d351a6e50249b98cdd83a64aba61fc209040207d42b2844b02be087c1108d351a6e50249b983852ae609642de91cd0e861d2c19e811320952206104820103ea19cc2b2844b02be3d0c9bf8033043e220469e901d2b3a55cc4428bbf87e20f72440d37f042e474409688ed040215940af842d0742191444085c5076a4734438874b11c24d54a6f904891034144754844311024d52472c64720b519ce339815f075e0e742b2844b085a235466e83b5267e21c44398647252e4b3433080470e9a03ac472919b00a200540068031005e04d469f8d3d203a0a64aad8e3091cb1d343cc901d070a08bc5df48d5acba571a339c6730402081c216884b0b8a0ed44348fa710ea56247cd484b840e057c05846738402081c0af88ed26fe3e9c7d08fa3042e19149aa93d9238115962b2815f0f32521c9a7937e8acb057c425867304464dfcabb92b90242159446a85c5044a470493288710c8e4a5c6988d2f0cc256fca0548d5a57204b41128dc31b823b9c820940b0c8e0834b3c4565875e0ff42168fe1076a21c4434929711120ebc1ce8fe1179a4cfc330823b080e10343238c3f0f3e1eac2b2903e909707d410382010ce608946988f9d1a5e502a339c15f0f321a622fec4f90ac303cc42544f58e9a578a0afc695085a057c1f084f507ca19cc22885fd1e8647449bf8d512cea372409681350266085c10f956d04023bac0e8942307161c842b081ed2b720b0a339c6892271158622885fd1e8647449bf8d512cea37247f281350266085c10f956d2b9605a42e681d128460e2c39088270586205c9dc44f582be10b41d0864509ea075423e88e51a5a508433983e50ac244c46d28da309f6235472d467388861ddc3228f4323a24dfc0198e47025a085c2f490e11dc63a9c667859b0ce603ac9c34d2d82be13d40ea847d11ca19146de8dbf07ca44cc22891d12b3a04b41c58721017a3b9416195812b71239610082091a5e13c481f8d31070a4abca10821f044240f4a11859b256d220e106957289eb19140af842d074259bc23e84f5284259c42e68663119a2234b1b9355042e4dfc1f285619b4a368c76d94e1226113d67ef85cd07ca198c89988cd26fe470c10b94dc88fb4b6412283e51b450916abb82210b2204dcb0a941b00621154a14415f82be59fc122847d0e96566c27a857d09de56a4a6c84730d123bac734810300b64e2223ec2452cfe057c3cc84f508fa083427896750c8e1d3495386892d0111f60ea96750c8e11f421683a1267e16f42e58b6b00221ffc12396851b96454cb40859b284e23540238eeb1cd21f9c27c95910ac249d227ac15f03aa59fc23e82450d12456a23ec42d026e1644abb9673287a08b42de8161279e0ed2122d67f02be0754ae385bd287a0914acd90c90a32110cb3e84f0848b057c0ea967f2b8e16f4a1e85c10b9619143358799085a0e84472877708865a1410684f10e9a57bcaf188cd11a2470c44684f7109221b444184f527c611f444788e7048a34b2b42c1d502ea183c5b595a10f2a2f545ac862f0c76300c6039683835a30861558c20a9c3166ca1348e582be0754b3f95c70b7a50f4322914d1b7a36fc472859b2bde13c41c2820d255e55cca70543da83604dc2c895772ce600340189615044208b4aea943cacff0804b3a815f03aa07d4b398209040259fc3a591cd0b7a0044278903f04c215f42778e2d08ee5362b3fc209040240f42788d2f1a62166c1c292af29fa02f4a705673a83604dc2c884552aee003400b80312c2a08840ce82472853508c9b9838b2851057e0af874b2cde5764b3956758d124112b39c15f2cde59d4b39415f8d12057cb3f842d1fca46dc43992cd008e5a068a98dc91b96166c46a94271cd203b4775567f840e59ce3448fe49f4f081c1008fa682bf10b41d0864502be59bcae385cd1fbe59c67ee8d131a2a166c46a94271c4213ec74c415face2506c09b859108aa55dc0189615042e08840af95c70b9a59cc1c58d1326e559ce0b18d132845057e22a8137040e08047cf815f1f3559c62fe966f2ce241143239672a9b310b4a6c93e28a331d2c21683a10c8a578c95388cd11a22124436851927c559f6a838e62a39b10b41da91cd2cb157d62e695f4aceb1d2c21683a10c8a571caf185cd254e233407580f52aae3f7c4498e98ace359d4b38567b8896506c09b85932aee0504006801700622dac11095d503460a6411682b302c523968a688e51cc54abe1c292ae91cb2394a838ee52cf35604278567783da13c2b3ac22f26fd59ce99f85cd1fc959c6ae385cd0c8a1e6421688ed23a24dfc09a82170f2a3f7c3bb935517aa236c11a863b119e2f1460387a92bc5594e1da965310d159be10082071f3959b61f29148acd717342e28ff6acd3)) (q (ReplayFast.packedGroup 6 0xe2c0e987970cb2169c38f938726a21f44161832f0a861dc232cc3e922c5158623e822b02be0ebc1ce888d0d2e59ac32c822f04661582446c233045659bc23e83af073a08bc7f0856088fb1a4c34a822b02be10b482386470446085c1f083a122d20f9423e913b22ba11448e8803307ba04b42f490e11dd919661039534880f04140ad422b84561a3c115868d080e08ac0af8659208e191c5264659844a07d410382011f5235046a1940a880f1a24115c6590d2e08ac203888d02be4614a729062911b1a5432cc4070cb24114323822b267e17148b04659880e057c2b2c69322d1101e115815f1196101c2b286590896466c028803111da2e740e9869711192e760af844b00a204b4abb937f085a0e84957869720ba45248bd8efd03de11042fe48ed82be08ac2b286590c8a23b2446cde91bd64a7232cc565080e55dc9bf822b119619140af83af187e0ff4972839111aa1964170820d255e2eec5ce81e506860dc45e7933f10c219b42e588f717aa1edc5e882a90e1d1966abb88cb085a0e8465c812d00a2104432c9041111a13c265cc8cb085a0e84820915709e217f477345658d2a101cabb937f04564b942b281d5255e1a4cabb815f03de32e409680510822106c32c8d7d22aa566c7354cb9885a0e848ae8eed0bfa411a425c0ff01e63b8a203c22b1096101c65c844b119619140af842d074208bc1198697267e37ac2de967b26ea2dac8bd8e79009a13ec0968efc997319140af88ed8d2e23b2465c645239d22368ab88eb229d101e0af822b109630fc1c888d502ea087c10b8645075e08bc119933f0b7a17145b5941b080e182c1fe8bcf16922eec0d6920706820d1c5d7937717a9101e46a8b6b2836191421683a108a23d0c8e8840711964dd4096888d03da3b9a61fc645149b4cfc2e2916291db59ac99f484b8d2a212a440ca8700762932425c84b04561a4c44048eba79603fc6c0488183aa19140af842d074208bc99f85bd16d64d24a0d88812a0e4574735959b09f64554b018eec9103085c0af888103de580c8649154910322040f748cb9e861144106933f0b7a5634ab982472b392206216963290971a542b24673825a041483445658c8a08ac2b285cd267d15960af86931fcd08ae0af82010456418c34b904484570824100820703ea057c21683a10c8a08ac9bf95770ce61594225919b00a200ac09688810d2e07bc95781c51096171446583b51dc258e48a148818d2e3fdc7f88fdb1d3e110cafc456582be07d4103820904564dfc33982010ac919ceacf823f0d261a540ea8fe684571914100815f085a085c11586731102212c2e283b510e223844758441283d23ae34b903a9103057c11586730c8a080421683a123a204b442585c5076a21a444084432b221a5c757488191da1a5c82b484b8d2e4172339c201080e15962b2842d0b8a0ed443488752b1240ba2b2c201208115761a39206880f191421683a111da474409690410b8a594a115c69502be0804349904682bf15943478565089608ac1f092e302be101c425937f2aee0144339812d0c8e220421683e90aba2334af1874b07ca44f2425c4070aca112c11583e125c6057c425888187ca0fa48b891470e9623b48e89179025a15f4ad48efa909708ac1f486451096101c11583e10aca112c0af842d074223ac2d2822f046608d4b3988810b7a198c46688d70aba4b340968d55008d23ae10b844b00660f748e28c3e9097101c115815f11d60f94425937f07d2451a475c4070aca112c115815f085a1914425937f2aee0144096965d0cc623341f4855d87420f942ae484b875e0e7411782332cba158601f8b50880f08ac0af81f50402101c339856107d2416a339d37f07d20f9481a456184560fa4110821f0aca112c11583e125c6057c69a8d3720964dcca1081d32ce64142203c22b07d2212a115c5650d1e1594225842d0ce6101c11585610b8a0ed499f88710c8e4a5c330874d11d61d3410f82211a7e34f480e9373070a083412c8d2c8ac31594225815f085a0e846f28de7197245e466e919b26fe01440189147025a4a7421f8efb03a613e495790f30ac2416a66ec22f02be379c6f2821f0aca112c110937320b6191c99f85bd26ea55cc73b95ef21e532e66f282448457101c33985650896057c32295c70b8a08ac8cd937f2aee014400a8031005e04b409a8cb9041a33743a690c92b023b74778844125293376ae385c50c8a10b41d08d8b111a3624b1a8cdc997319cc203822b2aee15942258051026a04b48cd8031001a4dfcae385c50b7a19140af842d07422dacad981d326e636b46ec8cd7088213ec28c8cb91ba208f48f0422bab8e17142de85650896057c21683a11c6208ac1178881842e3a94026812d1c9639c43a6937511013a961198b6a9c97085c322812d0266012473893751c962232738c6451b5a376466b935509f257ac46d4e4baae60e149ba92a11102091c1248743066908ae110821f0896506c09b8593001a5854b3d81d3045656cc9b94e31842e571c2e285bd0aca112c0af842d074230fe1178c3e99bb571c2e290eb21c6110c28c4c3fa3a204b47a188ed0c8a4dd44408743187e1d344464c3f9e860e14ab9959d048e092419a488da1d63b2c27d8e4a91031914af192a7119a22349aa8e7101da3bd2203c209040207d433985650896057c2168881187e) (q (ReplayFast.packedGroup 6 0x3f46016844121dd3f0e21796669f8347049b495889f4f1d2cb2c4fa587ca031a7d1cf571f4317b41f381c90b8e22c6a1988b080870f9c01681c900864c7a7cdc42f21bd3e5e15581ca9e9b16f494c4f419036198a793c41b01d13c760798c8c9dfb23844034efb8b66194c35a85e09deb081c1008f989de3171c5fb4ee1932205fc4d04edd8d8e1daa764c5c71c952e965d28b4f02fe2fb2757c1692ac93aae10482071f753aa627c80ef059205a432681f729f24c82752c5c922dd050622a8140876f21b41db4bf797ee2d4430c8bf89d3f03b47644ded9bda37bc14c41b983723e8c0fe8fc0880f04b42034dff9bfe03cc07f8e069d3b34e40fc8d1a9a03340468182989cf323843374e7782fe187c4804e7181d2038c08282d89c4f38bc0fc8e269c97081c32292989c631d942f74df98ebe54026f3c7030e0e1acc35f96629b030c440734d558d7a47fa6a8c76b1a7f1adc3294d3785f62ab2677c213047d2a8e7cb8cee94db2a945368559154534d6ad684f09a5b03a408e41f38916017404540cd819a0344002840d03e533f6195808e99e7043c9474cef9f4a406c0fc8fc299c72a24579861915e9337e2418470839b074c0e6829899bb02e4a0c41b983f2080c80c4183a6f621bc8dc87f508ee4bcc02b961d0242540c038406f837206f414c40398306000401c806e82cf059c02340d381a600140f94cb989fe0444aac4c3f885a2eee07f95ab149929ae087838502c929363a792d291c7108c2a7488d8b124c8a412c10f2cd117f666f81f919c516d669d81f91a39146e82681f91fd5146675581f91d3913f678681f91e35129e6fc84f088cf091c125819c887756f498242c7aa9e0132063c0c7058e47044389297087646fc06382c708ce10ee0af8201087608048e0886910ea21c494b85c502be10b4b2c95891e321a5c793874b29be3c7223ec1c92825119e465815f08771a3c79242c7818e057c163843b08fa129c7bd846702be13dc9bf8f650882146434b8f8c894f057c063847d233600c427b844b00a233fc67e842d07421a3c34b8f8b1f1a1914ae385bd09fa385cb038f4711064f0c99b84a689fb00c427b8cff19fa13f40e982392b92563474782612b023d1a27ec03109ee33fc0eb9507027a3d1cac08e8e89ef0804790447d82be088c7908f8b0402191c23e8f7b02be566c70b8233267e43242de95071e8d11f6063843702be3c84323820104463e2c10f8217089633fc67e842d07421a5c119822f267e3e342de8b6b009a11f470b96071e8e220c9e19583094f3e0c27d8e8e88fb008c9e28f212a0e3d1c7a081ed1d1d10ee063815f0162081c21d84678d1e3e2a21dc15f1e22571a163c695018d07c61d685b50849075e01195d5002e00bc974416b858a05aa0d3c08f02db091cb1f40c782be031c8e08871252e22348df8f1a818f031c0af8f7082d705a4a32416790ea1f9a063c15f085a031c0e281d51e1a081c7a681691e35031e34481d702be11f47af888d085a3dd406381670b7a0ed44389297273d059e0af888d0882059c708959b1eda191421683a1034e08345b59349009a11547b784fb1d1204348ed416782be10b41d081670096014400b84551ede3c6c0b584f1041a53c20b5c5fd11d63a249628f6c82cf057c21682171e3605ac10694f12a0e059c2de882527d905ae78d8217085a0ebc1d084f103da3a24962843b1eda23ac7b784551fa1031e0af847d1ebe22340eb8f750c8a031c708816b0a362234322815f085a0e840b681a789e2581c5ce416d841a08fc5b5934900220c84027830b083611540738f6f09f63a220b5c8e302be3c6c10f8217088219146788cf519e633bc21683a1149a3dbc27d8e89266e0a6c44184f101f2011c3f787e70fd620a443a95ed09ee21b40f893ed2b26119c1da82c702da05ac25385cb034d031e0af847d111a075c7ba8645018e13f428dc5bd267d13f60eb815f08fa3d7c446844119e233d421683a12a0e3c6c278851b1ede17f44758e891eda141402d810b09fa039c9d48a6b173b1a4c7bb4a6b8e9a1ddc5cd8c79007629ac24984db0a95146e0118455009e005c01881a304be4f0a063c15f1eea19147af842d0742085c78d8b9d0b7a0ed4438886910e6146c41495ed259a3db40f88047058a031c7458e88973b3c6c10f821719e233d4a8384f103da3a2499b822f2b61075e0af81d70d123dd20ebc42d02be223478691b710e24a5c0eb939e911b057c446447d82be00cc23e87ff1ee911f60af888d23a24dfc10b821f1e3611f4471c5bd2b8d11f60af842d111a238c786864519e233d430783a1149a3dbc23e8e1109f63a2499b888309e203e402387ef11c24f4a23ec15f085a22344718f0d0c8a33c467a83a10046541c27881ed11d63a2423e8f6c949b33c467a813f27863a24441967691c7057c8db887126fe20a410b93b11e3522361008f1a8cb349f43be447da5ce3a2c23982c511c64f8a115c0f30592519400280cc82bf11f49bf822b02be1964a43869711d9196634a847d26fe08ac0af86930ac30f9489d447d88fa0884111821f04560f840af85610cb2112c34b92e30b4a08bc44688ed87d259b2446c2210446087c7a191d100660f7409681330d86471414c93872b6255cc08e465987c2563ca4384511e8647440198d5107ba04cc25886c30c0e0a64a1186b70d8a) (ReplayFast.packedGroup 6 0x52ea3a3c05701da4774a71407180e242a484f9387269642da325c5a50fc901c603887470c9642c23a3c3e126f603ec84f959b10d210a41f89093235e195c85d40719e7603ec23b84290742427c03890b109de42ec9a590b70d0e42f4221864510921f9c43488a526c63b1c838407180e244aa325cf3b00be01c4895934b07f642da226c3a727ee4eea1d2c417218901c620a84350b2642140388ec302624e34acd83e5089a424a038c435210a42ec2c98d711ade4d7402b84f308ee03ec20a841108624d8c1db8bad24ea1f9c3f587ed0b9617342e081210fe646e42b8807100e614b425182ef05421d1c1d2864a844f089c8c6534ba6964e3685d935d8402403a9a5d0bb24ca191c8074ba3974615c25d4c1372aee12ec4848ba38ae6142499b430397522e8c184830318492e8e5d48bc3060e2e8a5d4c2fd06020be45d446cb8dea128436591d4a5e70ac4a955285a30659ac8944c1d856a54fa1bac24705620a621b8c37504e60dc25f5c7b7266d2cce14e928518d12c6654a861b16310c1618282f318392cae5958be5165a157c5fa4b2b97d62cac2ab8b3297d715642ad8bea983f0b9417f82f7183d47ce2149470a3b747cc9794c4b8f46312a1dbc42d076d3e9e2178fa689331c6c24c516f874659228b1c0232c5943de7a19162a1e30e8c9c650e588524d2a5d0c2bb1741095e3728256a1a70d348b75075886e476a0c3c50d030d391e0198e468af311542bc507188524d7246fc44311bd14de29b9074a037183ca764f49888250526c6c02327fd237627890710d2a43c47a48d8d048a3d1446e901a90f3193443c903491bb13c4347869721ee07bc80e90d307e2537c46e90e4a03b40d42f6901d10f9237697e94bf21e64dfc7a284a30bd2085c22184ef0eee15f446e53c58e6e109294dc0250172125c94d53b98ab23d129d0c457044a513c9b95393874657b297ec3f11fe54bce8f89070a18b19449dd4f459e8a13c2836c44b25e53d168368f4508964312876c02525f94316876815f218a4e2621a92f2a70f0fecaaa53758cfe53529b4c44b2af54d663a5875303dd4d4612382b125394d3e2f68645088219c299fd5db03414cde340932386ca1e42984c6ef1c9217927dbd48b1f6d3eb67d683d0a60b0d5c1b1816298971e6c3d08c4a985308c415b95fc9847308c62782f71851308e17f830518450ede1db80469f5b081c7d652fd87ea125c99652f387ea4c22974c4930b2e4b12973c38302c94b16282810b0a9113f628784fca56f12dc2725299a3c20444877952d2ca14a5610480f92531481e2c495cc806f003401b8885077d47fe01895c300a1476e22394daa39f00347e351cd827e15d28e1d2fd22f146fe0dd85b70c11331e04b94e729852e863e586330e45095e150806b04ad2b2637f85ad2bbd2b1607a8cc695872e84a4c8ac915860b945624ac985ee0bac5645179874e10e42295171809e0d8c026516f8e5a0b328b1c4512b39028e23780a300c5034e404882b01a5415601381d520a9450e20c804ea1e700cc22883dca1df044405c9392a1d70924126812d0206038201cc50b0492093401c5057849609341d494fe973b041c5ce4039826203a2001c0030071413e124824d025a04140704cf7918e20f264fc249209e03fc0798c9f19ee3a2c65f50558496091c9ea504f81d603ec0768cf7173a32fa825c50b26092e76282958491d707f4475472b886210b488344fd80b60b4cae744b18866082427a43ef87de176c82541c784b20e04161418789621caa0b5d055030e05ac7b881c709e23dcc67a8cf11f4210cc7e88f0d21d6413c7b641c7875e3dcc7b88fa121923c340e38f6c830f41540b583a3030e415c82484fd1ee63db421990eb2bda23345ce50eb89de13cc7b794ef1d11061e7b98f1b09e207f43268433030e3db4ad787532a161fbc94b86670b7a437a0c3c4331e3613c40fe849d25de10e42e785bd0bb64cc40c38f0ca0ab41547a84187991a061c3f741e583ca21ec2f181a0a1c3016c08d50df804a125c1fc83c0a0bb008c10681d504c2417273cce7910f941a63f3887520694176048801b29e1415e0ea85db2a0d413e13081151b0612749778439011a175426d8766a0930fe46c14cdf82de024a03ac07507651cae0308cde8c4f0accb00416ba0920f140b59487209d05ae824816b20ae071e28984411ea23dc42f683e7206a21dc43e88cf11c21f5c7b9864508663f44628866f06a21cac82d85bd2cb2189431386630da61e6c0e3820104121d5cabe8218a0b7009c9ac50579c2241247b98f711eda40d407d88770fd2542c78d43b7876e1faa824d04920ab0f94827c0c71ee5412e0138439077d41267a8816b1ee638447f08f1b04023db49b187ef252e2e7281cc88b285d3f862ed94b082d705ac1d78fe082d73c347a884fd1c2205ac7b693630fde1f9c94b8875206a3dc47b98b9d9f862e7281ac02d27cd05ae0b58f711f423dca0b5c48f087233d46788e1107f252c41de85bd0bae174c7b9800f1116191421992990cc603ac07688cd1d12470c073816b1e3540ce02b941ca0634f449d08df8a03b2384a4d4ff783ee3fda7f0cfe11ee540661f285c90bda0724a199588a027142c09f80e2830f05a43229297103220a4333818705de3aba7fbc2c91d5d3f867d28fe09fe323343314fe19e123d447d086951ead))))) (q (q (q (ReplayFast.packedGroup 6 0x37466e882f306122a1430f8ad49ba337441788a930c3e2c6a6e8cc390c2a2d9a64dcc9b19321e746444ce3a6322e7e5888ad105e62a9a0ddc1bb173d2f7611e801f00322f7411a81c297bb0ea4146860f0c0a1a34453c0b929790db6159835506da229c1354b9f838206d21b6c35505660b646aa803106d92e563a984f096a73e5c3698ec690b72a3c5a983091729196632c8a7f10b6338c58a8b050dba0aaca64923d0e21216e1848bef17ba4654a64885b116d29fe6008045162d19662a586190cb22c6c0228c048cb329fc57a8b1d160e2af4a6483510cb2223a53fc309180e2e7c3368f4a94c729fc6e8861b0c322ba46088c7718ae31845e88c750a420d4433686dd14c537466e8862317fe011458a4dd195ce01145e74a7f8d7a29fc547804516a529fe30b8b5b16ea2a1c5be8b7f16922dcc1a8866d0a3e1b4c531c30929111af65aa804515210db66e882b306aa0b646aa8a63072638cc53f8b7101ba1ad4136808126ca091c35e81cd297a0db40e18fab84761a4c346887b01253ca67cb8ec7a4561c326e8c2b306aa298c11a83929b1737446f18c8d1b153ac667c8c8d1a0538ce453929094ff0acc1aa82d916e21ad453f826c991b08243a98aac960333e407f8ce894c702e45314a7fa5be106c20f8415191929d653a8a7f15f6157c5854a7f8ab615645804a7594ee29d42ab8a7e9a8f00c4a57421f8062087c0254d458e6a4c42531c2b306aa09b4453c6b505b120c6018804a8ee710cc7a44747841242b232bcaa5155a1474550443b89920f7425b43b3856602fa1b6c16f0ee5086e9db956e836b020497641b1836a06c20d3c34306d905de1a481e704360b34428883080ab13c402a90651e5201ce21a906c80ab13c40bb906b00e63d1402a83e920de1a4434381ef23ba237202acf290b4a05dc8358429087601547d581a703de1a44837937d10e64b347db8046834f01547d5817720d623747db874b2bb101560398f4502ee41ac79485a50876112c6a38d4500aa195c719810301723ac43a38473034e04d409983b303de15f4453906f033e0fec5ba803b14c5229e0bb906b00e63d1446e84292382229c980474780e63d140bb906b1e52169421d842909de51bc2be81ef07671a44837817720d610a40398f450d1623741d990728caf01540398f4502ee41ac79485a50876112c21480652b364dec08e886928d600cc83391af0cae237202ac0731e8a05dc8358f290b4a10ec225842909de351c6a280551c6611dca3793470afa3ac40f7946b025a00c4017962680ab01cc7a2817720d63ca42d2843b085213bc6a38d4501724a3c011815d024204b40998eb10e8e11cca71946f10d215f48d1887503de033c34892ab00aa41bc112936520e640d48334747804605dc835842900e63d1427783a11e52351c046808b2c26015483993b508862024943864d1ffd10ee0bb906b1e5203ac07a80fb1d6238cc05c812d02b905de0bb84f08767110c1d09617238105de79493691d6223749c3817720de38cc2e280ed25f23ffa0bbc1112b4e47843e28ec680e713c4794844700e641ac8c692e280e73ca4a0d9577037a050409b817720ca01cc216938d0b26111c8668eb11a8e351427980f50172069c967847303de0ecc43791b90a5a1d2c46e417780e643b427840739c6613c47948447218a01cc794847308ee43e483540739e52506c00b800d2aee06f40a0813725fa419c216802d271a0e842c98d471a8a538c43788730fea4b3421d8eb10e8e015c07680ad001601cc0238163259e093c0bb81f5185206747d5443b9e5204dc2c984470a1610ea9c6c3e525fa419a9a3c42d076621a48d180c109e61d1c9c0811d268d4d769c988cca6971a0411453018e964b4a8eed42120e54766860876aa31b3ca4484c58909fe04dcabb94cd121250e42aa50f98aaa04dca6694392aed43169c49064876b10b41da41838852060a85ec19125e51f6e15e863f0466078a0d8c1b100410db68cc87db06d942ee39b878ea16f191ca7b50b181fe4e42419c83304311896b2c879b0c4942a61f480c6830703c40c143638f0e0d8c2ba509f8a820ca43b750938b9a171c88a4f079e8e171c7835085885e13cc7e850718b6e3d5a807c6b523b13ee622580509e230ebc78885b71f113cee15695369d871ad436285e4813b02742b58144988300fc6204e4388964c048cd45b78b6e3c4c2e48f588b6f17142e38f0882e706ec2db81729ae7188465cc17f016132365b882d900b6143c9e04ba9851a09fc0ed4071a13e32348548437201e42c42c480711c8641d479d8ba91971323680790b1191a4bf48494c8da01e42c42c68ec3201e42c422390b7210a41c40388e431ae60f9479d81370172506cabb815d034e058c0068017021e11cc0428c2903de538c43992cd008e32340fa819d1f713b0e80790b100e2390c79d80f5219a3b0a85bd09f00e243b47215071886642ea807d09f201e424c22283f1006643cc9bf91710cfe58aa807d09f201e0fec85b80711c8643b49a59084a01f3cec0388e43213e43b4842842d0b4a555471290a9082a13bc6be90bb26963b0c85b80f50d0e42f49c987e72a16403a0d3c163009a014400a800d037a00bc98281a69d8f02e487795a70b3647840ae8323055e35c61ac839480e33cec0389085213e10d487c909f00e20fd48424d6f87ea) (ReplayFast.packedGroup 6 0x45b4646917e90b7554442d955101721324995857314ea3c7c719485b8172132499586598ae629d47a24487851a229a1bec619151505ce1eb817302ee063c37b823d0c1e0acc1be85b11f560fb42ef437d82e605dc37b83d719be1f143de86970d1a0e441be8799056608ec11a885b047a183c1b68247090e177c1fe86bf274a477c0b6448789920acc37b826d2522551c2a58077048e13c4243931916024eac07344878dee09b41d78a630a96091c32c848701ce3ac49d544878dee09b41238145090e3ac49af46598a960194aa882f114ea186432c8a7f0e522b4a531cd550062477a1ebccdf02e605dc37b9291056609b40cd836d046a08ec42d823d2a8e2c643ba83d7176e229c3cc87c514c52ede573860f06b20dec1be955116be4cac2a5950d24992b9e57386170c462a3a5afd32d16be0ef21ebccdf056605dc37b826d02e6066c0c7860f2a8e16c41eb8bb702e605dc38382b30dee09b403b819b031e08f46e84b1999be05cc0bb86f725220acc13680770336063c11d885b047a183caa38b190e0e16c41eb8bb71ba305b405c94bd26ca3eaa5dbc28d176d0f5e0e0860907ae138258ccb1906b61ef44534ae7950e18645734cdf846a183c3e7938319bd2c6658c8dd1008a2f526e8c6170c462e5a58ccb1915d9337e028845b26a52ae623885e38e821b3a227c3a70bbd05de1b68173046a08ec42d823d02ee551c1238b6b19be020403e81a102de36146e88ab909b6183c5bb91bf0bc6113c26283da957308ec7838ab915a201145da4ab98f42183c3968fff151a2ae457882ab0c321b5c3888b0d11e6178c93e866b28a93ffe7ff938300953ffe1c8838d0f8a152c5804f0797da01145814dd197fa01145894d858e0a0d6c0b64cdf847605cc11e8b6b046a31840254c978f421e9c64e4c61829a0eca608c153017d2f363d3916c976f01dcb2281b5075218221eac3d52566182a42dc23510b52aa61ab8707037e05b242dc36d122e08ec42d8bb7008a2b5242dc2b306da05cc0bb89170476216c37b826d00ee183caa38bcd15562f7c4d293b71822136c5548bf10a3e00c437b826d1556315c0b68d551b0a2c0483283912499315e1ac837b2aa24caa608c9a5155608f45aa82b30dee09b4307836d17a2186c5ff87070b6206ec0b6835906f6177caa88d8326552c565748a910c362c525e6c917047a2f340228ae917bb00fc5484bcd82ee245c11d885b0dee183caa3804512ae136c5548bcd09e20bcc58d87c50edd2f3634b845917074e0c0284aa98a9622cc3e2924d0e661b14a2b485b90b62fe248bc2b302a601f405f485b808a2c3a33ec6b3061302e41364177847a16f40b9860f061219f401383ed02ee46fc42d417782ee551c2de81730cfa009ca5b8aa90476245a554c07d023d245e0bb95470b7a05cc33e8027296e0db4a4e84152692039c9958411082e10d43078aa9122e52f43e28dd109e1245e11a835b06fa1a0c34c467d847605dc0b9867d00460eca33ec30909b605cc2de81a102de05dc33e9383297a0d5c48b4b5f8d32104420b8682922f16f435ecb6b009519f618483e102ee0db4aa38247071a1c1c35992910f8a152c5808aa91ba235e406388dc861305dc2de81730c1e0db4aa382b3048e15dc11d8b6b269202fc040807d04ce0684b22816f16ee1c1c8df85e30cfa05b41ed84c506b216f45bb870704760384184888b046a08ec1848549086e1af45c689170c3e01145a44917808a2f4235ec6210c3a2d7c5b28b8316aa079c1d8902286131af45c69319122d05de2de817306da551c0ac814d02a605dc20a80e504760c242bb80b90c4e1af45c6891716a303e46ff491791ba1714861860381ea3b12184c17306f616f415983090d6a337c6aa4309899205dc22e8235029a05cc1b68153082a03941c8837b0b7a2dac0a9814d02b20db415980b904da48ec31386b302da05bc8ef81a1004e0c220bbc15302e60e440a6837b02b216f4307836d2a8e0acca4e823b046a2dac9a480e116a202e4136923b0c4e1acc35c86b50d6e05b48ef86bd02ee1324184868f07e21812184c60f07fa180c3c889170c3e13c4178c2f1150a2a4c1798a8085e315cc7778b2b06120bc45b34917922e301458d8c3b05e213c248bc91716b715cc53a8aab15aa0bcc7a2491789e20c24832417788c605dc27046bd8c42187435e417783522e340bb86030f22245c30f8b7516fa1e9c2909154922f315c6308c7518ee147c3ce915482ef183c30284b70cd619ec2a9891718ea30446178c7717a21c9c1848176922f187c5ba8b7d16b62dfc3d38916971b2a1c30f8ae896a302e45a84b778b6e2dda5a8c17304762dac11a839106f6056430782b304da1acc35b816d23be19f434c87e50c09216e11d81a082e70acc13586b306da2f740b68aa302e516de2db86130c4218745c945b78b6e185c30d8b8c8b6f2e2c3118c9682e70acc30781e1224a01f41bd82b304d61adca96950f2ade183caa3885b0c120ea4040823b02e606d41ea83c10b6e2fe45a886231799216e1bd823b17ee216c7834aa9955618445544bdd856609ac35b912500fa01dc040952d2a1e55bc1b68bdd036206ec11d8aa317ee08ec7ff885ba0ca184430f885aa0cb301455582f5176d3ffe05c8f069e972d3c30f8bf09e0f183c78388dc9d8f2c5430a8a909c672b3c56a87a115b1)) (q (ReplayFast.packedGroup 6 0x18849c54c11961e188c5464917922e304263dc60f0c122dda630c5050a8d30461ef83590cb20db407080e5002a106c02949118e1a2444a8c4b8d971a2b925e6cb071606187c54543b382de0ecc313c1592bc90ece07583df06b205bc1b695470c4e0e641d9955126561f142a54b839706147c2908c7c970731ec2918c8a87670ecc313c16f017203ac3138b8100aa03e471d4b8181fe0152562cb810a462e223acc411082a15d233eceef1e890f7e159816f07bd19660b782b306ae0f7e1c9867d02d905de9d7822882df05bc0bb841105e308d4027417782ee13245c1816f082a109c2088c1107be2b140188d850ade0e340288a750cb2085c1788cd51a6607b60fe81ec871b05341ac814485e30d5c0de816c82e71ae4136416f82ee136c1c6823d046a08ec159816f04d61b443ac95472ade4d84a96950f18220f7c562817702e60db4178869726fe0ff21c6c23d046a08ec159816f04d61b44a96950f2ade1d6460883df158a05dc0b9836d2a8e1a4c26d82f18a964e0c26480b9297a0d6c32c8ce31d620bc457e838d159e2d6e1798aa495fb2c6c5568abf10b705f456d438d8ae629d45ad851d179908de3d08b1e845b2c1c584879b1615086e4a181ab127d05be0ba8c11158a05dc0b9954715fa05bc9c1869704360ea41d38c6103aa0ff210dc16f27061d6405c835907be051403b845502ee1a5c6c584c92a8e0acc1c6821b26c2063634983fc82df362c3ac80b902ee132426d8afd02ea30441ef8ac502e60db4aa3823718c208b41fd84f1046a06d40c6816f19a6361453a857303fa0824829422d8eb202e474f822d18220f7c562817306da216a74fd54702e62b14608817515fa0db40bb83df0eb202e46c5823718c2132426d81b5031a05bc6698d850cb229d42b981fd20a108de11b81d510b5362e11e8d8b04762daa6c5c2b327de1d6405c817718220f7c562817306da18d442d4c61927e253463086d7155230840d6895499a72a045508a87152d31864a1893f150e253257ec75918220f7c562817706da551c26d84c90172137c57a8c611b0a334c36e8b1b15fa1f14a5e4afd960e2bf458e85571b162b52669cc11158a05dc26f84db160e132457e8c611b0a2c742ab836d15aa02e41ef8cd31b170d6432c85731e3d334e562836d182205dc26f8ad518c2361458e84db160e132457e85572a8e2bd405c8065297a1e64a8c89151122296428e87c5163531865628c1102ee137c4ab816f006206d23accc11158a05dc0b9836d2a8e0acc123912504da48ec0ba86b30da21bb437b84db017e0dec0a683910992508c0e681a9047631846698b1b14f62bf45558b0f160e2b5432e87292a920bcc28e953b0eb1334e6108a8515262a0454582f30f4e07ba630caef15ea2a2457b87a716a530461ef8bb782a654a21efcac502ee05cc1b6954705662edc03b807d2aa23a2c07393830836107c20a850d0a1e13241c686970d26091c1fe93610dee55bc9f7949f0ee2362a1c6c2471e8600cc1c683de976f0acc05f82b304da1bdc359912506da091c1bd814d02a6073411d8cd2958b05dc0b9836d0566091c075823b158a2edc608912504da318474f95970d661bdc1bd81cd19a530465db80eb06da5544745814d18212ede5628173176e056405c8c5781d6189c5a84ac581d608ec1b68c5702ee18d4349938319a62b1411a9547170622cc0284eab81e63a1274fc4db0c4d334eaa880e126924492562c2b306da1a4c9c18ac526560dec10f816c958b03ac359826d2aa2334c5628d8699a703fc0798cd29bff104c20f854898af03ac0bb836d2a8e0acc12381d525e6449413584db0d66152c62b81d099bf02e45a8cb511bfe03ec74f4c11856602fc075836d0566091c03b8c5716020f5c0b6438d83760e325c1c4db02ed2b6e0d58c20950f06ac7cb82ab0dae2b6a0bbc17302ee2a1c11a8f710d2e112c5c14a87846a1a54344937f0d7b3d7c0b58f7482ef0acc0bb830884cf1a5427841b9952600fc57541778dee304435e823b00fa099c11e817306da05dc66f90e303724e0c34b84f0837302c4aa88ecb01ea2a1c0dc8f0699bf1bdc60886bd047601f4133823d06da1a4c9c1955101724cac66f41778d661bcc37b8c110d7a020411d807d2a8e0f041338077047a0db4159824702ee315c0b68eab07af0f5c0734eab8de61bdc60886bd04ce0db403e954701020f0411d823d02ee02e4995417782ee3c847558f068d7b08f411a823b224a318435e4ae995c62ba43d38aea98230acc60895470de608f411d817306da01f41338e8b0a96056466f8bb70d2a38ca66fccdf15463c1a471c41711c53c865cf83b11d613aae75583d09e0f00fc5404eb195422b341798af69c674cc42784dd18abe532a543ca8715ca05f454f4cdf95462a7a646caed0f362ba2608cc110c4e056405f4bb79d1e03cc7a34b19976e0bcc56a8aaf16322a125dbca81152e2aac58cc1ab16a52b7e56f932711b92b7e3a7874d222d2b4e0fe8209205529fe56f8aeb0a3a2b8a42dce8f1e423d1c164885a94c748ac7cb48a7a90e442a42dc1fd153505ce3078173090f1f2c90b43d7883656920bbcaeb15960bcc54f4173aa8e05dc37b929119be0f5c0b988a727060acc136836d0476121c6c2885a914f152c92686c50a0651642a4485baaa21dbc42d81ef01721324995857314ea) (q (ReplayFast.packedGroup 6 0xc841858323122e05bc0228a7f032a0f043aa83b1159a0f4c11e8b1487a701140b783d10cba0f4a566c0450eaa0ec41e08ac487a72e7c11e823515fa0f4a3aacaf7159a2bd463e861d0eaa5474a2e4ac587a22ae61009000832b020407083210646245c03a82b3151201148f68a7f032a2a5e01f83d295130e1405f491780c6245c0ba82070a35245e03189170bf520c641883c08d5f23ec47a88bf11221744357847894f31ca4091942b06111c7673780ed1de5121e80482012159067e24384cb09ba1c0c03180e1063e0c84191871d033e098405c8a7906b20d6c1bb91ed0ae60db459590a094f301dc070832106160acc1238a730735067e070831f00ea1bb426e870300c60c8419182b3048e02fc1378385029a0de40cf816d0cae0db41e98045007e29fa03ac4df01c201d41c282b3017e098403b83230642136c53c816f063e0db41bb830b048e011454483d702da2a5c31f83d302fa345254bc1e1152d0f5e14a83d6952f05bc1e9817d0162187c5e68af50a3a2c6a544c16f048e0fec22587cd02da078438383d315a205f40584a7980ea03841908377070a018c18582b3048e02fc03b8cf914e705b41ebc3d7043e051422a87cc922f03841c282b3017e09840318f0e80eb136c03180e100ea3cc448b8a6f856602fc1308f04922f0384190831f064647d41b648e38b8e41fa03ac4db00c60384056814d071202e403a805f20f20fe43514075871201c41f0831f06420c8c12783fb07ea238c537816f122e390484084770852011403a4917871201c419083230e96245c83f8e3f08ee011457b491786f217146a5891694df0de46ad89179a8e05b2471c36d214a428c83d85c517f62fe43d38bec8caf351c84a45fba14a17de100900682df2e0c0b7436d8cae17dc1b68bf28bef148c2908bd887a717dc1e985210a3a2a222fbcb851712147c54943df8f4e1e7460343d3958a2a2a1b6c51f17c1062e20f802080c70384191832100c6056426888e306160acc12380bf09b601dc130826509ba13142cc859703160db41cd829106b60f4c35186410bee1a7a1e9c88b15710db612382b301c2018c0ac83230642134426d80bf00ee098497784dd098a16642c3830b03160994471837706da19046f38c6702da06ec2fd841f15710db6070806302b20acc26d80bf06163a2c26e8587071a09842cc818b06ee087c0b6870716ee33fa0c5c23d248d018e070831f06420c2c19182b3048e152c3348083017e120c25f8385029a0de4adb806307a6062c0ca919106da36140b683b38ae60eca1b6c29506da0f7c2dd931487a70c7c5b5832106460f4c2a684110099244674780f51ef511b6051806308da13821d9cd5f076629d2418c081017d1f3614a95a48cb303d407d8dfc8b031e9c0384459806201321d9c04516550e4e0ac87cf073505be5888af10a3a2c0a070c2b302de0ecc1468393029a03840d9883087bf104c0d8436d884206c2167c0c1288d048e1a582ce81c3048c0b782b307660a341c980b906da05bc15983b3051a0e4c0a6815302b2315c07080e5002a0f4e20d804c86130bd4aa64123856605bc1d9828d072a1e641c98153029a05641b6954707be0c2422c8123159a29cc5778af515121b4caa188f324fa54543de8af882470acc0b783b3051a0e4c0a9815908b20c241ef8395029a06a41b687bd024505ce97a858082471d0c6718799024629bc56c8acf15aa0d4c53c41238e86338caa382b304861ca432c8a77160e2c2c545834b0df60aacaa188f31186213c93e92090efa048c53a944716b64fbc4888173078a17cc58283d3007e2b8a0b9ca750aa60acc25b80b902e5196628e865914f62c742ad94812a29196628e874319c61c34313c8fd1172161222cc30907be0acc0b783b3051a0e4c0a9814d02b20e541b695470f8a2b5c57b8ce30f7a1f32184c2b302de0ecc146830907250f7e159816f07660a341c983df06131bb418443df87be0acc0b783b3051a0e4c0a9814d15a22aa441843df856605bc1d9828d07261bdc18443d5a5ea160a1d9c6270c1e121c313816f152e189c3078917176e0ecc1ef83590cb211646088b8d15a20f540254ad195a23b1c5874ad195a22a343088a8e95a3186430f8b0c88b305bc313860f07be0d6432c8ad11632014422c869c96330f7c1ac865925652c4e20c939495a3189c3078917176e0ecc1ef83590cb22b9c94f920e952f183c8e946278c4e1f140b78627163248ea53cc55b152d24465688a7916262bc45878b030ab6338c4884c7d95de1e9c57a4b9f8daa1b8457a462782de08443134a978e1a24444798ad724fa54823e6cb1f18fa2c244888b1a8c4f245c5db83b307be0d6432c8d8502de0db43e680550c4e551c75886e1152e152c5ad8b9f0a3a3ae46998a9b0592401a699c1fd200d2e7e56b8b1f18fa2ab448881e716364024265857292231e844884b1981720e623e6c16f00aa245c5db83b306da0acc5cf86f704da02e4159956f032e0ecc48b8bb707be0d646c2816f07322c643e6871d099615cc53a8f82963305bc1cc81752a8e0db41d98917176e3ac432c8ce3152e2c6458d8adb15252c663cc8b18952f2abc55f82f3152d338e36b86dd163533565ac861f17f9334e15594a899171e9c3ce8b1c98fb2c2453e855b163d2d6e5678b5b16112c566088b8c95cf2b9c58a4c119822) (ReplayFast.packedGroup 6 0xf065f98be907822cc22f9c0710be600fc5b18b650f4e2d9a2f9cc2d185e1e9c61843b38766152e53e8a7b0b0229da1d9c3b308db2ba403843b383722f7423683b30b022bea236c5810be50ece369803f15161e9c2ac83d50e19062e0b7848700c61bdc070831f06420c2c19182b30a9619a4041818f033602fc26a84bf070a05341bc95b708da0ecc0c585ab276d0ece1d985fa87830d2c1e043b38e0a0eca2fdc03102d917ce5838a8b0c462b8a2d5c3ab074e104c2a684a088ff066c0c786f7048e4edc76b818b059511265528acf03ce2ada1becb0506fa2c1a1c6c30925061a6c35184490d050b2e3a090f482df056415980630f9e05bc0cb823d0c6e0e6c14681dc82df05bc02282ca8377009c5af416f8f9e0564159830901c20c840b78a830376136c55841bb82b2134407083211566121c55e8323157e1b4c40788f5112223ec41088f30c460aac37d830b155e1ca412187cf00c61bdc15981bb039605d405f84c500ca2ad423288e708fe16ac1d785e483770c8c1908abf035206b46c28abb15821c1c3cd816d06ee01c20b7c2cb090e0384190830b06460b840b78b1b15aa2a441a481e723de06ac355416f85960384191830b0642121c268838d0376136c170816f0bf600fc4798aeb1596213c8f741bb871a0384191832102b20b2c159830b00c60b84549893f150a2a540f3879b0ef619ac3368a8f0c5622140dd80be871b0384191832105960acc18587cf05c23614262838d0352136c2f98a93150a0d240f391ef0d57215441a82188be71bec155803f159629c457082430692079c04d883282df17cc56b8af715d62c7c0f38ce302de203a2f9cc8d0da61e6c56c880f26e247ba165c0e106420c7c1658f0709b62a7a184c357046a0e6a165c0e1063e0c8c1658b5709b600fc5e942cb890e038418f82cb16aa121c070831f09b600fc5e842cb81c20c7c18582cb168e00fc26d8bae85971d5436e85230f9e038418f830b05c20acc394830905962d643cd86ab288a2414427927d0be50b2e17084c5071a2d34590809b01860d2c16543098e52090c37d86dd0a46038418f82e105561ee41a5812310a6216447b890f06121e6c40788111b0a13140d488450136136c5e4481181c20c7c26d8bd4901f0aac31187128f731344070831f06460b8440887b9101d20463e780e1063e0acc1c6803f09b62c9a407c4db007e2f523dcc7290f361ee4a22475589a2121c070831f06160c8c1708b4b17be2ec4155872910222f8c3cd880f0eaa03d4a2347558eaa214a408c4d101c20c2c18f8bb10486121c5ef86fb0f9e0b841598d85098a0e340d48bd716520d2c091809b2b75203e26880e106160c7c5d8848717be1b4c19183090f73242c3aac8f70bf51aae5a38a7916410e361ad81590ad61e4c1c684fd017d17ee15584db0e221c5436b86d30c463162166c1e706920b322f9d4472a3203042a9838c890f018c37b8ba084ef0d6c3c941bd95e6147458b407586b61ee41cd406380ea135c03a808301c20acc54480750106038418f832106160c8c17082b300c602fc26884d5097e05341bc838904ee17cc2fd8071090e2c0c5848b070cba1e6c5858d85215a55dc0de941a890f2ba401f86ab042e55dc24346ab8d561e9c6458a91157a06cc6c246ab96362a4c55f87a10366361458f45fb86420c7c2a98a75298a08946c245f394da2a945538aad153e2aac3d3861d07aa517213bc2770a4201145968bb317ca030c1a5872901360b2e091812590ae204c092427784ee01145f9427784ee03d4165427784e609dc1a58353069e30c461d8c35186e30f46068a5f1b0a2aa447981b31872230c5b383c90be509de13b8273167e2d0c59c8b37167a297c30e834911e62cd44618aa923c62d02165c2470bf62cfc5a18b3116722cdc59e86ab10a6511c94082cb168a1c940f387910d022cd2355c61d11ee227c52f945d04ea0aac2be8b25095a46441e48b408bf7091c2fd8c31187630d461b809b0ab204a440888f7113e297ca2082ab07922d9c8c88c388bf70f045f48c8318fe317430e85fb10a6215c47b881314be517413a857d025117ee091944705961c9464281e70f221a0460a43c1813615641e043d38ab2030c1a5809b078304a4408880f113e214425486ab0245018e1e080750106018c070831f056602fc26884bf029a0de432b8d8502da2cac2b98d5e8783018c2fd4195832a29fa0cfd461114d06560ca85230a3e318a0cacc590a42314a0b7c8f3109e434a040cf5301f6383a03ac16f02b20acc05f816f00ea02041e08159056613140ca8f2f0b460e6c1ac83571f710656070837700ee0c8418582b3048e52fc1eb816d19d634047d28cec82df0384190831f064605bc1b6819f061606545fd8bdb176a2fe45f68aa70f4e1b741848585117224320cac0e106420c7c191816f06da067c03a830b05c20acc123819517962a7c5d78bc717a62f4439486e10f4e1d5c485890511ee213c3868cd3024618445a48b27179e0d648c8419581c20c8418f832302de0db40cf807500c60c2c15981950eaa0ec41e9838510623d4a1e9c06307a641ea48bc62728b91d561b68bd917c22ec45ef87a70db6517447b8aa112160c221e9c07505660f041dd800d0102104405f81b7829a01320cac60f0c2618743108bff16aa06dc11e91d282df067c03a80e1063e)))) (q (q (ReplayFast.packedGroup 6 0x23343f3845a88cf1b2435d8249048e0cd419981130ed10f0622a858b026e4b221d9c02503161a540dd83b31b4636540af816a876700940c586950d26082c36686c90d76092412383a908a24dfc11a822f0ca60ecc19a83330ed2151496e43b38d921aec12482470ed652342784377804a062c34a905519e2057c6ca418b8376009410586cd0d92062c117823926fe0f0434b919b001a0ecc6f48dab074610cc1bb820d2ba2194c6c484351c8612c427695ed11990dde012818b076608bc9bf8dab0376119c1bb8d9b07ca571a233c18b07821aec36685e1004a08bc8cd800d086a0fd41df43b3850e1b24105802507821a5c3c8818b045e4dfc11c823b0d8606ec3228247049a0ecc6da90a91b22119c1068d7b0e9a57bc86492a7195e369ca4a8c9e88cf1b3435d85e11a22171c0e4846d171619b45c843b3804a062c11783c1233600ac13e86bb0d2e1c8c11c820b0d8606ec32286cd076617845bb85b7263e21dc46783f5277e10cc33143b3837617b42208025031608bc1e0919b001a1a5c9bf82390c8a082c36686c92ba20ecc32984350b7a390c276854b206a0f9c43b887d119e23843eb86610cde1e6c9a143c1804a062c117937f078237046d1843308cd0f0610583c10d31062e105818b0d3215b41e0c3c11b2915b60c5820b0d86370421984671b460fb48794467804a06ec32290351f4221dc68988cf26060eca0c5c44b04161b0c0dd8645004a1b3436486bb031616f42f085df074e10d401383d308ce08f4329842509da15b46d58433074657b47f8456d8c8a092412384330cc63f4446b8d29259a542c0758ac32be635ea2a5cde91b6a35041d18441086621e20c5c27d0d76009434b87230896082c3618289048e56340f08531031637a47788d1e8a632fe45aa8ba717fe121e30a8cb883170094144827d0896091cac681e1050e1b2410586970f22062c5fe8bab16b2335465c418b804a0a2413e844b048e56340f086bb0d2e1c8c10586c3037619143bb879b0f42062c2438b7708c23d2a243c249048e02c46eb8ba5254e412c2c985891221062e13e86bb0e461b245fb8bfb17da375c2c4876880ef3fd40c5807688db09f435d872316ba303c60c8c1b182e1e8c30c8de888b70924123950b23d2084c0759630878306ec01286971b824d346e243b3804e0ecc11c95b28377082c6e4820b004a1a5c6fa869504fa1aec39182870d920a2c1448ded1bca1b0c366824b048e11b4b2d845f08b606ec5bb85e10bbe0e9c013819d077a08346c7865307821d3421292a70a6203fc6e941bb8416009434b869508da596c14386c90f220a2c144827d1bda37943618249048e08cc11e823903c20f049328d9f0376529c19a948d1b1d11b610580250d2a09f4143828b051237b46f283c124ca367c1fbc43507ea38921ebc2292aed009610580251ada1934690418b992e326a012c025041635b46a9844b0d921aec143818b0d221e440388d690866198c4668ce507ae352421a83f722564b8c6ae87691ab21ddc3a58a432aad0f5e22583a12b8e0f841f292e31a9a356497e95571ab9062e012820b1aa61b0c6b1818b1a1607241eb844987e243ca1ebcd6d1a9a0f5c1f388b087a70fac879418b9ada35a421992650cc63524466802710ea415c81a8d4c804b35a46a984490d2201c42de820b03160f4c68585cd1a9210d41fb83bf004a329cb2694b11ab10f4e2258289050e57540068229009d062e6a9869100e210cc1058d6d08960f4c31f90f31a9a110467292e31ab21d2c0c544498b7a0a2413e8d630b8e17146858d4903c60eca20bc4bf07790f5e6b685ed1a990f4e31886c28783191c3228d3c8767009caea4377acba4efc6cd436d8c2e28ca105c20b0d1a1a2c6a9420b88ae082c1b68d631aa634846b48ce50c8e49949c48d4886db115c10586cd0d920a24143827d0d1e1ffc1118dc11b8a34bc0198051215210cc3238cf11b4618240908137025a58bc6ca83a30f26333c21f92db0d0656446598417119a4c0c86a420b8d121a1c6a9418b8746199446691af109235742798039198505be2b68367014e1e4c36384b681c30d3c04b920880ef31143d48c8880c70384191831f02de0acc03180bf04160ddc19080770106062c185824707ae0ecc0b6836d19f10ece070820b06ee0acc03180bf04c201dc190830b048e17f4539420b81c20c7c19082b300c602fc041818b02de0c8c798836d14de07e478a40638172082c38484bf099203841bc816d00c6545c1c4814d070a062c0b7848706420c8c1e98657152e11b21bed3710e25082e1d980630172545c15991fd01c20e241bc814d070a062c0b78487063e0c84185832305c20f4c1058a8b15221604549420b82ea545c105836d154a2aac55686570f4e37540b6420b8a9601c42f98c7d07821b743a5851d15f62c1c567870101360aac3cd824306962c2c6c281a9108a3084416837d04162aa422445f396122c6c56b8af715fe1e8437d82ab0136552458f88a31b0a06a4a7343d386f20e1418f8321064601141b683c18cae356c0b643b380c602e4a8b80e1071205341c2816f090e0c7c190830b06460b8426a83b30be60f040228b4f169a0f4c59043c180e217ec15580450d56188c3868b3101860f02386c7290f4e1b4c596871326e2048a355cb2717960f4c5e445fb808a2fc45f383d3165d) (q (ReplayFast.packedGroup 6 0x486413641a79236309c1588c65188631dc04188ff10ca1eb41b882e104d61be42754083988631943d682a9141252a462d808314ce1c4438a86d50c1e31b40d38b7f2a2e0ac40cb807b010e06c40f041a785521c4436a8c6d0da631e438a860f0d521a9437c82470df61864639870726ea16c460993cd0686518c0cc837301322f5442e8c5f109e11ac8cc8aaf0d9d020e62182a918ca1eb4a548c5b2a8e020c5bf866917aa551463682e105521c4438a86a50da6186463c8c73062e4dd461981a71825020e62182a90f5a52a462d80832a2e31b436a8710923731dc6328c430f5a531c63b8c4318ca246c3d688ff10ca0dc248dc7ad05520bdc17d82e317aa31e4619891b1826531c47f8865152919a6a54954518b631b40cc866895570bfc5558c78956302642b64aaf8e6a30ca555c2e505fa30cc5768aa981ae0d7c22d4aa78d46183c3894aa18dc6094a54bc32d21792a561a1837295272dfc01d8a66952354cc619891b18251a9e27f854c89530ab43d080992a6e1fdc3fe91e711fe12a4353871082035494080880b10ad2a2e37585e095131c0413d88a109592a163248e06950719240804129818604a253fd3ad00a529f6150953094f701b4034892494f319247074a778dfe29da0b9c1730e2129de0d780e094e71b6492e4a71812e539a537d449245e02ba536c2af063e0e52521d1bf0c120eb401044e389d6138c38c95e89223445c8498fcc90671474b0c4831906620c2487c7092bf5243620d94d092170f847124767a5de475c860922480bb4bbc02e935e8e3b140c399854e841702e424b820a8b431684a8d41c18c16480c0e0919a8c9303b40f280f901d61c743b3864908964e2476288dd119f057c02a46498b3e112caaa9387004a233c324944f044a3314482d37328464b9a324c8590d36588c32448cf804a10dc2cf87e508964e249c3868f070a53f40b093bd017a04d43e6937319b6332c66b8ccd1f823362458c777088617b473c90348ecf1c7407681e501f203ac278859b19a2333c7748eb7070a057ca7e8161277a3b3c05e8fbd253a106c3e64483a62a1d9c2418df8914f122444593de90e31c2438383d890b31d9434d471d81da03ec75c80fb01da3b8c03281e50e3a057c0398ed090ab324c64a87a918992116445848925d6512a41ac06d04a920ce4198bc30f362f02419c7a30f3e3012418cc09178a1ea4603482d99fa022a409c64703f6198a408c3e513d11fd626c89e88f7313bc3a5939a8ef71bcc136475580ae13cc23b937b10d221bc8d187f5237251f2391c733258d1c36146827f03c51b1e0d7866d0be110ee03e9124813f027c21d412986964a04094881310ad127e1a1849e8d87580c096801500951aee21a83ba8d5708bc0274631885e1d2cb1493008c4b00b47cd45fd88e643a22fdc7290245076e0d981da8917176c1fc857680bb0174011811504c2122c0484537a2e20512299c4570a6507960f28e808a6714ec299854325ed07960f28e8889eb126c29b41e59d2210cc3478e930c8a079473e86951d1e171c103866311a2205c23e8e7e83cb07943478e92878b0f8c06341e58d2a3a443358e8f03ca3a1c8548e8507d64ca41e991c526fd07967488e8f0c8a19ac2198cc1197e0f1422085ed089613d4854903507ce3144742887710fa085c01388cf11c21f5c8cd805103ca19bc01886970bf63a5474186250eee16f47468883278517ee21a83a71d220b8410486971d2a1d34600876f0e66476227ac1f5041a3a0c7488433206a21dc467869709ea3a522f9c6d71ba2226c38845e185761c8a2dbc6d708ca23622c0c6df05f6094a049c2b50dda024ca87456d84ae484490a454b868e1e94057877d24fa1fda2a2c32f24390d4e2af83531ba2548405ac8a1123101d603182b9016a01d2298c7b506460e52258c6ed2a2111b637682b504dd02a6054948e88cf0c8c3e0839488b70c74a0243dd83ee3aba1d9c64d08824a1a1bbc4f910f10a2e0ff81690b9a191c21591b72bea46c443882ef216d092e21681f92b31092609692b884170fe499741bba1e221da0c5c151009900960c580251ad20804690418b804a062c0ba82071d39062e0c5827d0d2e0a1c01281f505120a2c1058d3903fa23740dd8d008417082c0c583b3004a07d434b81bb19c20804012420b83161a5401281f50492091c105824b047a0cd410082091a49092e36686bb0496091c0ce8011004e177a105c025040234220ddc38508cd062e6e28025040234ba012c18b1b8a062c012820b0d9a1b2435d828704fa091c34a869708961b0c6f08df10f221c8c0dd837700664dfc1e983dd046608bc2ef83e108da0044298861117ed06ee012869504fa1aec34b8723050e1b24105879108b6062c46e8df11bc21b0c0dd86cd07ce17b4236823b047208342f08d1b16ee07242308b6d172e1e8c5c9446d979e300c5ff84610f422fba22dc025031606ec144828704fa0a2c22d837708da1a5434b8de11be20f9c2f68d011a72193480e8c512c22376a236c18b1b89116e170818b004a0924123937f046a08bca468dc507671b2435d86970ed50dde6d7818b804a062c34a8cf1004a062c34a83770d2637341d981bb0c8a082c23684f1070a413c2338ccf045e10cc9bf95771a5e368c9728dbd0746116a236c645048e0934af790c9196652546dc445bab22) (ReplayFast.packedGroup 6 0xc9c073907906f218241bb841f074e004c00e86871d5a2fe420f8ead06ee0e9c009801d0b2605643ca8089156a25644ab879b12b518261bb841f074e00743048be107a22f6c1c286a317e22c6418f830d064e039c2d2841f1d5a0e9c009801d17f32fdc9288ab497ef25644ab87a712a12c663048bdb070a0e9c1e88ab906ee18245f083a707a22f6c5f883850d46009420f83ad075600744a08b190622039c5fb8d9d1daa37e407a911497ef26941d683a917f2498c5ee8bf697f30eb41d389a3162a2cfca5692669633269420f83a71d5a269c3cd874b13522c6488a4bf1870a0e9c192832902ae2ae44d289a70f4e267a58ccb6716312f6e1d383d117c2182400f801317e208ec11e8bdd17b6068477a89a517ef25cc30f89a097e30e9c7954bef85724a0a5f6c56b24152fa61d38be517cf2ad42cd8a7897cb004c00e808909a202425f0c2bb24ae18245f08325074e17843758413083e153c00e830d01ce004c90b8091156a25641bb83d1047647da5f0c5e10dd2485c1d3801f002606945f08be39dea0f425f0d2170bc21ba400f8013034a0aec92b89a71342178437582bb24ae18241bb83a707a21d2c488965720e118263048b6d846a2e2a5b3c3ad07522db2304c3a720fe2e2cafe82bb17c20eb41d48b670c120e9c1088ad316292f861d683a924c62d0c11e869a95a7311c1008ad320212f7e4c58a07146a35cc4e84bdd875a0e9c00f8013073a177c131819c97b70e9c7ab4bd997b22f6c517879b14552f6e3d087a714892f6651f8a410f3a28a20c5c0190832062a5ebc6f109412f564b2816f13d92f461d683a90cfe462a5e7c4dd008224a25e6c0c31d892f2e01d892897933b840bd817d13952f1e1e484c313d92f1631a863315fd2f065798a06976f2ecc52287a514552ece3d5879f145d2ec61b09234975f1eac3d68a3e97232e4451f87ad14552d360478b4c97570b8c5d3c06b1c892e961e489ec974329043cf8a3e973f0d9c8f24b9786ee27dc4fa879b0f4e27e4a5289ee97271e9c4f74b918f521eac5144b8d926e1ea44944b8b8032450a5c2c19f13d12e0e1b2939c96db19ec3024b67850247225b2c3ad075227cc931897a96c70e9c1d483fc96bf11841fe4b5d875a0ea4518926313092d6e1fe8a0696ab262c3cf898c969b01ac71a4b4b8e0a1cbc87a4b4993ea18444f84b459386160614e8580968730a49218b12968328d43098a06967f269430889a0964f108420c8ab3056e0c24341436d964e0db45004b278c262c9a59ec06b1c3d2ce630c861b14092cde1d39078966b2814503879b14112cc654989aa965f0e9c1d490830bda41da58ccb19134e26944cb87a708c2267a596cb0d13152cae1fe8a0296530ff44be4b278c222812592c01f0026485c58ed24b03392c2e5858a3a9633269430b89a2962f0e9c7e54b15934a268c30c897296230e9c1d4819e961b25ec3d48988961728e43d489f296130f248804b0787fa067c57fc9e9140a1ea45034afd883e00740a38d2c95f70e9c8834af98172023a57bc9c90f4a274a579c0411271158621895ab0a550dde2b083771f2115861d480710ac22bcc47680c68ac32bcc03883a9018e1a542b040cd8592033255ec41f15792bd64aa83c9129d2bce1d383771eb92bc637981a295df006420c86aa95db1be413842f385e60b9417489a685e7265417989f695d32b8c4ca82eb13812b8e17282e313212b8649482e512412b56490894100ce26421bbc377074e2b548884ad9a846593a56bc72125412b56038837702be459a1bbc07115aa10b42d284130832118c1fd839f00320ea4347815f28d6506c8a59183230e3c04830917f08820dda56ac3a9074e441456a912907ce00b400c8ad7225e4c7c43e88e1233644b410b934e95af1a3c0384ad58b4a104c20c92d48eab03bc2148754910f10b44434acf9292275417a89f6959b10b421983d095970a0c93c4a9d840e02c254cca991a6e2a72560c439091e0fb41dd4abf8d723b7255ec01d01c60c640744abb8a8e02142a64ab79116486a55ac64924d1156e2ac855b18bd1f063e085e089c31c0c270482d811e20b4a8747af8e5e1b9c3d7876a95670adc11e9282955f0c8c3e282af046a57f23b8c7350ee12aae37485de952f3c6c1008f72952726ec3d489b895231ea43d18b9a92371ec48f246a58a1611548e6427980ce0be412a883f10721f7c42f8279015d19a636b87128b631b4c3d3871084630d5c118839a86e31b7c0bd8253285a54ca189c2a100ce1b7c183921285fb1f2c922426981324852041c541010506c604c8a72834f08e410840838f861dba03ecc7718860aa448d8c27010623ec41081a7056606c45ea82fd05c24fbc636831318f20c041748aed186601f4948826908761ad45bf81750c3e54cc9e38c1286270acc17093ef18da0aa45bc8a972a562bb45bf817505ce187c54842fd83622f5448d8c27034e0acc63b8c4318ca1eb417e8b79152e0cb45768b7f2a8e4fbc62d8c6d0a3e187c48b42fd83622f5463b891b184e020c47a88bd188631943d68c790fa21b4c0f78313065630cc57685212a9906c60d38c771236309c04188ff10ca310c63287ad06e20bfc17e8c7916f22bb20d3ca9318ca310c5338c771236309c04188ff10ca23f43ef87ad0562069c0c88bd506e20aa417082ff155631e459d86f3012e))) (q (ReplayFast.packedGroup 6 0xe9c56f8baf242e007c009933f034a08e48fc4baf803e004c319863d267d15463d98551175e0e9c1bb8aef23f130be7e9874b1f9930b61d383a922061d2c87f4c1b84722f7631e81de975f0ddc3d583a7175e2f744a58c1b07a218f43a58fcd212626840fd902498370ddc1d383d10e962ffc1d38fcd07a2252c4b989a1133e424c26e863b180b2484020899697bb0ddc3d483a7134a0f443a5902503f63f325d7c3a706ee2b7c00f8013175e4cfc5ee83d123f21d2c34a8afa975f007c0098baf2496493c0d24baf86ee1ea41d389a507a21d2c10090248aa31ecc1d3801f002615445d7876f065e0cc460d8c05184f499c0d24c058ede0cc41bb83a7003210645f189a50f5a1e8c4cf8c051351306e5d787b30ede0cc400f832f05c215441bb83a7002606749848c1b003e004c0ce8bfe983726944c8897313420aa43d186d91792187c4d48253287220f44c788212a652ebe2a88c0696132ebc5158155161130661bb8a3f0f4629141d38531175e28ac4d38c13182e30645628b07874e0ea40ea868f160d306600c8419294a014a60bc3650d023056119939c982705d41bb8a3f0f4629141548531075a0e9c00f80130756262c0d0819d0dee177c8fd860f0c562794585834105e606b40e5881f903e21841b54c11a94a25ba607cbe3134d30361d683a702f605f44e88a350dee1792603c37717e328fc3d18a45175e2eac5154bc1874e08bc5e88681266e1a7c5f8869a9757006420c804d167b013c34094a48e330cac21d8719161329e44c54719865618e611c82148aa31ecc2a8863915ea1c64195950e8e332bd44e88bab0e324912416c06b0792393238cc94b146a0e9c009801d0dd628545848939167a20b40358e570b8e1c6472a4b09875a0e9c1d4871909be132c9318a07144228ec3098b08975727444a58a35074e262c0bf8fcd17560ddc20f83a70832137451584cb0afa3f3c78481470ae12eae59e84d317812cf649c83a70026007450a882d1679252e1d683a712952bd61d683a715ea2d363748b418c66177a592ca2b09ba2f0257ac01f00262bd40d183ad074e0ea431e924524b608e43758a3b164a137c2658a0716822c245104b25942a27441d38013003a2d3449c4af5a42e0cac0c88c87131618ec5e04639803e004c31c8af5034a493c0d04af58c662c924a5c6e90bc918e62a88bff134d15463d983a7003e004c3b786e70ed21cd4197833115ea18e40d2894b0aa22f8c4d04551865e0cc400f80130dce18e40d283a70aa22f8c4c84551865e0cc400f80130dce18e40d282e1074e0a743718bab17fe264c6bf897317923f347cc8253085e191c41b8665109e234ca2391b90aa12ffe1d38be297570e9c1e84639875a0e9c2ef85e50c7255d24a5c6e70ed21cbc3d9876f066226a400f83a70026252a57ac6e70ed2007c3b783310e5e0ddc1d380130f4a26a44a5c3d11afe517c77a47b38a620ddc4a48bab17fe255c3d987ab0f4a25644ad86e70e5e1da23d9cbff12ae2eac1bb83a7075225443d98945242e1364261894b180e25641e8862d0e962bd487f4c078f6625145ff895712a2137400e8013099e022c258846d242e0e9c00f832d12822b140ea945e8f6725445ff8957175614c44a4842108260e9c00983ab08320074127829d180e24740448c0d12b21dbc37382e109421da43d9894d25c21cd44ad86e500d649bc19989471cae3944700883703ea10bc279884f0a56434c4548647254930361278bff12ae2eac298894906ee0eb41d383ab0e861e7c56f895b066e0f448fd874b0dd63944035894c980f2ffc26e895697ff14c44a48377003210643d487ad0f46301c4ac4bab8a6225241bb801908322ffc5d589570f5a1e8c603c95112b63016a1c919300a52eae298894917fe0ddc1d683ab0e062eac4a887a512b6300e0128df90f5d2eae298894917fe1b9c38183ad074e004c1d5801d0a721374045894d123a165c6ca8df921ea12c439a89451756251a5ffc377083e104c2a689590a9e1ea4267895697fb025c537c06b14dd16ae20f86eb0b552fe66558df897ef133c0454af1803e004c3778af097c30c8c8de4b1783aa55d253cc03b1271182600c87fe8217042408583972a260d54ab84531962e14c41d383d106ee107c009801d16da0e645c5830905720abc3049505061a0c9c073808914f225644ab8bf70f361d2c4ad868129561a7c2c48f308c1314c45c58309055e0ae415b828517a2182458b8b6d073200941bb83a7003e004c5fc94f5134a2f844d387a70f36267c4d48681266e1a7c5f8c4611d8619025f0c3ad074e004c1d5801d065237e44a0808901012c6606181e4962f14c400c841905760c240274531962e14c411d8211003e182431980130c7a47aa58bc6090a6218f4319863b074e007c009945f1632024c5f0869515a625cc5e48b1697c31824298863b0c7a2c6415d95fd17152c661c28bf912e600fc4cb4531874e0f44012837716322f845f8838517f2062c2984bf9874e2b12298c37907060e141bb83ad074e004c1d5801d134a267c4a087a10f4e26a44d38705286a1cbc2988df92aa61da455a86f101212f8658c8377074e2e2c0c5823506ae30a4afe82af2aea3eb44d2899f0f422f8434089a897c31e843d389a91236269a5edc0970ad92c6658c823b04212c6611d83a7083e007418f8325061a) (q (ReplayFast.packedGroup 6 0x263232dc70301920eb41d58609804a37e22d7c3c70dce1ecc064854104c616f40658377074e16bc3648d0d0ed60cc45e445af8dce1c0c1d683a7075637e487a87af0e6a2bdc0bf8fbb05c6277423cc7a513cd0f1e13185bd019611e44e8829d0dc616bc50383c713162f7c0bf86210c5a28ec0d685ad0ba223042e1c82303950f1e1e380c88b5f032420f841309a613642a3447984c6032c06487b306ee107c20983a70f5611e41e8865d0cb61d342e18bb30a8e27242d7860f0c2a18845b384d31405170e1bb80cb0f3e136401f8bab141116be36d83a7073e0ea40bf8fc91f76160408a810d107a387c74b88bf00ae011c2e887e70b5e52ca23cc2630db6032c1bb87ab0192144c3d983a707a21d141e389771306090429d84c312fe2604380846508f2223c44c88e70fc2170c2c043c7883e104c31e92450dd6151c2cb86a30c121a62131c0cb01921ecc2988377075a0e9c009801d07520f1c13186af129628d44e589850f56289492d853b09b2130c51884dd141e280450d8933011e20b2357c3a7165a1abc51a87a914651abe31b839c878f0eb41d38541078e590c32aca250f5a28ca1e3c3ad07561c0c4a58a250f4a300c51b426381960ddc1318a350f521eac5198a2509b200fc50042638a620ddc1d3839d02f300fc5e240cb8a620ddc1d683a7019605e42f2839d0dde2f1431b803f12f505e606580c90a261ecc2988377075a0eac1d489f1004a05e44fb85410a8627bc4f586e104c625ec92d8d7f13e627d45a487a113f21c14a1c8df9135619540d789c1289223cc35788c3030217c44ca866b04722ea448d42638a6227c40bc89f7074e0f4401280cb01921ecc1d683ab04c60cc41e38df91792343a131c5310f6603240bc89f70a8627ac370854113de032c2898655138205fc3a489f50c3e098a3a4c3a7019614c40bc89f70f6603242a089ef0caa27040bf8fbb0dce1dac39a89d504262ba232ac53106ee1bcca87876b13ea1cbc2ecc7a113f105e61d383d1019603243d9853106ee0ea436d874d0e8a19744ca85d913ea1bec3cd87a713f227bc29d89eb0caa25ec5e0861f055626ac0d581791f7635d42e1817f138210ec494871311e623d407085b717a91956065926c8bb314c41d383d10cba26541bb874d019603243d985d9183625ea2ecc179074e3eeca87817f138105e61d383d1022630cc78440cb8f66007c065801302f24cfc170853113e2032420f8413074e0f441e389c1034a1b8c198820d08f627d42a8cbaf248a1a8c375921a878f0cbc19589f70cba26520bcc531019627c40ba80c90a261ecc1bb83a702f227dc36d83d10e9a19744ca83c713ea1e9c4f7853b13d611ec0c8897b0c3e431c2a889f30c5e27a4357880e8aa317a4320846109e111ee4f88175075a007c00983a91382068ca97925b107a27cc45f8611079716b42e843c782f2032c064841f0826007c00983c70a8e1bac60e924503450f1e1d383a906ee14c40bc89f707a21d3485f80c90f66004c00e853b13d60f1c90b84dd138224a40478ba6878f18b431d89f3178e27a20bcc0cb0192144c3d985310a82150c4f789eb0a6227c40ba801f002605e41e389f5240259921e3c6e10a620ddc3d089f90e5e2d9c3b589f30de618444e082638d5e51220bcc53113e21b840ba83770c1e05e44fa87a113f21abc39794490ed61bcc4e041798c1e27c43708175003e004c6bf862d034627cc25885ad00ca174444a847a819703243d9853106ee0eb41d380cb02f21504377876b13de177c39789f90f4218cc4fa41798a6227dc1bb83ad074e0eac1d483d10e9a1d2485f8d7702f2183c2ec8bc50c6e18cc315897b13ea27cc3cd87a7055606b41e489f913de27b48fd816f098a30c44ea417993ee0e9c1e8874d083e104c1d691d50a8e165c27840cb82ea03243d9853106ee107c20983ad074e0b840658331065608340c989f7138225ec36f829f04a620e447a81790bbe475435186e90a8e11844fa880f13d105e65e28baf101e27d2065c7b3019204342988377075a0e9c4ca80cb13ee05e413181970bbe25ec3078175074e0f445d7862b0e9227d4b4189f282f327dc1bb801f00260cd40ce924b13ea1e6c5d889f881970eb41d394ad065e2c5c56240c98f6614c41d3801f0026154406489f70ede0cbc19880cb184e0672065c531019227dc3b7833117fe2652064c53106ee0e9c55580c9073a27c4488874b07a103261d38377155630bc56f85310192252c4f8863d12f605fc0be8b0681930e9c1bb8aab185e30b456f8531075a0e7c1d489f50f360f444fc874b15f6496c31f863713e627a44f883c9078e0f2c32e86550cb627b44ca816f06560c6455e89651382275476881790192032c86e4afb8a620ddc4fa87a713de1e6c4fc83a70e860f445868c3313e22f143158afb13e530ce32e817f160f265419589c095f70f8429883a707560ea42f483c90c8227b4761925e95570ddc61683a715be1d0c29883ad003e004c1d583a9155627d437d879b0da61e9c1e889f913de1d2c583860f15f64cfc5868bc50bb218ac15591fb13e627540d683c913da05bc2628c3192ca331c4944afb83aa2bec2d28f30960f0ddc1d387430a620f443a589f50f4e27bc3cd89f9185a44545b389f30c3217b430b8b2d223227a458384610d452aae1d3837715be0eb45d78aab06ee) (ReplayFast.packedGroup 6 0x27ac036859b1c1d162e397870501d6107c20983ad074e0eac00e8df921ea1bc44f5854900da464c72280e305da463c4ea443b86ee0eb41d383ab0f4610ec37884a10a721d24382872f004a124221dc0c9074e10ec3b7858b0796195604080c901d6107c00e853b01ce1746aa9920a8b1703241d38ab5074e395c3b780c901d6107c00e80e705a20c6c71580812aa60804a1a89a88a770e9c55a443b819203ac20f8413074e152421d853b1c8a0be41738e0f13a626fc2c5920a8a7703ac20f83a7003a0f2c8c980e3231e14ec2a889bf00da27622a8c2e7179914ee4b0806d12cd10ee1d683ab06da0f2c38286088797285c03689d286db0eb41d383ab195a2fe20e5c0c901d614c41bb83ad074e004c1d5801d13ea05e40e5853914260cac4e7809105f201b46568cab07950cae1bb80c90a6227d40bc8539142603ac20f83ad074e0eac00e824706c2039c4f182e706560db449b8069195a0f2e6fc8e4486db1bcc12383ad074e0eac9e48df9199603b4656432b81d6004c00e832b01150d863798735062e1daa195c17901d6107c1d3801d01ce278c17382631d8a030c4b682cd829e3cf2131c3a704c5072e1bb80c90a6227d40bc80eb074e0eac3b781cb0de212845f28263865a098421d41cb8ede0324075842108260e9c20c83d1034e1cd49708193065a269455a8ab920ba2f8a0c9c0eb002600740488192834f284c3b780c901d60e9c00f8013003a1da492986f31466273c048806d03260c6c0d289a50333060470f4193874e03ac20f801d01ce2ad20bcc0eb083e104c1d38013003a1d2451487050e5e009487a86f10de615240488a13139e147c065c06d1ca103262988377075a007c00983ab0f6603240658263065606640c981790a821d24382872f004a37e487a924d15e206940ea821082f305d400f8013172214ec0d38b2d02f2068a0d3c60f075a0ea431b925b1616069c46088ad0fc223d40e589cf0b0228fa0e5c7a9289227420d3c1a70f52285451a85ad0dae17420d3ca33147e1b6c1e5419383320cac1318175019603243d9853106ee0eb41d381a70bbe1ad43778b9107a2072c4e78a3f17420a743a687450b022d9c99b8837107a2c2c549884f10420db45968193134a0b344f193a906c2043416f436d874e0ea4a998b5f1671072e1d38377065614c40d383ad0bbe1bbc06586b50da2098c0ba87a90f463064522819316ce4cdc5968b0b1526186456d41a783320cac13180cb01921ecc2988377075a0e9c00f80130752068c0d29263034e1ea41b68b0b039628d21b6c7ad075a0ea493183a70a82195451381cb8472184483f41a78332098c00f8013034a068c3d981cb0662069a0e5c3ad0752098c0098199003e068c931832b147228cc2d689cf0dc606940ba80cb06ee2e4451f82390b021a8c41e8461117e0db42e841998656098c06580c90f6614c41bb83a7003e004c1e383d103962cb40cc85510f521d345d08b67161618e499f8a330c2a431a31cc3ad074e55722a8c37706561ecc06480cb078e2fc20ccc1cb06ee032c19587b301920f1c13183a7003e004c0cc86f703421544584865a8aa30ddc3d980cb065603241e38b910f522eac5d041cb874e0ddc19587b30192032c1e383d104c6065c0c88c190f5228cc32e89a48333183c1d38377065614c43d980c901960f1c1e8826302ea0eb41d58b2d054a15440cc862b18262c2c3d4874d035a2e848fd89e303960d0440f4551803e004c0d08b91074e166c32d432b84c603243d9837708260eb41d3801f00261c0c1958551004a0f44a2f86af03461bb431c8c1d0f5e2bd455b874d09e11abe1d683a7169918e631c83770f66007c13185510026517c195808315ea0e9c1e8874d019214ec012870308260eb43768ab709e118e600f82630aa2004ca2f832b019603243d98377074e2ecc57a86e70c72068c25881110cb72bbc7954639875a0e9c5a0455184c6032420f8413074e35fc927924508da1bac11c85470b363caa195c32b0f66098c1d683a7003e004c99f86e9175e177a195c263065611b4106865b01921ecc20f84130aa111b600f8013163a0692195c7b304c62ebc90b426381921ecc131832b2a1e0454236432b84c6032c06487b306ee0e9c19587a9078e1c6460743c786ee150419786388657098c06580c90f660ddc19583c70a8218e6379922d0e910cae1d3832b08772f8c4d243c786ee14c451f80cb04c603243d9843b171a0f1c01d8b0c878f0e9c1e88a3f038a53cc35781110cba3cac11c89a484c703243d9853106ee0e9c13183c710460f444168a3f139e19743a689a5111e3eec0bf86391659223e1d3811324da2c340bf8f08905b0f1c411837701961ea4603482386ee032c1e387b3019215043a487050a86098c1d683ab004a37e441187ad139e20b40bf81810b5e18e44d2482d8e92104c1d38fbb05c63c244f19425231d208e01283770e921c1439790f50da250e44e48a291366208c4c1817f0c3e2b6a411d43913660094382872f21ea1b441d383ad0752496c5138611035e208c416868f0d0e41fa416c0191236559c91f4823875a0ea492d8a270c220a7438988f311ea230c41c9453231219ac4cf82390d3d1d263a48a2f0f4628a23a4c7ad0f4a29022d7c9830f5a26221e3c0cb01921ecc1bb83c70a821b9c2d7865b0f5e4914364c9830f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c1d3801d03260d8407381990ede0cb455a87b304c22f8c0d389950f4a267a0d3c013003a13745fb4199832605e437682470e060324075841f08260eb400983ab003a37e42588c1d011613742a4419382f2032c06480eb06ee107c2098199034e2ecc1318192834f0ddc065819902f2493c5aa92170c7629143d28b2483270e9c1bb80cb03320f44210841f02f21c0c12386ed21ea1d04064830117664c9c1698192833305e438182470dda43d406580c901d614c41bb8421083e104c1d3841913f227dc3ce89ef0326133c1e892e10a9e1d3499340cb82f20324075853106ee107c20983ad074e0eac00e83a9034e06644fb80cb0dda485c8fd80e713aa064c4f7854d0a4230b476880c30c7618b44b289e913e605bc5d240cb82f203240758013003a032c0edd5390121032e29881a7033227044fb8179019203ac1bb83ad074e0eac1668adf066e47ec37589eb0a46032a0d3c1790dce1ba20ccc179019203ac20f8413074e004c00e8199034e135c2a7809103b603240758013033200740bc81a709ae0244209841f0a9e0e9c4e88a1500da394428f8a2b105a14ea0d3c1a7019203ac0bc81990026007404482cd074e076e0ed83d0859b107c209854d04c7133c2a741db81920c041d38655264d069e06480eb0332004c00e80890a62104c1d3893913a2019c17c8e451c1e0cdc9059553251214ea0ccc179019203ac1bb841f08260eb41d3801307560074376921723f6039c0c9854d249e18b431d81a7156a022c25e8199039724e450380411315069e06480eb083e104c2a6817906ee0e9c1d484d7099606645108a15140e28ac51d83c90a3e43fa0ccc7ab185a28644ff83c9144d064e0bc80c901d6004c00e84dd099e022c3f0417986ee098c0e5817917562e420bcc1cb0192066416689e305ce098c00e80eb083e039c1bb83a702f2069c8c9896d018633245a581db0de6064a166c1cb04c60cac166843b048e0db63798b4a8657072c1bb8b911756098a0e5c263003a0324075841f0332039c0e5853106ee0eb41d383a913ea275437d8243065627dc56783d116ce1b4c3a2874b0f4e2c2c4f7855112ca2e5c1b3816f0ad619ac34089ed0f262cc435a81af0bbe27c45a485ad0be2440488e88c5094a2362195c53113ea098c0e5802516961bbc37989f10cb6187c3088b64859b03240758013003a0b3438c4263803a0324075841f0332039c2988377074e098c4fa89f90f3627dc195836d0bb22ad21b6c53104c60cac4e089f506ee27e43cd89f70e9203240758013003a14e4048858a86570ddc298826313ea27e43cd89f7059a207a131c3770a621d240e580191046098c19585970d461ffc34c432b8656176421d432b803a0324075841f0332039c1d382cd1569098e1bb88230a621d2400e80c901d6107c0cc80e7074e278c1738025034e076c0c982631569064e07583a70756064c3788be50941076e06480eb075a0e9c00983ab003a0cac29c8df9139e0244509806d1959069e06480eb074e004c00e876f065614e44e78091142601b47224199819203ac2988377074e004c00e81db0e920664411873506c2529c048843b1426273c03682f9034e0db4722419986ee14c40ed8749019203ac1d38013003a27d44fc879b13ee1cd41b094a7138202444f586d90b1601b43b7925305c20c6c23d89f1033226523a4c7492649076e2988377075a0eac8fd920b03b61ea45c889f5172627da3d4c0c901d6107c20983a7002600741b086f1012215243b78ab52aa602020edc0c901d620b45d841cb819203ac29883770396076c4fa89f70f361e9c4fc89ef105a2ec406480eb0a62076c1bb81cb13ee27d43d389ef0f3627e441683a707a21d2c3a2874d083e104c2a88965172e1a2444787a90a9d223e1d3907a8f53032407585310396076c4fb837713ea1e6c4fc83a707a21d343a2874b0f4e27bc416855112ca2e5c33d89f3075205bc4f684cd0f522bfc1e48c2c8f53124c3f0455193aa030c091885710162a0a132c4d11251076e06480eb06ee072c5c88823105a2fa406480eb06ee072c5c88823105a14c43f082650aa20ce4130825b0f52529441e822f03b62f0241ec0190832014a3d4c689041d154606480eb06ee072c5c88823105a006420c8b3d074e20f43d489e30aa225b241ec3a713ca15444b74265875a0eac8c7826523f520b620f801d01ce2fb4071482397421ea43d18a448397183c06480eb06ee107c1d3801d0396196c12386f306c2039c5a582cd103e2f9c3a4481f8a620ddc12386f3169627e43d089ef003a0324075841f06c2039c3f0c3a717cd0b361b080c90a620ddc1d382cd0ede0cb413087b317c61e8c4ca42cd848e1bcc5a5801d01d6107c07383a700261f844fc89d50f4227bc29c808b059a0cb41308be313290b364f783a7059a3aac00c8419029e0132166c3a71d8a030c16689648fc3091c3798b4b003a03ac20f80e7074e004c3d1874913ce14e4173808b0f66154416689708f67091c3798b4b074e0cb41308be31351196e06480eb0026007432d87198122124c2ec46e98e0a1cbc32ec02521e9176606480eb0026007404886f10a620ddc3b48be50e5e1d242ec89ee8cb7032429883a7075610ec4e082a30db2162c3b782e1289223d441c883517ae27aa2c5c3770a62032401283a70b1627e43d089ef0a72) (ReplayFast.packedGroup 6 0x27dc1bb82e70eea2f6421082b7047a07740ba838d02a205644b78bdb12710a36210841905020a34232823d03660e6c34185a50d411196140801f0032070c0c5830888770b9c51f83770eea2f6406483ad074e0ea492d843b131618ac01f8b5f140d10ee1d683a924b6262c4e8801f002628d40d183b10c3e05fc503862f01610bf601f8b3485cf0b9c17e84df09b218ec2698939098e28ac90b8a15144227442ab809900d60a843f188e885fb1abc1738a350192281c1d8843b142a18f426b81ca85cf1abc01282e70eea0ddc3ce82fd144a133c2df84dd0d5e272c26c8a01099e004c00e8933011e119431e8041130911962678a0f126601ac50080c90752130c50d804116ba0f241f48e5e85fb1c9c1bb879d0dfa032420f8413074e004c00e86db05fa137c26c863b09a624c42639217141a151c50c89c9011e119403584a51cda1d2c73a42fd86ee1e7417385390b5a14ec50684d70dd624c417e8041130514ee01282e70eea133c2df84dd099e271429d8175030205fc4cc897f04762f7229dc4cf0986282c009801d011e1abc1d6801f075214ec4bf823d0c7a496c5088613079202c472f81a5019625340ab95048b5b27fc26789fa8a731c9c1bb879d004a0b9c15d87750dfa032423983b113fe14e4307862d0c7a280c4be85bf138616b426189fc8b5b05fc14f81ad01920ec436d872708ca170c2d645bf8e06108420f8013003a137437690f50e820d541858469011612c22d6c5ad0dfa232435886c70482090c4d689c313ae08d418595fc8a7303241d884730db60e9c009801d09ba485c261892b1386023c4fe824100d61194252853911321ac452c85c11ce914e63fe8268894b09042e485bf290a095a173c775032603241bb82e7099e27ac1a2c6af09b227c4137c3b113d1064e064837706d2064c3ba879f05ce208c26c84cf0d5e281c50a83b11469064e1b48377032629141378a3f094a28d41a2860f0c222d9c5854345832629141bb826f06d228fc15484a5146a1b541a28539118623cc3894345832629141bb826f17220da451f82a9094a28d43048aff0982288423086d50df652949ed896f13ca0d14121809b10860ddc1d683a9035215443068b2d161618fc0d786a104662cc2304ca3f01920ddc30e83b1142a297c47988ff1186479c29c94a512de4f6c4f2860909722882304c6fb0136539c2ecc377075a0ea40d4860d161606bc1e48b31095a154ca9145398cd61a0433d8b31161606bc2f844a586ee0da41378193148a2e4451f82a9094a14e4596803f15fd162e3158b668aa306b40d58b0b17a22cc229cc377075a0ea492d8b0b0a7206bc60b8b308a7328fc1bb8aff075a0ea492d8b0b0aa2162c29c8a148b17185c36b871311e6230c8f384c514420f242fa84ab0cd630422a8ca3f06ee2bfc1d683a924b62c2c30b86fb127214e450a866911fe139c1d4856702de482c4b78a7113c914e631b83ad074e4752252c26f06ee2e441d383a90c6a2d7a137c6af032628d406484a50c7a18ec4c58a07076209bc50a44a5832629141668a3b0dfe485c4e88241053a10ec50384d3142a121c92284c709be1ad4510893917d602644dd9215068606bc902448793a228d400f80131316068c243443ba42e28d4064801f00260f841d88a150dd649140d18bde859b18b45b3426f89ae2bca0d3c6eb04de485a0c9c3770f560b340d3843b176e4cdc35a9245032509be15a808504da2ebc137443b834e0b3406484cf0d5e13645e8853109860d943409337294a1e5435a87250e76154c26e9245094a10ec1a2855112fe28444968a0b0a7227622a8c3b1130a28c44998a1b13be14e615281ad01320f241218a88894b25f44fd8a01125627f44eb8a03054a06b436e80990e02119412183412981069e16680c9107a12942678539034e136423dc6af0a61069e06484c317da52940d3872509ba1364357866b08f625f44fd8a0113fa275c33d86dd08ca090c5648a0288f715441d8847b130915464bf853b808224b229cc0c92496136429881a70d6a4912298ca09146e0ec450b44a586ee1eac06483ad07522edc4d9816f0686286438084a52496493c31e927b24b628944e486eb144e090414e8a0d035e0ec44ff84df126202648d544a586ee2edc0c9c983032612943578a24832718ec4ff819309ae010449844a58b7a260c00f8013242e2d9c0d189c9090e289a23dc041126510ee4b583b112cd0d86195867b0d022c2c0d78b30865706a41bb83ad0752183458581af035a2cc4596836518290b361bb8b911756208a04ec367029e02720d3c36721f5066604c8312832703245068633076228920bcc3a707561be425040cb94f62714033892c81930ddc1d38531019203ac0bc80cb032606640d382cd05ce0f441958a450e96394426783ca865705e41bb81a706561abc06481930f3e0d1c4e88a35053a0be41b0893900ce1f74aa5436182f20ddc06581a70a621374173432b819203ac0bc81a703320b340c9853106ee0e9c4fb89c107a21d2c728806700da24a426b89ea85cf2edc4fc89f70f3a27ba0d3c1a702f21c0c1d683ab0c1205e43738199019203ac20f83a7003a1dac39a80e704c7192472280f31c01069e0bc86e703320324075842108260e9c20c876f0ed24b8455a4199832605e406480eb002600740ed419382f20324075853106ee)) (q (ReplayFast.packedGroup 6 0x6c4498823b02a608764cf804512a106c60ab8159123a08ec0a7c045124104961bb81010f4e048c061823b047a04940ab803b12e6011449f41258076260a061c1230326006406187ff172d030e0c9810106ee1e9c4f780c3125204944ea8243055a03844fc81230df6259404b834b029e0cac1a582432942214c01d897b047208cc4ca82f323de2cc20a7c66b0d0219ec598821d161504960708193036227e2061c37702021e9c0c989ef01c227e40a78155105a2ec4061412386ee04043d380e1032604944fc89ef024606c62c8920a82470ddc08087a7032604944f780e113f21bec1d489d50486048c5cb816f029e1a0433d89ed12522cc45858099055a0d240d7884d11fe06c2091c193024a27541bb81010f4e27bc4b280c302aa24a4156837703261bec09188f3036306c401e8afe83630ab41bb87a713de1b4c2308aa68247025c1a5824301c2064c4fc837724120cac340867b166229dc58540c3803a107c074819312ca275439483770f4e27bc4a48acf0246030c429885710162a0c29189eb04ca0d2c12180e1032627e41bb8361294104961bb81010f4e006420c8125031625440a8c149009904961bb81010f4e038420f801d01d60494173815117b2272418381b101c605ea0a8c151053d0b9e1aa82af06160e5214fc0eb003a107c0718355053e0b7c39d804513510a7e1aa9232824b0ddc08087a7024a062c4ee4125853e0bd4070837705ce2f640a8815912e2049449d42e785ea0ddc08087a7003210641ad8a6d0316272402681b185460ea40a6816f126206c450c429f85ea0ddc08087a7008a267c0a8815912ba2484092c34b018617ec04b8124820303840c989f514820d6c08082af053e29b41ca89a5064201144ab429f832627d414f819305ce27d2080c19313ea040414f82e78876255a14fc153126e08f4094c03b131104060c989f501c229041ad810105c2490c1ca8989057200ec49b4101832627d44e7818b0dbe04a40808937054229f4129806702ea255c02a8325039747b44d241019452064c4fa80e11482107c209801d029a054c4b680e312ae1534290817b13c60d2c0618a8500ca04020bdc35b246904a60c989f501c229041ad841f003a20dc4278129126e05340a9896d01c6255c2fd923513c504a60708a41075204a404b809912da05bc50f41299072064c4fa80e11482273c1508241075a0ea401d803d1312281415b924324b618fc51c81e30dfe06a40d987d913720c4c1a48957061e278a070c19306ee1dd41738bd903961e6c4fa812903160ddc3cd829f02f6038214fc23d131200ec49b803f09b628120bdc355139e007c009801d07320e6c186830f056e0ae44d289571312067449b808902f6019c70e40e186ee1e6c4e787270dfa107c1d6801d0752278c1a6831f07321194192895701ce03844c482b724b62c9c184839b147226e41ac866d12da030c76040e195960bbc14f8357137206ac070839b06b22c644b640e1848209fc15c893700ce54c441b80e108fe48221abc29f05de09041ab8bd1061228e415c81ad126e019ca988837109e4824091847f813225b450f8569028911961bb879b13c60c7c56589cf05de0d3436f82410e4e1bf41d583a9134a11fc4dc835717a20c2451c828105360adc15c84650452262449b88370cd606b493e87812412154c04c84b7143d11fe1bb879b134a278c18f83ad0752079c23f925b164e28e43368f2488ff26944e7801f002626240ce8f9488cb0a6c15b825302f6262218fc9cf003e004c11d8235047a26940ce89b9131205ec0f38f0282530b9c0c9837703961e6c4fa8775004a2f6400f801302520c842349277059608ec11e86f7134a0684551412982520ddc3cd895708ca0c7c17e446592ae0e6421dc23b05fb01144d2428d855e0d54185839682530ddc3cd841f003a05440ac815712da038c49b8957012e04a44f1835506162dc2094c72705ea048c061812910ae157c4058a1f1506148c25c8a1283970ddc173877517b2064c20f8413002600744fb8a3f051a0bf450a81cb09b624e4156843b02a2055c4b780e30a9e2564045809700d22d4405782e106161fdc4f2884f0e5a048a21dc19313ee0a34157839386122e2a0e5c2fd142a064c4fb828d055e0ddc1738775004a2f6406483ad074e006400e8b35076228d437b82cb08d2072c0ac8063072e0a5c2f2830b08fd072e009801d0116545c0e542fd8eea0ddc1738bd9099a2cd4268803d12710b2e210841f05220d54165428d85ce28fc0c989f706ee1dd45ec83ad0752274415186d905fa0adc11e925b14760a3430786370c7e28d459a8a5f11e623d446188390d8e26ec1ab8c2904620e4c1708157127209540338958851b0b9c51f83770eea0eb41d482fd24b628ec5ec828d142a133459a8617032627dc11e82b713a21b641518241087606a40f142fd851a285417383770eea2f6426682fd131510ee37e84d109721c4c49c8a2111e602641e488c324121de42fa428d85ce27441bb877517b210ec14684651316121c31a82fc890f262c51f82a30db2183c38988f5107228d4320817f09b6095c49c446586ee0b9c3ba80c90c6e18fc51a83b116690a3621d89d1032627dc1bb82e70eea2f64243828d08c9121e21d8a3b05ce28fc1d3898b090e18640d684a502ea0e72252c9d10db230844c544658326) (q (ReplayFast.packedGroup 6 0xd3c3cc954511f620847cb817d045e269a1a7c193046a27da1a6c423083909be10495ee81fb03f4137434586ca4d2a195c7bb17550c9608985a086431b5c52c431f885e1ee2189c6e510690c3e15a8466861b0e8c1d9430b885e4c02182c6f918390bd617f830484cb13fc13240838662020a179c445177d0b9e0d987da859b10dc44642cb8f8e427a163c4351add0a7e37387c0851b0d6cb0240758e8601d205bc0b72c3d03de8d180f6850f10a4a37427b886223aa0ebc03103ad08ae100822a84df10bca3d4265886e481a118c2092c0d04a61d195ea824702e4aff409380ea024a080c98b019700fc5034093874e0ea4344868f033e2d6a03ac37700ea024c065810117b21c1401281290572048c9414129812601d41bb80cb02022f6455982310f4e04a449b4231930600ec49841db88c2069a0d8c05f0191040608084610126069e0648b6d00bd048e00c841905720b1a080c0cb012601d407080c906ee10841d683a9004a040415b823d1566496c118839b14822cd451e89bd06b20d5416586fb0da6185c0d7897113ce048c29886f913a60a8c66381a6824708f415b8637071904065d581b10196024c03a80e106ee290459a898d0da60aac311810113a6048c4de823506120e6415c82e112761c4c91388f5135220e41928a7d00ce256a091c0e103620ddc0658b35131a04044e98a410c460aac369809300ea06ac09182b903b60e6c1cb823b05c20dc44d441db85561bec1ac835512e2279c2628a23101e026ca7388fe82030384012809300ea108420f828d0dee1d0487a829700c604020d8c0cb01c203241bb8bab0a622cd44c68041034f134449d4199807a247a0bdc03b007e24aa0aacbc9130a25dc0c0897282472634080c0411275032e04982bb00ea0e4a04ec1ab035a26da049c19301920274357815113e224a404983b113d61bac92280ca8127064c04e810113de0544049841f082627a426985470245040604e81930fea064c26789eb01920ec44f8924b179e25ea061c4cf13d60d14064409d8326024c4e086df048203844fc837707560ea44fa87a7054627bc061920b13aa0bbc04e89ed02de12dc262896509720a3c49489eb0f2a319c9378681161620dc53b8b30813b0ddc0c9807501c227e404989c10dbe27d415187a713de030c90589d505de040457f872902aa05ec5cb809d0d0219ec0608b3116160d2430b837d250105ee0aa819313ea0ddc03a80e113f2024c4e086df05461e9c4f780c324162754177810115fe03244b284d113d60ec44f8858b16160f2430b84ab11361c4a0aac377032601d407089f90126270436f89f505461e9c4f780c324162754177810115fe049601e89288203118426085a913da144c26d84cd125227ac035926f14b2225c41f40c383260ddc4fa87a713de024c4e082a30dbe090407089f90aa6159c2b589ed12ca026c08089d50e520bbc0618929024a2bfc0bd88e902a905ee0c989f50546227441c926f02ab13344f54125832627d412082a30202275404d86fb06ee049445188a129ce23f42a894490c1e185c5b24125832627d404d86fb01c227e406484ad07920f8c4f98cc70cf61762080c09b032627d437d837701c227e41d683ab0e7647ec9ed93370cd619ec5988b0b069e06bc423827b118e2284a2988e913e21bd44f540c3832603844fc837713ea1e9c4f7856713da15ac4b2809b0aa6024c4e082a30df6090426889eb11d246a444e88a30c1e16dca738b670bd62c2a049c19301c227e404989f506ee1e9c5d589ee8127064c90b863b13d2064c0a8924f019624a203ac193083e104c0618075012627bc0a88929024a15340919217249e18ec0804125832601d406186af13e203240929217034e18ec13789ea824b064c0618075012627bc0a881250245054635789f10192135c4f583b109be27a2091c9c10d5e27c40648013003a24a409189eb011e14741d8806b13d218ec2638e6d13da172455841238dd6134c0914125832601d40618093083e104c2a384d70dd6134c4948123a48a04064f480cb808225ea049c19300ea030c04981551252136401e89e8812701d40c980c3099e27ac064841f082625242a7852309ba25244f58013003a0ea4494808b00d2397426c881080eb062c06180e1083e0eac20c83a900ea0a3c143835b06b20d541658379145e279c4b885750dda12dc4e98a2305de4ee203ac0250126030c15d83950026007403a832514da076c19280c30b5602ac17080930d5e0aec20983ad003e004c20c83a9041e068c31e925b248a1a8c34d86b503c606cc589827708c6154c26f84c7019627244a8893103322862065c1010a42032c71d4101923a25144a6894f00d64aa2055c41f0826044c2a64075803210640a880e10186024c35780ab0e06108420f801f00260cec90b86ed249e18ec87a81a10e8247b403a8c0512e502ae00e82e708da47b44d485d102f5024e012838506f6030c15d870301c2107c209801f0026006400e86af047608d411e81a10126048c0808149024a0b349d481c301d20a6405584bd011e151c08e4101883e104c009801d0a9a4e3c08093a9024b2a8c4d44101883e007407381008247030c3578385003e08ec11e8093002606840a681530186107c2098013003a038c0ae854d09ae0244080caa316a22502061c37702021e9c09180c3024a) (ReplayFast.packedGroup 6 0xdc4174816f144202d40708a3f075a0ea492d8a3b01260264055819313ee1e640bc89bb0d0202640bc8b83137505e615686ff035e2a542f388610d5223dc17f40ab816a0cac05a924305c22acc04d837105d205bc51080e1147e0ab404c80ad075a0ea492d8a3b0126107c20c84e5015606442b8814912b229cc4e8923702f106463de82ad01321bfc1d383ab04ee52ac90586b50d02279425089bb04860d2403281af240a3cea070c4d309be1edc50a89390326493c2f0924313a21ad4170806b04ee154c95440b5813605bc51082e906e200941d683ab148a03843cc819113ee0d1c0d48a3f0e06136426984df0e2e28ac50a89390d9e155c04c872511d202d43be41a9948a03841d383a90e162d7c3e8419181362914070816f14420ba41d683a924b628ec1b88093083e106415b87cf0f9628ac2b78a3f0aae064449c8b6305ce1a2c4dd866d215d06462ab80e10f32026415681e3035206cc2c189bb116a19b4356416f81360ba42638a3f0976285436b84c1099224e41b880930752077c0ba819113a201ac2b680e3012e1e645ec816f12dd0646049837103be026c17484c7147e0eb41d4925b1476065c0c88a35134e1844805820121650ba604d8a0707520dc420983a708320ba4231819e85d3026c50383a906e20e9c0cf83ad0752496c2d185a50b1a03840c98b272956291204dc07506fa168c04d426d85060dfa04dc09b06fa01d4345837101260e9c1d48f351e5a3cdc79c8fc11e55038e15194b9298d026e209837d0832118c03a868b06e20eb41d4925b0126107c17482bd09be0b9c1c6870d03be05d4ae984c909aa02e407187d101360b84177826d147228a417dc833142509b61369437093e051c4af42ef838a0ea45b289ef106627aa04dc41f0832007404d814705de25245a880e728fe4dda177c26d12ae0c0402a426d80ea1e64154871111fa23fc45c8865152a01d43cc89b3135e250c29185848137107c20c857126ee1e5c35a826d05de026c4f68a1f05f6271a177c96512be25b4177849e813701d43cc809b076615642c18353116e284c4f588f705521c421d9c9ef1452272417dc2fb286d0d4e03a879911d2227444f8839116e160c4f785811391038e03a8799083e00743de8389029a054c0718b5112b6253449e8353129d029e1d583a9014e12da1c9c211143a287c4cd8a1b0c2249ca098c41f083204c42ba437f8526078a174c07506fa0ba41bf868b01264e745c5438d875a0e9c36886d30db6177c51943559482155c51442ff855a1c42174c0192836024c1be80750d160e343e8816306aa0ecc1b883ad0752496c1d3937728621ad439285df07260ba41e482ff0da61b6c51943c9855a0a9c4fa42ff85d202640b18355190201d43cc82ff0e2228e44fa89e31372090c0d785e685ff02640b1835500ea1e6404983a7075623d447e88bd0fbe22e4057806509ca128428980ab0b0a1d5c10889ef05fe267a174c929126e249c49182e9093d0ece03a8799125e287c4f682a70da61c4447f8865152a26c41c9c1b306890e3603a8371004a024c210841f075a0eac38187b7071a058c0b2835f01ae0b7c15f81e305260e4a1bec37107520e9c1fe837c8727006420c83931aa90df61b8809306fa19ac34e437d86fa0f240498371162227a41a380750f3250fc48a883903be0ecc0ba82b116890f260498371056e0ece00c841903c60e4e0d9804e871b1c5c2f1437d86e2024c00c8419009e06cc1be8345074e0ea40cf8a0886fb2d8c1b8c63f06fa0adc1c6809306e21a140d8437186e20e4a1cbc019083245c21c9c37d056e024c00c807501c22914941835b0f2a4e749a2438d8126104c348868700ea0384522928306b644ac3ca437d83260dc6342809300321064027917127390d86918837286ab064c1d583a906a90d5e02f907886ab029c25b858f2b81024e049835188320064ac54193832601d44fb409d80ea03845224093812601d4349809c85df258c1778960869f00ec499409d812601d404e8697031b0e9c1d4819f1651027657783a7013a05d41ce809300ea1a5c0bec3a70752067c1fe8a0102fa265a04ec18d013a18e45779574813b0d3c1d483ad012601d43468605031a1e6400f8013034208bc04e8351146228cc369835486a30ea41d6809300ea1a34302818d003e004c0d0822f013a0d3c34b83a70db604040cf83fd184228121a7c3a9075a024c03a868d0c0a1a5c209818d083e007c00987c90f961edc35781a303420ad4376820d045e09b455d834f0202453c5ca915e869f01d43cc89f1146e28c44da82a506a22a54336927e831b024c03a83ad074e0ea405881010d1a1a5c302839d1462186c1fe8a008203185431083ad074e0ea434686970c0a2caa049c093147e262c08084df14f1024e4c5818d01260d3c4dd81ab0f320eb41d383a90d1a1a4c43d85df073a28ec368817506ab1864794434f812606341d3801f002608bc3498639033a0e72049c19313ee08d4049409582ea3032049c19313ee0384522835b0e0a06344c582ab0df60eb41d3801f003226ec04981ab27b61e444f286b504860d242f2823b0b1605d4aba81c3147605b430c8095103a3e5a0c6c34f137606340c989f70476262c51a861f0daa216c4d3418d93160e9c1d4803f140e1a5c0c6434f93160d3c0d68bd114750d3e51a898b0c3e)))) (q (q (ReplayFast.packedGroup 6 0x1144cc41578f8a0e620a7c7c500e901fe03f81498de2032e1d383ab0a861282031c01900c601d420c8aaf009d018e03180cb08e601d420f8013003a042c6ff80910292053c0ab87fb1b0238320abc7c5019211dc4a2806b123a0ae418489430ede071400f801306220c9c4a3819d035625040f38f9e829f052403a87c5002611cc00e810b0122018c6ff8413019610640a7815708c605641708311064e06b431d829e82af01d43e281a6829f053c7064149829201d43e2801308e60074085809100c637fc06581c5003e0564193838502ad05663b7807482af06740d58e1c829f071420f801f00260074188832701ce06740d58dfa829301d43e280c908ee01d43e2847300c6042c6ff80cb0ede071400f8013064e0e140ce81ab1f61042e03a87c500ea0ca400c841902160bc41cc410b82920662031c47300ea107c009801d0f8e018c19481570a82064408d93330215018e2398075002600740a7923b02ee022c1478062829f004c065847300ea007404881e302b2053c3e392210b361dba0acc0750f8e056493041e3802611cc00e809100ea1f1c06581c5083e007c1708311064e039c0ce81ab029e13740ac81ad0ff619240e1c3ad0756328c6528df8835b032c03a81ab029e0ae40e28945128e25044ab83092a5e250c10d88370692079c4178218829f053c01d891c829f00ec0a741ab838a007c009819d075a0e9c0c9d64302a9064603a832902ae150408f4177a4761f1c009801d08d22f840ac808a829b05d41d683a7139e05fcb218a32819706440658799019201d411e8d7f029a05dc0d68a330762281431f869a82ef01d46bf83ad0752496c5a18329064e0bf44ab414d80ea06446bf823d075a0ea492d802501961e64239801903262d2c0d58b43164e2c4c1bc81b302ee506c0c580a7029a13920d5c0cb032208f43cc81ab035b18dc34d41ab819606440c9879908e601d40d58323035906ae0128075169635fc11e82b70f32107c00f80130756106400e83a9072a070c1478359042206940319229011649dc2ba92b6832701d411e8799003e004c35986ef0de6064c0d581ad0386076e10881a4838708f43cc82b7249106b611e80c900ea007c0098327034a1a6c8f6863f13420ec44cb41ab875a0ea492d8025056e10645a18b2716260de40d99372832701d437986ef1afe08f41d683a924b6007c009828d248650e433582e106520c9c0d291ed134626444c7894113422cfc15181af062633dc2f8419180ea0eb41d58191131a1c14397828d004a19ec0c986cf130e230c37786e70de623cc4c2898912ee1844a2441938cd61cbc38283ad07560094a1c867b0d9e25d44c386ef0dce06bc4c294531311064603a80cb0322260c3cc8193031a032403a83a708c225f41d88597243e26120c9c0cb0f3201d40c8898303b6183c065879901c226240648075075a0e9c4be83b1130a1bbc16585e5127e05d40c9819906b22f844bb957512020bb494989788333006420c804c832705640cc40e181921abc26c80e1130906463cc80c90f422624357829f130a18ec070c3b112f9032e03a87c506ed027651986191461026e01f89e881270e9c1d483fd170901d604d809300ea027412180e0813b06b403a819102ea024c1d683a707521a44345839d0c0a027451880cb039242cc85a803f040e2352065c3a7165e41fa04ec09511c60f4204ac5c90b9a42ca03ac19102ea026c04983a700ea064c04e898b012a0d6c4d38a6d13a205fc51a911f0195064604d819100ea02744c581ab0c1e2d9c51d86150c3228d43578a3e8357026c0c880751316024c0d5809d0326026c049841303861a1c1fd94bb2955070e0c9809d06b61c1403a898b004a007c00c869b16ce00ec34081c31272508c5f741ab813a01d4351803f0d3e281c34086350c7626ec51a8a3f0daa2b6a0c8c0930322090c04d80e18356262c3cc83ad074e0e7c1d486910d1642cc846907f216a10ac1f284410c8a25f4230898303c611cc26a84d323aa4f8c070898910d2245c28a88488487026c04984130832183c0c6868b0486168c231424387520eb43078605130e06341d3846103c6134c8ea89890c2226120f1c98307520eb430289871316107c2098547106625fa0c8c093075a0ea40c8860f035a1a2c30281e308c2090c35784df09a6095c13bc03b1269095e209841f0a8e183c1d486152c32283c51a851d1449090e1d483ad0c1e181420f8413074e090c30a8619147e28cc51491d51426151c41942438c1e0eb41d38a391476289c15586d30c3e16c451888f50c72475441c89cd142253ac12b8253060e1604032893505c2255497f89f283c70ea41d6860f0d161814209841908c61f2459c8a030c4628e20c8c191035b024c0d5c05f01262cda0d4c0a709c906463cc8093075a0e9c1d486910d1642cc846907f0c0a42d432283e50076064451d8935140631440d584df16a628e20c8c0930d2200ec3458799082610640d681910f9e1f2c23181a9147e0aac0f141918b4606b4049869100761a2c3cc84130832118c0c881a913ee28fc15281e394c61c520d4c1ad083e104c1d48b53126e28a4ae984d505f506463cc87b709be24ec2ae892882f328a456d89b282df1b6407140e1869e261205ac03b02fe2492055c9912446269204dc0190832026c17480ab12720b9c02740ab8136) (q (ReplayFast.packedGroup 6 0x1d40cc8a24834f1abc6bf801f00264cfc3b741999e0a05fc4e4832f2a1d05de0318749083e104c20c857d1e5e3ccc98b8462823701d46bf806301cf05445e5897a81c70ddc0718075004a039a071c37701c601d43df819904222692053c0a7143d038e045807501c60ddc01280e70332046c108899e8237019c04580e3004a01d45a58177075a0eac0cc82110236264c39a8ce70d9d046e4d48347023e019408d80c1055201d420f82c50e5a55c40d38851288e2b8c5bc80851242266463794a9013223cc4cd927d014e154c3be41a7855224540d389e7068e1df42a98557014e276a0d3c85f06820dca0bbc37700c605dc0cc82111329066602a82091e6d05de03a80e7875a0eac673875c81c71c2c0cc408b80ea1b9c045806306ee1d24048c07500321064a1c804e8117019c04580750ec61bcc377801f0026038c0d28fb71321022e1d38f2b00ea1d8c08f86f30dce1bbc00f8013012228cc04580e3034a3c12071c7630421024603280750ec61e6437786d100c6531c07182a311ea05d441c821504aa022c4d082f713e1022e0ba8f110d223cba033c06300ea0e9c009801d00ce0594045879901221b4437887630dde1b9c37993991c1a24744a6895312ae25140358e0f1c321734071409182ee018c0338165004a01d45a5808b0f32107c1d683ab003a02444a4891d12b606443ae86cf0ee21c94073894703ca069c0d585532a32246445c85828357006420c80a70099069e153895b083e0e9c20c856f129e02642ab854b1e8a3d5401e87551ef1064620f84190e124af467d8557129d0246045806300ce0594012807519ce0eb41d5875d012105de045806300ce05940128075075a0eac4a88191160202460bb86ce8117018c0338165004a01d420f83ad075600741bb818b0116254404886cf0e6a039c0abd28d03c902464a8806302ca01d4009801d0de21b9c3799399034e0b84706408b86ee018c033816500ea004c00e81570356022c04886e70de606b2048c7a500c6062c012807503322d2c0db895b142e0f2c04841b78842104c1d683ab0832091c2588b4b0d9e4b843fd895a83570ddc031806702ca01d420984190de206dc0cc415786ee018c033816500ea104c1d380130756106400e815703561284044824716961d240dbc4d30363118c79741ab92522524009801d011627ac28f80691c25055e031894900ea004c00e86f10de64e6452589eb0123147c709406780c601d4009801d00ce0b840ab86f10ec61b9c37983770122069c0d6894913d606ac4e041ad8026007404887ad1426255c4e781ab8a3e01b471d41a780c61d2403a89ef12a2283451489c905520c4c41c943910be21044d9415780ce104c20c815703220ddc064819909be118c02f419180c627bc1708075075a0e9c1d58799004a1d745a587070e0628bc5138a29068e0aa41b7886111ee056451285df0c1e1c520acc6d50c221c3a0abc06700c601d420f83ad075610641d48159032200943ae8b4b0e121c1c95e8157021627cc348868b1b5237642f68dde8323018c03a83770322018c0a8415980ea104c20c815906ee03243d2819909ae137c2318d53169611ea0ccc06300ea0646374874883171c0c382874882b3019c03a83ad074e0eac012875d0e0e0a1414a870302ae1a442ef815923a61c0c3838cc51ab6359c07a8ad082b30b8420f801f002600740738317063606948f681dd1322269458a81551201055e1d381ac829f018c03a894912a2255c4a2894f0f5a531c0a7837680cf019c00e8075083e3a6a033c06300ea104c20c8067265625244a88f2f08c6132426a84df129e25344ab87ad05520ddca54814f8f6223f44ad88b90aae160a033ccdf00cd042e4f6855713f1019e03a806302c24e5c4a38063129201d402a82e3017202f43bd894480c70e5c5b6810b00ea107c1d683ab003a019c188832701ce018c0a7839b050a09f40f181911bf21fec4a0406380ce06ac1c480c900ea0c9c1918b6d0026042c03183ad074e0eac00e808902b21bc4250815723da179456a89a10386173465e8cbb1bf1055e03a80630216004c1918327003e056437883a7075a06940ce86370bbd019e5b6807500ce1f1c0c5839880cf2db403a815716da018c03a8067141a066450b81a7071e0aec1bb87a11425066608580671bfe01d43da876e80cf2db403a86f100ce1ed45a5827d0729019e0cc807503ce48ec4e983a707561bc40d5893b0542042c4ad806702ba12842098019083204b4a0d8d45014e06c44f38a2308c60bb4954809909a629cc1aa4199833206dc0f3c07516da042c0d381e38026007499c41b78aa6042c1d383ab00ea1bc40d5815d014e128491d8b6d0826004c1d6801f0032106402781b108c60fec3e28bd109a6472c8ea821103460e4c8f68557133d06c603a86f116da06c46a983ad074e0eac3ad86cf035b017c6a5419980ea1bc45b683a7075600640cc84a1283606b41d683ab1abe354c367875b036106b67a28b6d082601d420c84630f8a134c1bb87470422267c3d089a48357006420c81b683332db403a81990572069e3e283948333019403a8b6d0026042c20f8419003a02240ae830f033215bc0d38493083e007474d867c834f25444ab891d0952253a0ccc0192836029a0c8c32706460adcaba91ec82ef107c00e87350eb6039c9954159929a) (ReplayFast.packedGroup 6 0xb84012807f0a921bc45a586cf0e921cd41828ac3013a084203fc01900c6007403a806705c21e6400f801300fe021404483c70e921cbc92681da8113006403a8413003e004c20c8d7f0d5e068c2589217022218ec0d8408580fe0eb400c8063003a062c03a8067004a0b843cc83ab042a02240bb8ae90dce1ebc3678af70e6a0bdc4c9407f8032018c00e807500ce0b843cc807f011202743a4809f0472021457493a90f5a277204fc0752872018c677409d875a018c00e818b00ea019c01282e107561b9c3d786cf15ee1cd41718479013d0226a8783c680ff018c00e8075004a1e6400f801306a22bc45a5874915de517a033c01d0f320324031818b003201d41d683ab075200946fc88dd00aa019c79f83c504ce3d1a033c8dd0f32057c064401d803201d41d683a707560ddc3b287610eb6022c0128b4b0d9e00742a1808900ce23744678d7880cf107c20c92bd0e061c242898067013a0be403f849301f232da04ec957128a256c4a782a90db2155c0b94089883e106495e870919f633a4033807f05f206444ad407f93a6155c4e3406793920be44a8401d803237fc1bb8089011601d420f84190e120a5c14887030e0a4af400e89c9141a28bc50c8a29053a531c2f988f312d2213c554814713ba051417182ce803b0ddc044808b0032144c03a801d0552189c03f401d883e106495e87050e060a44384801d1482287c03385571552116ca418cfa811302740449490813b01d400c875b0ec21972044c0630116006403a875b0eca0eb4009801d0a8602240b2802509221c243818ca119d203e40a7408b80ea00643ad87610eca0eb41d582470d9e0a143bd808b09265242045c41f08262de49204067939e278c14e8a4105c631a442e927d2a3254542a98355014e25b200cc06700ea0eb41d4808b0156006436886ef0dce1bcc05a83770d1a1a4c04e40b5838a018c03a87990e9250e411f876f05c20c6c05a82a50f5a302c4e7814d241902d64fa89f11cee270200cc0ab01160094033806300ea2d2c06583770e921abc00c863b01c61e9405a40e3807e282205ac075004a018c03380ab01960ddc0458b4b0e921abc00c863b02a205ea00cc06306ee038c3a481c500ea007c0098019003a0ea490b925703460a041608a43020202d405841018c2a09da071c9f10f4a28da065c075075a0e9c1d4868d0d261efc2ef809d8c0a032c080809c81971a4c34b81c5003e004c57781a102fa02c2055c02500ce018c03a80ab16960d444bd86c9019502ae033806300ea0eb400f801307521bbc37386f3015627d44f8897b138208e492d8995034a27cc0c08b49120202c417086930edd02ae03a86e700ce02ac2d780cb86ee1a5c349818c81570d44033408b80c627bc03380750196272404f86d10dde1b9c512808b130605fc055408b847208cc4cf89b30686022a055ca290c3e388c0bc822f133d027e03189ef053a009403a83ad07562d2c5178347013e1b3c39a89dd05c60dac430883b01560ddc3a48d7f0d5e260c512817f1541032e03a86f300c627bc03380ab0ede0cbc196821c815700945a58a2f068e0eb41d383a90f321a3434987bf0bbe18145148a25034e289a04fc9ef075a0e9c38387030316289c514837705521a4c1b985df10c2289447b815881170a741d683a705ee0dac430883b2312094c51281752c8502164e782f71349019e07183770116019c03a83ad074e0eac1d480250f7e1ec408d81990156496c042809f0262032c4e789a505ee0154087875d02922b146ad8ca908ee284a065c2a906e6218447b81550de2032c08794c7035501fe03f8155a98e1c4436b89c4813f018c03a841f0756006420c8aa9063a058c2ba805500fe027c0b782f7139e274c4e2896102aa271a042c06300ea1bcc1978b7925e602140b18197155204c402a819313c6277c4f081a785520d840ac419385ca2b844d28999054e0d84aa04131868e0d044f340ab8332046c071837700ea022c03383ad074e007c00980ab0de60cbc5bc8085026206842ef8635265d04c603a86f306ee1ec43df826b035a0a6c8f689a512e626a44d081a72a8902ae0cc8075075a0e9c00f8013033a064c071819906ee01d43df8025015604c20b7c9a5135226644ae899b02ab0aa42f940ab803e004c0ce8377075a0eac170875d23da1c1c58a80aa8263019c04580e3023606640aa816f06ee01d43d887bf0032106408e813103521cd416d804c8353019c08e808b083e007457e81a901d105be0458013003a2be20aac01f002606741bb80750f621efc03186f1019601fc032810f0206058c9cb81ab035a05540b78a33134a290437182f7166506b61d683a70bc906ae4df8ae300a9066603a819900cd021604280ca834f0d1c1b0411b80ea019c08d81998662084208dc06301c60ddc1d683a7023606642ef86370c6a026c4bd419980c626540338075003e004c0cc832f2a79066603191db1329046e031899500ea007c00986ef0de61d8c0d28fb681c7019c0318075003e004c3cc80e30e921cbc2a2811b24a606940bb91ed132905de0bb87ad039505de8f6899e81c701d46bf86af01c5046e198876e81c701d404580670f3203240d3876f021e0cc4197814902aa47b47d88e1d08ee2662045c0670116038c03a879900c600945a58749034e35fc08d86c90d5e06640bb8f308333))) (q (ReplayFast.packedGroup 6 0x523417a8c2505d630aa0e1c369183e52320cec1cd033906de1f4937a836b1cfc16c413982721e342b9400390321fcc00141b1821e58ea0d7c537009906b607d81ab8afa13bc0d4c477050d069e26782c28143028414c41a38b920666216939081ef011c07b87e68327192481941918c9203cc702417185922eb2073c12d00e9030e09c88f080f7016c010407982e2008c0eb96450346030c03c807b01cd0636011808f21c2039a0c5c6f1016a1db20c0d09903923eba0bfc2090402405a009c1110172009c21c849d03e6166ca4888b30026527a0b9c0b902e505ee02d8025004e0834130817b2c8a1754a28417d80de29fa0bdc4fd091a55e20bcc49d002601720bbc5910f124dba0b9c4972c15039608282d301c905be7ec887682b30694136837482ab169ca0b4151a962174c0a7c113090505367f481210ae5052e07f8a4c82934dac27141478b362412098c64f0905049697580a68237169c22b8225289e042ea1194d6820303bc02b816905921f54401932081cf586c9d140e395be446a070c4ff08aa029a065c0ef03c9004e009871c8193004c39140a180260282037c01300dd02a600980a88187004c0da40b580261cca057c01308a502ae0098d8c814f004c21240218026008204fc0f503c90276004840b1e82061204dc2c900ae575a04cc73f05b9024ea2195c48123004c860843908ae0efc1de85d50a6613d4453408b81fe3cf2044d3c314fd02162808489299d020e07f91ac80ff13cc0f2407582065542036c6c50d6a2d02035c3b1018d019e009931d278a1e4a031c649008d00de219939e803f111421a83eb07b600dc1ec401d87e252fa00cc70909c1004e031801d06ee0064009801f09b21334033401f802600642bd801f099e13742d6803d1259007e0098063003a0ddc00c801f00cf284c3d1832b142d007e012801900ea1bc42688b4b003e00f4031801d010a0dda00fc063003a01ac1bb401380c600741bb801900ea0e9c00984610b2e007c357926700fe009403a86ef1696020a00fc01908c211cc00e80c900ea007c0448530803f0074064801908c2018c1bb80750f46022c26e806c802711cc031801d01920ddc00c8013003e137403380910a621e8c045ca05076228ca044d193287220f2033c02500ea1bbc5a580670107020c504406780ea1bbc033863700c600741bb807f8f46281401f8988803f004c031801d06ee006403f84c30116007c044806b926e1e8c49d401f88e6018c00e80c906ee007c035853107621e8c502408b803a006403a83ab07521cbc92f408980c6009400e837700ea1bbc5a5803d010b28143d18a08810701d437780670c6e00945a5803f131901ae03182a708e6009400e80c906ee006403a83a7075228cc50087a3033e14c43079193169625ac5fe806a80ff004c239801d003201d4273806d9afe05ec070401f92560ec4499401380c6006426c84c109b6004c15382a9126d004e031801d06ee006403a8013003e1bbc0358a331266286c12087a3013209a451b8a6f0fee464ca1c860f12d626d45b38a771461007e031801d06ee0eb41d3801f0f4628cc31a85de803f009403a8b4b003e18d451b406b8dde1bcc4e5401f804a01d45a58067146d004e1d383a90026183c1fe40138dc2018c00c807500fe004c036806b123a24dc0418713124223d441c9188802701fc03285bd003201d400f8013010a273c49b86f300d2255c041832f0ef609c415881a0810b018c00e83770f46022400e837700c61e8c0424089804a01d4492836d127502161d383a907fa18fc01d802500ea25dc1b6898c80ff1b84012807500fe021438988fd0fbe02245a586f3138e3cec4924089803a0ddc03187a314463cec49d408580c6009400e801900ea273c50f89370de602645a580af14821fdc3fc87df068e479c448886311d2374452c855312da144c2d4814b12ae02145c389a4810b0cb43b7407f803a01d4127807f143e24dc04c856d030205344d28989047218fc351407f8dc2018c00c80750e2623d441c88912312552c17082f900fe253c041899a80ff007403a83210a261dba031c01d019200640318075018627d403f80850de21bbc37989eb13e227041d882a313d2130426d89ed12520264537408580c6007400c80c313ea0224042863513e21b5431f897b055618bc4f9802500ea2d2c4fc807f06ee133426084db0e2627ac4f6892911e6026446191a90eee23ba042c08900c6007400c80c913d2022c4bd8637010a27c2045c06301350226044806300321184049408980c6019c4f8801d019200644f48085876227ac268812480ff018c00e8019018601d41d683a70c1e01fc37785de80ff183c4fa8b4913e2187c5b24067875a113a00ec0750f8600660318075003a019c1bb87bf13ea018c00e806706ee022c4e086d9054601d400c875b0ec227bc28983ad075600943d886cf0e12042c0b9406780c6007400c8075075a0eac3cc818b004a37e4033874913ea1cbc5a59439249a1bc437989ab13e227ac4e0807f12f6187c0bf8a8680ff0074031879900ea0094033874916960eb400c818b075637e4397924d13e21bcc4e089f5287226ac4f785130752496c4f98b49035e512447988fd118622e4a29866b247e154c2bf40678f32018c00e80751afe039a00ec01900c601d420f8413075a0eac00e818b00ce) (q (ReplayFast.packedGroup 6 0x57c76292db1c891096117937f00a204d412083e10426044ca7e890509aa1524276842502be37bc6f18db120323472212c3d11b4236743b9826a88431924143435faa3e0b7c1af8052883f0d94028441d8746110431244199922118463a43958dde0c42194c4370a920ca41ca4109821202321ccc0eb0615062e1cc818b03850c5e18b84390c9e0caa209d6552135103e7a18da4880f10bc9c943b989e6441a14bc0070812033a092c5dd07720492149c0fb1c210a3e8af913527264582044c29705260a3c14193e5011107de0d781f6823b02f40b1815d070604721aec35d00a10b2e1128455026e1654a2782ca87c720143f6950883e700cc22881f285f7112c09b8593225655dc22c8ba3045257dc26482fa87b73834573434d869a029a1ecc59d064a51dca4984d512190f3e21595630b8a0f8c9fe43cd852e0a1405f890e87970a5c14280bf2921053e2cd814e869b0d342b783c98a121cdc05343c79e9e3e8c78443b387420e8c7a7426784ce0eca01ac283051e00d40eb431f914a23347d385fd063d0eee322935487671714b2c43b1885255821d6c3fb20e90eae9f083a68753382c8768f2a874f13bc68c439f8d2201c217bc43105ed0e6e21b92e8872f0fd41814395886e151a1c9d16103923f920a8c59b02a10e3e1fc84390b3652c424785bd0ba6175c00c90390ccd0c0e0138303090a4cb21c6c645116105beab183e302dd0dfe2788209208500de10385c7006e011a03ac12d043e0b6c081838500ea056a1bec4f9059219340fe8d1701a10dde07d80f51c090cde19b830486330c648258118861b44dc186904286e74bc45cd8b8915161e945b74371892e02e42c883f921be18cc2754261a05e44ec72d83552261053621893f30e9605320f3d0ef253209840f3436f87ce3d5a1b6d04706d7229418540939d32024c7ce436987d20f948a24361870a13c21add0a902be3dea1accf7121523cba1aac64704025932098c32b021a04c21a9cdf92b690d461008830869f10cc0314099abce026405343498e9a1d4c8aa43438d72597a041c75304120c1495387ed081a46e40414085a18202143674341973a10e4a12832b0c9e0c5a19bd1bb010502be21b80ae8667043ca3342a9821e0aa2198cc7518e218645be422da3e208b402a432d84023c52195c505014d0c0621b8300864f0b2427841fb8b8e07ec23e43219df240d476f4037a33e00da18ec20909e10c0e9af932885ff111c17f427d850a09f2167c383059d0b9e1818a98825f413c09740cd81e6033204ec40101390a0621c82e6843b141c10e42418502090218dc50d299d05261fc814884fb09f456c40a1848e028218bc49b108901e635f8078811311540444091804e0242188c0b50ed1039628780e4861f14bc20185288613410c0af902285db10cc1764307a216057c8af430584125422180c59d1c610bfe2c482cd01921a9a17ec571173e15ba17dc5911fd905e61b28758822b04540bc42a58eb20a9217cc81b10250b961009002854b15d42b985070a120b920d8c48f0872115427f858727a21fc4a25874301d6190c95340d38592034a05bc04d001a02da03ac2a500e9048e87b838504e2048c17581b082ab0884a2641118222124c2cd80b921de13ac0aa921685ef13bc12142f58e3e1a620bcc43902f10bc68e7886685df16f4247949c85d30ba478e42ed841257720a3c113028d0bae25c94be85d3469c7fb42e7893a4b12172c027293e4d7c25d83be85c70fe486d83ba83e70fb40f942dd8d6e392216dc12d1afa1d44073414d919a47a2000c3a309e6191420788050252236c43b85ed1e920f34337800109461dd40a642a787da0a9a16cc5a713390a8e39e82a2836343dc05e81b0859f0ccc1598164836b0b6439e81b4825f0e140968407043e508cad08015025d0b2e96b94d6855b193499e8eaf042e0b140258051002a3c9a155c3ed297d0aa61069406854f52fc0d7c451006612d425981ae812707fc04942a585a24b5a151c73f014d0a869f987e72a150a7e35986c10942524214ec0fb0e964d8cb2687ed081a598214ac47304a5079e0f3929885230dd419b428d87060de414c41f387b618a40f94289a61619d2082c10502c10a1e2e2819884f309e486180f31da109e607f860284ef4fcc43442718172043c0b2426d87ce0f3a135cf431b2509a6081815c8153043c958401b803602a2133c8d110da470210ac4310429094626784d9077505c627c8170819b07f406641f787e652fa080d0bb0f1e1ce4053400384a207dc27c8101059203bc99088070006200a10ac2031775079e088859b21de02e412f81e683af0fcc0eb821484af130cb1241b5836a029a10ec4af0439089e11386491cb909567a19646810710bc0414093885e024a121c4410485087622a821c8153003c0544253885a49c20a5c431029505de284817684830a24120424f854209e2121c3a310f1090614987cc846f3c44838422d886242c2113c0f50c92380a10ec137281d08665fa8bbd0f3e2fca054c46f015212da0cdd2170bc2070a0c7cf7704323dba050c259031e066c050421b90e2085210cc57d1ed908569d293f1053103e607c84f083e7028c01041e782ba35c40b241e3845a322c11b8b1a83bb04f411341db90aa312c648879f1891075e38495948397212c27840f981fe03e473041c38386) (ReplayFast.packedGroup 6 0xfac1e987e509724dd435d41798402171c8ce950a8293166c0b0406b8c8e0804a8587ef0fda4a5c8dc806a800310c40004137816a46ca053c44b014d04ae0da813d06b9049e216804703da1fbc3f382171052468c227411d8b460fda035c42f061e01ac333400188820002085d47921ad030e21b844709fe134c26382fd0a8d01ce8f892a68073030c08e95770b2600e40398137021605e417d411d81860474093878b0215049e039811d0072115420f411d80e60f042c8936f026e00e406186a30eb215cc25984a308461a9484a8431024e047483c4127804a04dc2c8961508aa433c2264039804a00e2085c073026e115422c83d6807306ec09b85952c2a115409380c3037612cc08580390b2a1e6409b8553039e06cc0a4818103be0ff40cf8b7b16462dd45b98583116e22d447b880d295209cc13a812a829306ec09b85952c2a11540be81b3018606ec259810b007201cc9b381490a1613fc02f910d221e43f48838e4f1f963b3c20e90228293073c2ca84eb026e585422a94fb029106ce0e7821d026e1654b0a845504520fe427581b305c614241e4936e836702f41fc821d026e1654b0a8455082a1d64a7d8783284629fc86d81b3037e1902114c10b018601cc34e41cf837604dc2ca961508aa132ca6b41bb826e1654b0a845529ae04dc2ca85730f0e1154b0a814988b2508a085c1370b2a585422a957729ae042c1b18365037615ca085c595026e58546a384550215025e86890e71f423efa01cc1370b2a585422a809700720094a6b81bb29f605220ddc4c91219052609b8d47284500e604b8039026e1654b0a802508aa049e25f94d68073025c09b85952c2a01cc22a8127043a12cc245814900720a943c1935f0aee05f626494d6807300e46e48ccf1b72368c6e290851b81052609381370b2a0874013961508aa4b24a5b8783004a4d7a093c0c300be36541229078823b3adc84e9087200a073c27981bb2b25025e06180972835030e0128244812f165409b85730f0e01ccabb8031045101ce0128591026e58540be80732626030ca0d802f0062005422a8097054a1e243c682990292047204bc0970f120b2ca0681270d4505262858e70824f04dcb0a817d283608740938148812f04dcb0a817d28365034335855326de1d642848507067e049c0a48096859705f4a0d940d0cd604dc22a855311f21a2c2ca87850a12141cb0a8025024e0524152809682ef0adc1ba81c281870b2c20a857902fa10d4a0d8031002e003400a940d0cd604dc2a98591043a05dc01280b906e202a4061809704224d7c09c42cb85960cfe836817c859705f4a0680251aae0dc416586a282fb0cfc0be850b082a4c4ca0d800d002a04dc22a868b0b263894abb9615004a2e8c26484bb274205740b1961307064c6a1a5c6472c950cfea06835682fb164409b891282b319241bb8e60827305640d04097841e47b404b4127805e003400a81370b22585422a80bd0272049c0be41398b221e3409c87590992105a093d40d1aa5025e0c081df16422d3c52a8097074a160c45a927d101a1dfc095812716b20d2c0608b47067e48d21d2c7990d45052600b800d21b60e9495d814888d310c4219915088cf171c2e4912c88cb3e1c8ae807108ca45ec225938922fe42a4891446580e21a548ae4463870633ca057c44b086e02bc2c484ff20ea193c33b856f0cf2013c25d80152061116e1c4827088a7412c9ed86a48287050cad1444fa5f6033220fc7910286107a21ec8af0ac50c7e277842f27260c7a212c0bb2bc10e4e22582cf08ae114435e8f2e840b176c0139378830b02e453584f103960814206839102c604843498185064a00dc89a418582ea3bac8b08393008e171c3f787e71032468cb1e8184881b45a489d83258c8a0e8c8d242cf88aa0b3c2088431081a40fc823904309de115c2289045205e0e8c7e890410d260c92206c40d08aa0b3c21e857b08ae114489b9139226644ec323820109de421c2278391000e10862078513086215ec86484f104e204bc72d84211db6089c3f592db254e1fcc090851d21b1103622a843d0af6109422b869d08a6103428a851709de3ed48ac4453874610c4227915f04864592227c43104020a849f980ff0fce13c41c282710841109622a82cf0af6115c1d18411064a10ec212856488771a4c8ae442588624f2c13d87e709e2567c138842104021a4c8b3442188624d8c0238cb5025e0dda192c4312136017c2099097213a57c483c87e728064d8c71c42cf88aa0b3a16fd15902be017a167c44b0afa1144899845722b610c416791590e964e4c46691e9207d0b3e2be85130f32112c0c7845722b6561c8ac8dbf21923d140979096843308645e187a51811044e08982e1084a4da40128324822707d48f693690b3e009410091db1ad6044c1ec93a1289e0e0c167825905be1d7c19e4325864a167c1fb868708410f66089843707b21a6a192c1130b3e113c09a83250a060b7c9c3869b10b2525a192c437064a4e1c34d4425804a4da42128055270e10ea227c44b1a8e0144afb8160888b10fc2219090887707d421d84218226167c21b8e2507c2112c1ec81e70d360894a2789051a9632a46b384211ad510ee2cf83f6884b00942cf84371c4a242422593690d1e1a54117919b00560fdc11d822f23c2014409081f5084a083446e8f450866))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc46888d710da4b348e0808b008d0bf61ce80db0e960c6417c401185660a140dd82cb04221a5c34787950d2a0fdc04c8025089604ec1208011110a0e7422481cd062a05b417f82fd04b255ac983804c85fb42a4569416d8896090411a816d260e466a008c2850f2a1a541fb842f0896090417e8235047a05b41c082bb26fe00449ac860b062a4bc41338c010c2a2fea133cad304ce3f1217ec79505f90c663a583e1085e099c0934315885e119427790a9220a3f4489742fd87ee42a47ae82ff15a6220c5f142f987d2171463541bb8a260b2c10886970d1e1e5434a83f701320094225813b04820b8c14c82b305f211249bf85e928b6085c11782350d6e1b143b49375085e3d5c1d082fd05fe11948c284ef03750bfe3a5821885fb49cc103888301610be6225813b04820094108809907ee1a54171829905661a5c34782cb05f20bee7ab88ed07ca451ca10913e85f3112c09d8241004a084404c83f70d2a0b8c14c82b305ef031c7ab42e39e8636747d28dac8597112c09f904b0b1a1a94028873b04461a5c991409981320094225813b0422090434a8de305323e24159c12d0b4a471a04cc68f08960acc9b484370d2e0264a6f82e285670acc165869722e90b2e159879905963df2171c32b0c863e447b38f8f11623e12159c69705960aca168d17d206a4502165c0250422112c1208039025a534c2d292b9238e4dcc6f98db11bba34ec80e8dee8567112c15982a5051704fc14542b38b1a0a96225868f1f1e3c8c7c88f850c9a1ddc80e84ef0afa237c0198f6685431634229428b80a2088c229427599d2340c8648d0484e713bc2b041e39c1a047c0f14265818e3d5209dc02f02760132122c5b30ca508a63a7844308520eac969421d88ca36dc6f58d431bee0bdc6ea42118896088409e805083ff03fc2b041bd88660a820d2c32f05850676488965d1d4a3faa09cd2850272119c7fd4139acba171c7ea4017802e115408581430072163409f904b11261a94028811f05a6088c34b879081b70f1c7ad4017802e0b1c2c6810b0d2a00e411b84550286050406d802504820a641ce92fd0aa604643fd8b0302722a3401f803b149e0b04347860b15a2045a09cc375057e0adc5638b0f15ba549c3d683d481b70a1405f829e802f00940a084550072036c08c811f027e142c825957f0632042c96082d1062a003400b819c82170b1c97e80391e62382c7958f2d01920f94acd40db858e4bf401c889303ca1fec06d8f371c163cb47988f2b086611dc279813902163cd43a5839e827300e479b8e0b0b8a11dc19683b681b71a5416392fd0072036c347813881b7036c0a08039017e0acc0e9858d0d2a115412088930ff6079416392fd0cd6182c0008073043a07d40088697243e1b2c0d281bd1609000601c800081b7163434a84550286090401c88930ff6079416392fd004a050414f81cd0d1e182c06d8139034a00067ac8f531e9e3d5c1b78000834b00e4039816709ee3e220b3c5ed21523d9a09ccf5b1f1e3da41e28f8a824f3d6c0638f8e822f3d5c0638f8881c33d3c0638f6681b7294401d8a8e81972ea40ef8687273903261968f368133412c44980db013102be27881fd06fd0266809810d027e142c074845502564ea429f875880e701cc01c92fd0d2a087404f80992152031c1f28f64813310b402387eb10da1a5497e8455028609040a080391f1234040558369036e068c86b83b11c323c4c23985bd0113074c2124073807211542a9842d0a2613fc05784370b12008c34b9075069a1a541f080c71f1e3e2425d80ab059a40d407581668047008c01c8f14804710dc07086430072008c039808908e61554166874301d63ed479b4073892601ca044d2fd00723cdc7968e0b0c9208041f2825280e710dc07086430aaa0994166874311ba03ac0394023886e00e40f2845500920b8416480990112008c03280cb0422045c54d4023807202242c484371216008a055c03925fa3d9a044c1ff1e6d008e16482e101121d0c0798022811310dc2c484ff110d008e21b80e10c86115427f8589257a00e41d783ad0192084454d8bb9016a194c36685b30b7202245da8237004602ac0d281a100621c341ba4049845202bc02440c99c2e499470c40af807202bc7b9805f018e0f941ac92d91ebd02be01c81e5015e10dc01c84570d160bfc34780eb1e2a019c02a40af88ae13fc2c492bd004a02ba024c24500923ccc347824480cf07f40934049885a1a3c024919b042e019c7a28ebb03da4022033c6870d1e044c804404988ae4b8c1f080250b3e0894345944f0d0e1a3c033804904ea476c98680eb215a0a1c855406788ae4b8c343802f0066005c00684370d16513c1f080250b3e089434780670e0e48e4139814703be084409c406788ae513c0338225120e1a0c21180c904eb357c0a340c9a3b6221c3b580c9157e1acc37384b728461392139c45725c600cca2783e1004a089434787072472051c1088f4516d63ecc856828b2011091616f8f6e845308a47bc90a102be45aa114c0391eda1a3c798421d86b63df20e7c2070c6105be2e382f903f5039e016816e816f112c07390eb025a040c05b93a0820b04b408241bf88c64e820ddc44326b5039e22580e728da04b48ff41b58d6a34fa0d9c589088e04fc3528d47068a01420bec3f52aa9007e9bf8435003e) (ReplayFast.packedGroup 6 0x42034c19717a500460088069003a131425c844b0276090401282111e860a64647937f0892169428986970132007c30391c50d6e1b143b4808101aa016c08492d126b2084c54e823717f5035604085130d2e01a42248c8f0896090430386b70d8a1da49bf91c507e218a400f8011003a13148e88f430066169404c80d52b2e02ea040c5130d2e01a42248c8f0896090430386b70d8a1da49bf91c507e218a400f8011003a131425c813b004a08447a1829923a200cc2d2809901ae0fa40cd80d5010202ea0cdc3e900b64b445f1810926b2084c0cbc03d14ad035e289869700d21124647844b0482181c35b86c50ed2007c008801d098a12e409d802504223d0c14c83f10132035c02d92d1032e042612d8108832f10bc9ac821304ce2f4a06bc5130d2e01a42248c8f0896090430386b70d8a1da49bf91c507e218a400f8011003a131425c91d11e8600cc2d2809901aa02ec04085c505f2148c62a40d58a264d640e340bb889604ec120802504220a641c088830052008406a80dd05220632034c0110b4a144c34b82cb01320844225819705361a5434787950176136426784dd05761c6c15f82b501ae042403480eb049e076c0cd831521520874139902706aa394a139c3a309de0e3421f81bd2059076e2d281db05ed093e28982cb0d2e00442d2819705361a54108868f0f2a02ec26c84cf09ba0aec38d82bf056a035c084806901d6026412782fb03b7133c26c857b086a094499685bd004e076a127c0110176133c26e8197056a035c084871b0576136422585130d2e0b2c347809907d20f9c10e819b886a4cb4188800d0335087618a8e4d06aa40820cdc44b009a013c117956a80d30b84225818d2b2e01a41f48081086a4cb4188800d0d560cf2034c19b00762dcc5b48b6116fe01a4372824f1c361ddc70a419b94c2296c52e8a6706260d1c3ee418d910200f401f8a4681af065c05d82b50e36004426e84cf09b20844289869705961a5414285a50af60264225824126b21dbc0e3805b274e063404780eb001a013406b821303363d145518272838f047c7068aeb007a294a05dc695032e0a1400885a50a261a5c04c844b02760844120846108be0ae487681c7017608cc11c823d06ea466c028800d077e4cb480794a72ad64d6408f8e0d15462ab205dc2b921da02ec00884610d2a112c12085130d1e182c0cb85a5043a0e0408f83da843b144c34b80bb0d2a112c120821100220b2c347860b08c22ddc0cb845f0572071c80792530f2a0264217821d08ca13bc159421d8e960cc410e803f04ea2e62159c2b305fa3ea41218ffc85fb05bc7d0906285673f6c0b7903a838f43b414280110b4a144c012844b027608440e6802705664cb470684d1038d0ae605d801108c21a5422582410422144c34b82cb0d1e182c0cb82850b4a0264012813b062a1d2c15c81cd16ee487c19882dd87d20f9c7a742b9813202ec00886950d1e169404540bb8022117c23085130d2e1a5434781970b4a15ec04c842f017643b4acb82b301620b740ed85bd0d7611cc15c830f11524a5c10386648573144ca1d41db85ba02c415c874b03b50b7632288e483b710bc0ed865f08e6234c35d91b90a5613b477d80a68573392c8c242b3850a00442bd869701320094225813b04220734013830326524cb428785bd08e61344053864303b6071c9ac41db885e0c3c956865e8177004423085130596084434b86950d1e1e540cb82850b4a15ec04c8025089604ec0dd874b017616f40ed8237039a220c3b782b283b70a1411e823b02da59747ab40bb8132144c34b869503761d2c0cb8285089604ec10880bb047a08ec0b6839d03b502ee04c85130d2e1a540dd874b0022118416582110d1e1e540cb82850af60094225813b0176487c1ce81cd0567087413a8b99007e106213ac7a3152200fc63c421d98822dba05dc0990d2e1a540dd874b0596084434787950176313c64e87a3193102ee04c85130d2e1a540dd801108be11840cb85a50596112c09d83430ede0c4425b88830de202c427380bb2b2e073c7c141db87020ae43b78a6900762e3a0ddd1491f4a44a20cbc69504220044289869705961a3c225813b0482355401282990d661da438186bf0e0e1c242d2857b013210bc230845f037643b40cb80bf0466139c10e865308e61d2c05384ed0a4a22a494b8cff18f60cc42de83e71f4e36ca0cbc0110b4a112c09d8241004a084414c8cff01321a5c00885a5089604ec120802504220a64683874b089604ec120802504220a6435f801108be11848cd800d0132144c16586970b4a355435987690d1e06ec1df932d256a43b43818707032e08f419883e71a560d5465841978896014410880110a261a5c347813b0482355401282990d661da42d28275041a08fc0cb956a83771afc35985df05c60c543a582f919d50046289869705960264012844b0276084412083f70d2a1a3c3ca81bb0022355414c86b30d7e1c0c7a187690bbe0c543a581db046a08f411d919b25e22dac0e490a91a1d076e3a587031fea076c2e2857d1b31004634a85130d2e0044159844926fe0b74a2d42b38a261a5c008876f0d2a0fdc90f8883056606ec3478099011742a406d4011856606ec16586970d1e1a541fb8099085e00440fa822f26fe0c543a582fd041a022c7e186650cc2191c2e2902c8117)) (q (ReplayFast.packedGroup 6 0x2048a8915909de0c348b24081869247a201ac01f020e1b0c09682350291007e344803f26fe02ec00880251c8e17fc0198451010e075c3908689003e00d40e883f3297e17e40458187012e0d4c1c084c5058608bc12e80b30101025e11a8096813314f409b4097802200940458e470bfe00cc228808703ae1c84344821725b200a43ca822f1ede02bc04b883111763a2c04c87ef11c23dd41dd8f72817700440128e470bfe00cc228808703ae1c84344801f006a074496c80290f2a0fcca5f85f90116124c24884bf01c64dfc11780b3094e02bc0c6854310623dda059c10d05a61d7c19c409989e2129c1828f72812f00440148f768117022c09f92b90116004496c86bc811700443448029031e16a47b784691eda13bc7bb86bd1eea3dcc1f994bf23a2110c3bb86450946528c516843c810f009413f822104a900f603c8f50805300a42cc803d025a041c951403d8052166400880871ea2123c14083cb0022021c7a88029007a1d843ad802501160fb40c38ac127f643ca045c0110d1a1af2043c029007a1d843ad8011004a33d47b980791f4a3d7c040c1872596391a01ec0290a0a004401e8f510d2601e61ac8f72807b123c21c93b280531a4c00880290d1a01e401c812d29a60e442d38161020a03ac08184f1007a0f448a8915f22ca44dc0738e6680f300a40088f5106b201e203dcfdf1fca4f2c7ce407980223dca03bc19f018d00fe00886bc8053004434680290072120435e40298d1a00a41c38673007e004400f80111eda10cc012807705263dd432286bd1ee211441f682ab23a23b2431484b5027a3c340e68027041a2a5c7a681a080ef00440bd805b9ee23c340b78f1a807f00446e3812f1ee500a6346801109e200a494d803f1ee500a600884f10d1a03e4014803d007f3db48648f74807b0044346812d29a60e442d38163007a39848a79153226241a4176403d802200f427790c922b500f60968011043e009486483371b960e4cad1942280531a34008915122ca457c8ac846909de3dcca6991370043090c821401f881e05ac6e540118d2e1a5403b85a500b65554165801101321a3c010801f00523dfc7c08f61071a3de201dc251077e2ddc006958a80531694aaa8f7a8043016caaa82cb0d1e004404c8021007e44f401e83e52229008602d9555042201dc347803b004a112c12080331e86112400e91d126fe18a410d8607110a12e426283810d6e1b1444181090ed200a405d802101d608bc06e833880ef016caaa82cb0076004404c80250422112c12083f70d2a1a3c06a879500f200fc22491d126fe086c3038885045e08d435b86c511061da40ce956b242e01da03cc35b2229016e01d809907c20fd41fd805b05c604bc08b405b813200441f883f507f6084402d868f0542117401d8025089604ec120803f26d20cac2f78731048a194c35f82991106022a01fc03f01a9016e1fd83f507e20f842c685970d1e035401e803fa15201e487f403d818e445201dc03b08c200ec225868f08ba00f43b780b51aa20caa01ec03b07ea0f84225845d007a0144096803f0d1e0a841fd83f507e20f840088099018e016c06a90ff222a01e6889838d2231016e1f08099018e08241fa844b0a0a0cac2a6864301d64a9c3a68f5c807f02640638f3c807b00ec22e868f054208443ca83fb07ea0f840088099045e08d401e81ef012e031c6308ad309a620c201ec44b007611740958235045e1a3c15082110f2a0fec1fa83f1002202640e19217007a4da401f81bb21523d7201fc209106100f611a808701a900ee0088099089604ec108955505961dbc040803d0d2a1a3c06a80970f2a00ec0968051046a021a01dc09900225554108844b02760b2c3b78081007a1a5406a80970e9a1a3c3ca8025048201e448781c70532016c24c807b057e485c2f08087233600340478373007600fc53240878e9a08bc0bf821880f7112c09d8241004a084448782990d2a0b2c27484eb08d612dc019937f0c5208d4119807b010e0b0a03cccf9053202cc16081e2807b1a5401e85a50422112c09d8099002255543b78081004a090434780d5073a221403c80970e9a071c02d91630bbe1afc012844b04820a640e6825f25a2069c05fc23b02d9025e86190a921c501e626e8cf90166073408f8e0d03722b9c03c403d8b4a0844225813b01320044aaa876f0102009412086950d1e035401e84dd098a00740e08cf9053202cc15e811f1c1a2ddc0dc80798e9a438a01ec5a5002255547bd8211089604ec0128099002255543b780810b4a00f43478241012e02fc03c860716ee133c90b94b4812f026400895550422112c09d82cb0ede020406a80250b4a00f402d868f0f2a09040ce819701ae1c0c26784c3242e0a64047801d0576003404b804f18461d341178bfa832f078415882bf056e08cc11c937f1062308c04b40d796ee035c0e080e3846a4dfa06bcb7703824dfc1178aa31061035688d90a922e502fe67c81cc807b1dbc08f8e0d038e0634071803d033a171417181cc807b2b9401e8a4e8103555422583f7086a41b4876868f1c1a047c04083bf0d760034268804f04660632040c695003e070421a906d2aaa43b408f8e0d004a02040e3818d047208f4a8b80bf039a37543a68d86817f047c7bd809704120b9a040d0ed086a41b405f82c1057a2b9c7bd40118d2a) (q (ReplayFast.packedGroup 6 0x381486f9049041616f47718eed235e23347d3401b87f210cc0008039004a00448b788cd0fce0e3c0238159039603d40548497280602e46dd801500b2006c273841115ad0076000803922660e8c016903f000200e48ac843305be44248ad8201003a119402d8fdf0bb6122c7f090df08e6453414e8e6280b7080421980010072004477282e909e20e1401d8e6323c209c48a6857b01ea13cc027c74b0ac100ee0088192803b000401c87990875000600e8001002207dc34486bc803b0004012801d0d7a01dc7af8f6f087e00440f284f90d7a3dcc02d84330746088c22b8f7119ea09040278051005e048454b8f1b028a4b6c9f981bd06ce384440a809f1c66241c0fd8f6d00ba3c3200ec0011ee600040088359054e3d42000c06b02fa004487681190ff6007434a83f5086a1a3c0e0811d07ee112c0008f8f1ed23e2c7bf8f9307ce00ec3a5839515d50006035817d002243b408c87fb07ea10d4347811d0002112c0808695003a01cc03c8f891ece3e441f393e880f3004400e800100d61a540be8073023a0fd421a80791ef63e3418f8f6480f310cc00881e5003a0004035869502fa01cc27c90ed02321fec21a868f023a112c0808025006e3f447858ced1ec23dac1cb874b0eee02d458f4073802207947c28f831ef242147b1406b8002004400e806b0d2e4e1caaa868f07c2045c070812700e609947c24073a06a21f447085ed0022079427c80351f22526c791406b8022007403582dd00d60004008801d0766038434b807921523d5421f807280f30a947be406b8d2e01ac34a811680e700440f280c71eaa49ac78b84f9037901ae00881e50002007403980791ec63d3c7b08f6b01ea15f43a5806b1e3101e6008801d00e60ecc0f2800107ca3d5493584f9087e06f478b40739eb20f947b3403f8d2e1a5401f90a905c500fe6f78db11bc637cc69d901d1bb90006225802500ee1634163869500024afc95e94bb09da0f8401f80c71a0500fe1e88d9d1b4209ac01ac4331fa1000603d92fd010200041f28fa5085a11540a1814104820a6434a869725fa01dc0088f8f1f1201cc481903502ce07d4789887710fa01e443587d729c60ed480d84730b7a00d42128016800301dc03d92fd08aa050c0a0824105321a5434b858d00220f440f28f5b01b6000403c803e81033d3c34a80ab21523d9203dc0771ea23dcc06383e11fe61af203bc68f1ee601ec03b858708aa13fc95e868f004a00448548f5122f210e48e181b10c9e19dc057966f206215bc08a80a280f71a243478f7080ef01dc346868f0022079478d8f77152e3db407a834a80f311540a181cc80ef1a3c7b9401f80223a9c74c801f1dd1016e03b8f50807f55540618034807b112c0aa401d835e007201ac589086e112c27f834d20ea132425d8555059a00d419481a4806b112c05a85350ed606d40534029a2ca3ba482191591fc63aa4733401f83f63b9a008c0290022007c01a8249007900a601f929b0051012e8a79035226100a601f812d257200e400880790052012c23480f909e202bc02387ef0fda4a5c8dc808b00f6016c11880812089016e8aa90c922d1012e80f803f80f200a40088025010610e4025805b2182416c2ea803f08ae0cac328876b010a021c6e740858872115c19586510a0a024404284c125ed021e04184390096004403c8087007e115c195864309e23dcc1378e1080b7007c008805a810f10e424b85ce80b73dcc219805a8097323c0418505003e012a041c011010e020c7b94087805200442bd818f08aa0a2a041c01100f213c4ad780831ed901e601a8249006a021c08685050022115c00f802519ea3dcc03c843300b63d448608091062e512c97587f109820c6a043c0110052021c7bb8f6d1c223c6c1aa8f72810f021c008802929de3ddc7b78f5f1eda3c6c7b984ef074610fc0a64087991e00d203dce6b1cc60c2c7304075899a0baa025c4511f8e2b04a2580271df500d6008801f00521a6200fc011003e00e409694d30d124b9401a8087009604bc698840f1b7636fc6e58d150c9a07e415683a3086213bc80a404b80ea021c008801f0d1200d4a69803925ca00a427880f9009645542328fe7086213bc101840d22cd012e025803500ea004400f80f909e2021c0128689025a087c01c809728460884ad08051002a0034208841b01d20b1416a8d3527761cac02387ef105202cc167807a8167454c7ee83dd2079012e01a8011003e13c434494d3007200a4025915522d244ec23283a304f6411a025c01109e201d400f8689006a04b402581630af601ec8a98e610462454203dc011003e00e401a808709e201d407c8689025a1d3c21884f11a6a07fc023840909de1fbc3f3807b207e456c41482ac8097004400f8039006a021c2788097004a04b410f838b06f60a6401782350095025e6dd8dbf042a345203ac0870022009400f8035025a00e401480750172040c6e78dbb1b7e34540ad821506c1021e00f81d5010e0b6c05c82a8810f007c0088689006a00e40968029010e548c1178235012e039409786b30e06373c6e38d310ed20d4204bc0f909e21dbc23480af008e1fbc3f692972372022c1a48081181241148238777207d022e8b39151149a4562043c1d5003e0044344803529a600e4096802900a24abc20884f101f208143958309015e011c3f792cd252e) (ReplayFast.packedGroup 6 0x4e84a11843f09f210cc1c5800b24ea38b48f080a9092e40f427892d1011e024c3a9868d04264d440e4876f16ad002e0008025000e410c69881f5282259ba003c00100720094008800708a200cc7a191d104825684090801b028e016c00c801d001638b4753927520860084b37401d8002001c2288241006656847a180250036051c234401980020094091400b8032193400880010072001c2288241006656847a180250036051c02d91d102424dfc10b80210052002c74c8fdd01ea0072005c001000e114412080332b423d0c012801b028e4dfc10b90f707160044ae588271052205c3f781fb2a16002c0ac81d904b609f2014c64d0022456477491511fc6110c07a81f928e9008600d8001004a001c87b80bd071600ccad08451048247447a181d311060284b20827d05e90076100950b0fde1f9c41491a327d5006e00c8001000e4744090937f042e00e400884f1003a064400d80290c9a07f404d803b2bba00843f7882927623a64774815f1d9e0fbc01381f2807700442198ee88053000401c800726fe085c8e88121003213c400e801b00220644753903f00ae4ed440287ed060a410a00ec4f100320004003937f042e009487b838b007200448f081cb003a008481e80290fce02bc02340298032000401c8007207e110c0088ea723a204849ab864520850086008864d03fa07b40238ee51dc61fbc13d8829232d007621393d70e55006e0088e631c0a06441be8e2c8033001c8e8812126fe085c22880111dd6411400c84f101e607f40f68067080a109c887809b27ae39a200cc0010072456c00391d10242009487b80bd071600ccad0845104823d0c0a39153003239a4138810f04b601d4046401988620044775904525b608048b2400b80223b9c000864901ea399494c914e800f001c0ba8019000200e497280110016006c8af8ee722ae44d42198645040e13e41d18129064a13ec43b80f51cca4a64025401b8016001c0ba800100724b94008801b226e010c056801d08d2166c94c94fd005213c200ec0111dd2000401c802122b1006e0e4801108663e8432282070b8e44cc76d8663013a13e49fc400b800e05d400c800100724b940088eeb22b644e48b2916109f20e8c21982070b8e013c734929922a603d431891690b4e0612003c019000200e497280250022001c775915b22723f948b2916109f20e8c8549045037a443c32480f51cd2004c8a940078036006400080390022001c7f18e991fbe3f5c01d80b0800f006c00c800100724b94008800b00b6001c147915f1dce453c3f380f52a164102003c011000200e4005805b003a01643228fd122663b6c89880f5219240bc0de84f10402001c1c2820d02e6108416c826080b7561c8a684f91dc5016601c801122b23ba489b802189f2008200ec03900220164183801d22b23ba427c82430611007600890a91fa20ee4767400b800200e400e83fd022201641838309206a21dc3f480110c9a016c8ac8ee90016399a02dc011215208041a78e4e80b344dc89a90a921f90076000802520b6004c21c85bd0baa007420791371cb6053c322929509e100760008039002201648af8ee722ae370c322916f0fce007202cc0010072004481a88770fd200746688dbf1b8e00ee27c8fd0803b10e48608001004a222c0a78fbd015e53a200dc019000200940088403084e10cc234842d22be3ba48b28dc7226e3f8c2cd910d206a1d9c82d88772086399c2ea88010c924c840a783268017015c008864909f200b41d1916f250e1f9c404800b03d2018a00cc01b0032007400080110d263ba48b291371fc6459c27c81d52086193401d830d21e2236c9aa8217255e13c405780f301a500ee21382051599006e00c90430032004477481f9003a006400d83a300b245940168175000200e4012801109f2371c02d8e67005200ec278842702a211a202dd4032092109c8a892550619016600c916500320044774801b005a0e8c00c801d09f20164184800080b307e40b4910d085a0c34966882b0016011c0628eae803744dc00cc001004a0044219815f0032102c1d190fd00363f5c103805920920e3c72d88d7259a018a02cc019074644e400d8fd7040e004476d8433226203d402387ef252e3f0c349913a803700040af90fd0866176c2458fe10d2640bc86f8473226244ec100829d1cb50066000815f0866007401c92e50022006c02c80191d9e3a642ed848b1fc21a4c75390df08e63b8c7768201053a381200cc00102be10cc27c8019221e3f2c3228309040206f427d80f501e6393c8838cdd09e100662198001004a0fe402d859b08724cec2479049296200647f28e210ba6191427d814f0639016e27c84330002016c24b90df0416122c2de8fe71fca3f749ae8fa680b713e40088159037a10cc822903d27261a4c1b640598002057c0088fd71db643f42ed8fe109f240bc86f82270379006e000815f08660074008820700363b6c89c90fd0c8a13ec1fc96371cb6360c3f380592261006e103800102be10cc00e80250022006c03187ef0fce4a5c027864509f657c4767838f1dc5013e008802d1dd600ec822401b840e00040af801d0022006c775910f1cd213e4824820b22a645a407a857d009d006e10381750002057c21980110c8a006c7278ecf253245bc88387e700b303d4023401b8c8a10cc00080110036)))) (q (q (ReplayFast.packedGroup 6 0x135c1ef8010800b000497581dd270a18042dd920300a6001406c800715da062c02a4011800201c2005ca81153e0104524400780020ce4aaf833a800b0a8c06f81f10d9d000e000811d0d36000c00083f5086a0efc006919b2652032a001c3f50d760fdc267864100020fd421a83bf001a112c343919b22e258aa000c0250002000c225803d0b4a1a549c48241000a001c0af800b154616d44129373028e471c28d81210032389c00891f321ca15f434b81388023002c000800702be001400885188033001400580010006112c003815f048200f455180250b6a051c28d8385104a1a5401c801122ee3bdc73983e90305002e000800702be001400588dd03fa0004001844b000e057c00588dd0d2a0014939802903ea1a3c12085a5007a00e4012905f1a764dcc1c591c703a6048411f82170d2e418482984430eee08a401090350bda0a22005c00700060004225868f271200e40058f43007d002e001869700020e1400281f5089609049c48695007a009400893732846051c0e9888304b2590490f930700da0d7c19a4007800a07d4001800108961a3c12093890d2a00f401c80250022002c0038433040200647518d27204e40b481484f926e63f440e9888304b240849579375260e0bca00cc005000e000c000844b27123bd2005c0050002000c225938915a50016001844b00024e2401e8011000a057c00580190266006c00e827904c603cc8f09299199608f405f401d80360044005864901d60004002815f0006112c12093890b4a00f40128e451af200ea00dc011001619240758001000a057c001844b04824e242d2803d004a209465689048033002c0758001000a057c001844b27121694008930f02c20e14131400b80160004002815f0866000c225868f04824e2434a85a5007a009400880470fce00648938ed505c6110c3229373003e006a00cc0050866002c000815f0006112c34782412712169401e8025002200746d08ed926e613e48e3812125b6396441290cb003240b200ec0050866011c3f388750fde4a5c005800102be000c22582412712169401e80250022110c322939f206a00dc2de826b254e4dcc8e3812100363b3474b94df11061a5c9ac8ed08037468c14b959080170004002815f0866000c225868f04824e2434a85a5007a00e401280111b323b4c88e912126e6508c1c591c702ca04840758037008e3f3c3f787e7252e20a48d19027273e08ac2de88831e890016001800108961a3c9c48695007200140058029008e1f9c43a801b22ee45aca6f82d080370004001844b2712001401480470fd621b4003868f04821a542d2803d004a004400e8def23023bfc9b983e909f2538c1da91c708e6048493a801a80530004001844b0482169401e8025002203ac324802911ba03cc66c8e09007751cc9b940298022192407580010006112c12085a5007a00944128cbd12090076005800707420004001844b2712001434a8011008e1f9c43a801d206a00a4b1b8ef329be0c82014c0030c9a008682694df206d0076000800308964e24002869500223be4b1b864d20b1002e00186970002112c9c480050d1e090434a85a5007a00e4012801d01ea011c3f38889001646046f1917723064dcc22183a7003f04848e3400b8002000c2259389000a007407a80470fda46e43f5886d0fce1a5c00383a1048200f401c802507d2068c0db8253033211cc2de801b003e37747f7800b1ce5007e000800308964e2400293cb1c5e000c000882511ba052c830401d80061a5c00380010d2a00e40088ef71df23c041f48c3f035a23744128e08803716f4001800108961a3c1208695007a00946f791811ff239ec005c08926e5001e000800308964e241e84005885a0f42001c00100720094008800708ae323c3ff82250d12513c00a800d001600141ff8401080610142138433085a11a48ac8ee91b8e44dc8af910d2c1e051c2478e6709e202bca5b83bd0c92000c0698fe310fe43042ea826d1116128c2388124800b002c0008007257204843ff8015007200440028cd11b7e371c27c815f0402006493a8d9709e202a465a40058002001c95c81210ffe003400a944f004a1a241128457007200449d09423003607d400e8021028e0ccc106805b02b2011c3f787e71032468c00f80cf2702001473291b51c41008600e801b03ea0004012800700164ae409087ff005e0054a278225002213c4109868d004203ac99a81908043191c0088047254e1fbc3f3874d1052468c0668eec803b006c0fa8001004a001c9d0838b289e0894a11800b257204843ff800d002a115c01c801122b23ba496d8e6723c20ccc0e5915101ee13c200dc00b000e000401294110036080492c401b804a001c00093a104460e2c11f82b1038a0894a08944f2846002c3ff802f2572115c01c8011003a191c00d805b0b36051c0b284f105ae03ac9fa8176803b002c0008007257204843ff800d002a1a24647803900224564774913722be3f8c96d83e70496399ca00910c80370004003802528221a24005801100363a640b78ee68037001c3468001289e089401294232742002c95c81210ffe003400a8457002249d400c84f1028e0ccc0ac8e61069639aa00cc0f305920f8c068400b8002001c95c81210ffe003400a944f004a1a241128c8f00720044698902f1d4e40fc82183092082) (q (ReplayFast.packedGroup 6 0x144c03280090006005c00583e507d200a400e86910022037c3439421006d002e289800900ca005c00580cd00064dec4348429074213bc013843f001d004e9f9803e801f00fc9f980d68017000c9bd88692346144c0048065002e112c012800b001e039c05580a50eaa060c090805506f20e0c22c9372801f000c9bd88690016004c21483a109de06ac008801b00aa0e240c180e500e610fc007401b80064dec43791b901fa1d54039401380ca047a007d3f300e1002e07d800326f621cc96680650016144c004801701aa542c025400b800606ac008842908ee4dec43791b909de14b43a181a90af6144c032959b0012112c096946d006204ec00183af004a002c38487030e0a0a7c09c815314e9002e95581050001002602f8003803e000c06c801f0006002c004879900f5002600f800300ee0024034800f018a002c06380110b4e432427883890209003e00f800300ee002480f80688013007c00180d9003e000c2198013010a03b403b803900f213e400580c70886010409581bd2a164b6c00483a30fde048400d8829253e085c08e400b803e000c03b80a7004a00ac062800f00d2002c020400f8872115cb0181070a0a0d0418b832b001e01841e1854f0c9e0262005c01f00060364323807700560314219812b087200e403c8013010a0304076834f0fde1f9c40c916f00360bc402d81fb25f20bbc005402b803e000c06c84570026021403b803900f210bc0158069006a006c01983ed21e604ac96d81210cfe014a01ac01f0006004c042802b00d203c406c8077007201e427780348057007c0018077007201e427780d90026021407d802b003600d61d1843f037a0102015c01f0006534c03b401f816a032c027868b0d22020402e8039012e032c015809326d201d427c83d1008a00d400f404f8072025c065802b01264da403a84f9008a007c21f83d10746112c0518025009e0894a278127028e024402a80ef0179013e065802b01264e1c0804045819600aca6f8092805700ac01c80b4805702d4065802b00664dfc179813d0cfe0202015c0cb016a028c01580b700ea03d404b84ef022900ae218809709de01148d180cb0896024409f80752682015c9c0812123a2013400f802b074645bc3e981eb009d04fe07d80b5012e13bc065946d0066045600f83a3087e0f4405ec1bd009d011605a88a50146032c01280390b4a025c02281152742046c1e880bd00220e640ae4045827e00cc00f8039012e13bc065808107a210bc02280110d220174121804e808b0f440408039012e2294466830b008a3f0a09fc0cb08960454026413d8072025c22180cb28da01d48cd82170896013409084ef0c960bcc21385e907a203d49ad8645052e3bf433841158fce10c405a812d00ea03d408a8046823b03649f68040802701dc02f80cb01b2004c08e817309e24a6c0e58305027a1fbc3a9929723d2010209ec0c50027047409e813f0025047694c811c827f09341239494823b047409ec05f0195047609e80c501b2016c005811d253601a407a8179008104f606c80c50016081c09e80f5253601a209ec03900f254243f691b90616082c00841398b461f42000c00123b5032600080c88047000401140b7800202da09bc001036504ce00083d8825f0004222412b8002104a093c00103cd0496000822c82470004172411f8002196208ec0010301046600091f0822f00040ab40958002025208ac0011589044e000832c8223000432b410d80022e02085c0010bed01560008054821300049ee405f8002017a081c00121710406000869a81f300046b240f780023582074c00119cd039e0008eba81cb000475a40e380023902070c0012149037e000908e81bb000485940db8002403206cc0012135035e0008f3681ab000485640d380023cd2068c0012155033e00090a0819b000479940cb800241e2063c0012139031600090948187000480340bf800242d205dc0011d7902d60008f2a8167000466240af800235aa056c0011acd02ae0008d5e815300046ad40a78002355a051c0011a95028600090a6813f000471d409d80023cc204dc001215d025e000907c8127000483d4091800238d2045c0011c7d02260008e0a810f000471e4085800238e2041c0011e710206000908280f7000434f40798002425a03bc0011e5d01d60008eb280e7000475f407180023a82036c0011d7101ae0008ec080d3000475b405d800241fa02dc0012131016600090a2809f0004800404b80024022021c001201501060009004807f000478a403d800238a201dc001211100de000909080530004845402780023cb2010c0011c6d007e0009076803b0004846401b8002421a00cc0011a9d002e0008fae800f00047824003800210d483683f52aaa3cc4a5d8f3309de10c41d783a901f60fdc2bd8003265a11cc29388ab259a03249b14003800210d483683f52aaa3cc41d783a901f6047403894bb1e66000c2de80271e0a073c79b40058002044c691400380020fd487686bb091e042c000843507ea1aec247844b092a000c3458311077e0034994906d23da083c34381df000a09442688069233619fc5bb8f8d1f121d2c798400580020fd49948003086a41b487686bb077e003424a8485091e1a2c8f6820f0d0e077c2258311234200941e692eb014e001408c87fb0a222a940058aad0e72) (ReplayFast.packedGroup 5 0x40ca348010802713bc05c80090b4a112c012801301d6043407a928f28ee02cc1bc8011037e24142be806b006219143bb88de802713bc21f800307ca10b400483a1037a003c86b956908e6004c02a8119187e00443488042802702e400485a5021e09c4b06808d0646006c1fd8194801f00242d2886f10e646e4966830b2a12004422d81188017001409395a70f8a4782002c005004d001e0798066800b00240028513000610b41d080d7000e020c00581e5009210fc007959110d24e1c8e080d2801f191c01f400b87360022003c0d7001200140018fc1270e034a002c02701ae02740018009000a002c3f387eb0fda21b48dc91c101a61a44008830b019a1634343808308a601fc203400580060f9421683a1022e03fc0028055019a13bc21f800f000e46dc0098868801f000c1d0957908e600fc13b90d68017000c2168113008d001607592c3022d00060058001000a01940048017019d0016002800100160024001800f018201249c38019003e026c7e080d0803f030406a80198012008c001400f8012003c01c813703c9003e00480cd26d2039a002c001005200e401340018016000401d8009270e0004005803b0012165c001842d000600240058001007610dc225801d000a006401280df0202470443992cd05da0154098812300c50016004843700060e842ce86910d16389400e812f006e037c1f091c10c8a232c21588692b2203941808118800300240008011000a00b40058003004a007c05480e10d2201640079569023621a4090812d23461924945806c803f00040088009000a000c1f2844b0d224da434586490266015400f807300ce036a00fc0550c92000c21683a102320bb40cc8253050e1f9c04a85cb08ea03dc07c80bf031202ea002c0010022002400186910d16034c0418fc101ad000600f80010016027406980050106407401f40058012165c21b800301d210b4225802501ae55a443992cd05da015409880c900c5000600f800b0012000c01285a50056089401980010152038421693a12ad20a0c43992cd05da015414681050216018a000c00b0066002400183e526d20004004944f044a112c012800480031924001842d00aa000414380db02e201ca019d44f044a00242258003004a02b402c9369028e192405d805500ce010a015c7990201007e3cc843f00060f942a9800b0012112c1d083fb003e10b404e868701c2028432282310eee01540158033024204b4324936d00d900ce00485a518ca02a422580250222013459d802f0ab60a3412b807c8057528ca918050803f4e1c004401b800602c48db80dc801f000c07083cf0141001600281468017))) (q (ReplayFast.packedGroup 3 0x2ac06780090006009434381bf01a21714092400780160014001842d00120e842d280b90026001c072803b01be03d400791c1003a1a1c3488037002257c41b540078012169405c8013000610b4225802507ca10fc00380a901c201b427c800d026a005c00a80f300aa06fc4829477014200c400881292336236c10b83ba802b038400183a10029005e0708003074203ac00ac1bd0185003605c80090b4a112c0018025009a01440ae8163002a0034017930500de03ac08782af02320a540474013825a09a2003c0090006112c009807301ea005c02a800701b5005e05780b90012169401c8025021e09c40df94772956) (q (ReplayFast.packedGroup 2 0x21a49f9803c801b00140008007010e000c010800b013e13bc21f83a101c6053401e400b80020014071800900020014010800307ca4e1c04585c5007a0804b1040078002001401c8088800b000c00483a1000a00e400580070052033c05583e5016e039c27980f501aa003404d8441037a012a006c03901aa) (ReplayFast.packedGroup 1 0x800926fe000c33f84488007000400483f102110006000800900060e8421680050042001c043843f0016027c277800d00221a4404580e32382)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38352 : (runProg 6 (evenMask 217) (s38352,get4 s38352 0) p38352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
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
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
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
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h71 h85 h108 h118 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u16 := (R u8 (R u6 (R u4 Z364 4) 6) 8)
  have u24 := (R u8 (R u6 (R u4 Z365 4) 6) 8)
  have u40 := (R u8 (R u6 (R u4 Z366 4) 6) 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s38352 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3443,(R (R Z7568 u24 24) u85 85),(R u1 Z9 1)⟩,⟨(R u6 Z1105 6),Z4568,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u37 Z1874 37),Z5501,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2632,Z7178,Z2632,Z2632⟩⟩,⟨⟨Z499,Z3661,(R (R Z7649 u24 24) u118 118),Z499⟩,⟨(R u91 Z1380 91),Z5073,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2143 u44 44),Z5829,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u120 Z2841 120),(R (R Z7295 u16 16) u24 24),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R Z694 u16 16),Z3866,Z7737,(R Z694 u16 16)⟩,⟨Z1516,Z5171,Z1516,Z1516⟩,⟨(R u101 Z2307 101),(R (R Z6338 u16 16) u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7396 u118 118),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z901,Z4284,(R Z7849 u118 118),Z901⟩,⟨Z1643,Z5383,Z1643,Z1643⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6503 u40 40),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3237,(R Z7478 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R Z7588 u85 85),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1182 71),Z4644,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z1899 101),Z5599,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2663,(R Z7207 u40 40),Z2663,Z2663⟩⟩,⟨⟨(R u91 Z550 91),Z3722,(R Z7673 u24 24),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),Z5093,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2168,(R Z6176 u16 16),Z2168,Z2168⟩,⟨(R u120 Z2910 120),(R (R Z7320 u24 24) u85 85),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z724,Z4064,Z7761,Z724⟩,⟨Z1538,Z5193,Z1538,Z1538⟩,⟨Z2345,(R (R Z6402 u24 24) u85 85),Z2345,Z2345⟩,⟨(R u108 Z3098 108),(R (R Z7419 u16 16) u85 85),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z932,Z4348,Z932,Z932⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5431,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2477,Z6564,Z2477,Z2477⟩,⟨Z3270,(R Z7496 u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3570,(R (R Z7608 u40 40) u85 85),(R u4 Z161 4)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4728,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1970 37),Z5715,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2697,(R (R Z7235 u24 24) u118 118),Z2697,Z2697⟩⟩,⟨⟨Z618,Z3783,(R Z7689 u40 40),Z618⟩,⟨(R u91 Z1430 91),Z5114,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2254 108),(R Z6236 u16 16),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2937 121),(R Z7341 u24 24),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4132,(R Z7788 u118 118),(R u71 Z768 71)⟩,⟨(R u27 Z1554 27),Z5305,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2371,(R Z6446 u85 85),Z2371,Z2371⟩,⟨Z3155,(R (R Z7436 u16 16) u40 40),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z982 91),Z4428,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1762,Z5461,Z1762,Z1762⟩,⟨Z2547,(R Z6614 u40 40),Z2547,Z2547⟩,⟨Z3303,Z7518,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3616,(R (R Z7631 u85 85) u118 118),(R u65 Z450 65)⟩,⟨Z1350,Z5012,Z1350,Z1350⟩,⟨(R u120 Z2054 120),Z5771,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R Z2775 u56 56),(R Z7266 u40 40),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R Z665 u69 69),Z3824,(R Z7711 u40 40),(R Z665 u69 69)⟩,⟨Z1500,Z5149,Z1500,Z1500⟩,⟨(R u108 Z2270 108),(R (R Z6298 u16 16) u85 85),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2954 57),Z7369,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4204,(R Z7813 u40 40),(R Z827 u72 72)⟩,⟨(R u91 Z1592 91),Z5342,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2402,(R Z6477 u24 24),Z2402,Z2402⟩,⟨Z3196,(R Z7455 u16 16),Z3196,Z3196⟩⟩,⟨⟨(R Z1039 u68 68),Z4496,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1818,Z5479,Z1818,Z1818⟩,⟨(R Z2589 u118 118),(R Z6690 u118 118),(R Z2589 u118 118),(R Z2589 u118 118)⟩,⟨Z3339,(R Z7542 u40 40),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3449,(R (R Z7573 u24 24) u85 85),(R u1 Z17 1)⟩,⟨(R u6 Z1115 6),Z4588,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u37 Z1882 37),Z5508,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2644,(R Z7185 u118 118),Z2644,Z2644⟩⟩,⟨⟨Z506,Z3668,(R Z7654 u24 24),Z506⟩,⟨(R u91 Z1384 91),Z5079,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2148,Z5840,Z2148,Z2148⟩,⟨(R u120 Z2892 120),(R (R Z7299 u16 16) u40 40),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z703,Z3875,(R Z7743 u40 40),Z703⟩,⟨Z1520,Z5176,Z1520,Z1520⟩,⟨(R u101 Z2316 101),(R Z6350 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7401 u16 16),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z909 u2 2),Z4304,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1648,Z5401,Z1648,Z1648⟩,⟨Z2463,Z6518,Z2463,Z2463⟩,⟨Z3251,(R (R Z7483 u16 16) u118 118),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3524,(R Z7593 u85 85),(R (R Z87 u68 68) u70 70)⟩,⟨(R Z1196 u85 85),Z4664,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1910 37),Z5641,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2672 u56 56),(R (R Z7215 u24 24) u85 85),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3747,(R Z7677 u24 24),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z5097,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2193 u44 44),(R Z6188 u24 24),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2918 57),(R Z7328 u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4080,Z7765,(R Z747 u16 16)⟩,⟨Z1542,Z5213,Z1542,Z1542⟩,⟨Z2352,(R Z6414 u85 85),Z2352,Z2352⟩,⟨(R u57 Z3112 57),(R (R Z7423 u16 16) u24 24),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z936,Z4368,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5441,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2485,Z6584,Z2485,Z2485⟩,⟨Z3277,(R Z7500 u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u71 Z343 71),Z3577,(R Z7618 u85 85),(R u71 Z343 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4906,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1987 101),Z5735,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u37 Z2712 37),Z7242,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z630,Z3792,(R Z7694 u118 118),Z630⟩,⟨Z1455,Z5127,Z1455,Z1455⟩,⟨(R u108 Z2258 108),Z6254,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2941 121),Z7347,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z806,Z4148,Z7793,Z806⟩,⟨(R u27 Z1564 27),Z5317,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2377,(R Z6454 u24 24),Z2377,Z2377⟩,⟨Z3169,(R (R Z7441 u16 16) u118 118),Z3169,Z3169⟩⟩,⟨⟨(R u4 Z1005 4),Z4444,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1773,Z5465,Z1773,Z1773⟩,⟨Z2557,(R Z6622 u40 40),Z2557,Z2557⟩,⟨(R u120 Z3307 120),Z7522,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨Z472,Z3632,(R (R Z7635 u24 24) u40 40),Z472⟩,⟨Z1354,Z5045,Z1354,Z1354⟩,⟨Z2086,Z5776,Z2086,Z2086⟩,⟨(R Z2779 u56 56),(R Z7270 u40 40),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3835,Z7722,(R Z670 u69 69)⟩,⟨Z1504,Z5154,Z1504,Z1504⟩,⟨(R u108 Z2274 108),(R Z6308 u16 16),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2974 121),(R (R Z7374 u40 40) u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4228,(R Z7817 u40 40),(R u1 Z836 1)⟩,⟨Z1606,Z5363,Z1606,Z1606⟩,⟨Z2415,(R (R Z6482 u24 24) u118 118),Z2415,Z2415⟩,⟨(R Z3205 u118 118),(R Z7459 u16 16),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1047,Z4516,Z1047,Z1047⟩,⟨(R u4 Z1834 4),Z5486,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2594,Z6698,Z2594,Z2594⟩,⟨Z3373,Z7553,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7578 u85 85),(R u65 Z22 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z4604,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u101 Z1889 101),Z5548,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2649,(R (R Z7194 u16 16) u40 40),Z2649,Z2649⟩⟩,⟨⟨Z510,Z3708,(R Z7658 u24 24),Z510⟩,⟨(R u91 Z1389 91),Z5085,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2155 108),Z5850,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u120 Z2902 120),(R (R Z7304 u16 16) u118 118),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z710,Z3880,(R Z7747 u40 40),Z710⟩,⟨Z1530,Z5181,Z1530,Z1530⟩,⟨Z2325,Z6366,Z2325,Z2325⟩,⟨(R Z3075 u44 44),(R Z7407 u16 16),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z920,Z4320,Z920,Z920⟩,⟨Z1652,Z5407,Z1652,Z1652⟩,⟨(R u108 Z2468 108),Z6534,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3259,(R (R Z7487 u16 16) u118 118),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3538,(R Z7599 u85 85),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1232,Z4676,Z1232,Z1232⟩,⟨(R u37 (R u6 Z1914 6) 37),Z5670,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨(R u120 Z2680 120),(R Z7225 u85 85),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z592,Z3754,(R Z7681 u24 24),Z592⟩,⟨(R u91 Z1422 91),Z5105,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2198 108),Z6200,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2929 57),(R Z7332 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z754,Z4096,(R Z7770 u40 40),Z754⟩,⟨Z1546,Z5220,Z1546,Z1546⟩,⟨Z2356,(R (R Z6420 u40 40) u85 85),Z2356,Z2356⟩,⟨(R u121 Z3136 121),(R (R Z7428 u16 16) u24 24),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z964 91),Z4392,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1726,Z5445,Z1726,Z1726⟩,⟨(R u121 Z2516 121),(R Z6592 u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3292 120),(R Z7506 u24 24),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),Z3591,(R Z7623 u85 85),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨Z1324,Z4916,Z1324,Z1324⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5744,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u101 Z2740 101),Z7251,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z642 u5 5),Z3813,Z7699,(R Z642 u5 5)⟩,⟨Z1476,Z5132,Z1476,Z1476⟩,⟨(R u108 Z2262 108),(R Z6264 u40 40),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2946,Z7356,Z2946,Z2946⟩⟩,⟨⟨Z813,Z4164,(R (R Z7805 u40 40) u118 118),Z813⟩,⟨(R u27 Z1571 27),Z5321,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2381,(R (R Z6461 u24 24) u40 40),Z2381,Z2381⟩,⟨Z3175,(R (R Z7445 u16 16) u40 40),Z3175,Z3175⟩⟩,⟨⟨Z1022,Z4464,Z1022,Z1022⟩,⟨Z1788,Z5470,Z1788,Z1788⟩,⟨Z2565,Z6660,Z2565,Z2565⟩,⟨Z3313,Z7527,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z481 u2 2),Z3639,(R (R Z7640 u24 24) u118 118),(R Z481 u2 2)⟩,⟨Z1358,Z5063,Z1358,Z1358⟩,⟨Z2112,Z5781,Z2112,Z2112⟩,⟨(R Z2829 u56 56),Z7283,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z678,Z3854,(R Z7727 u118 118),Z678⟩,⟨Z1508,Z5159,Z1508,Z1508⟩,⟨(R u37 Z2281 37),(R (R Z6318 u16 16) u40 40),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2978 121),Z7384,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4252,Z7838,(R u65 Z866 65)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5372,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2430,(R Z6491 u24 24),Z2430,Z2430⟩,⟨(R Z3209 u118 118),(R (R Z7464 u16 16) u40 40),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R Z1066 u5 5),Z4532,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u108 Z1849 108),Z5491,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2616,(R Z6706 u118 118),Z2616,Z2616⟩,⟨Z3380,Z7560,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R Z7584 u85 85),(R u65 Z27 65)⟩,⟨(R (R Z1169 u7 7) u24 24),Z4624,(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨(R u101 Z1894 101),Z5574,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2656,(R (R Z7199 u16 16) u118 118),Z2656,Z2656⟩⟩,⟨⟨(R u27 Z522 27),Z3715,(R (R Z7663 u24 24) u40 40),(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),Z5089,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2159 108),Z5860,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u120 (R Z2906 u118 118) 120),(R Z7312 u40 40),(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨(R Z719 u70 70),Z3885,Z7757,(R Z719 u70 70)⟩,⟨Z1534,Z5186,Z1534,Z1534⟩,⟨Z2336,Z6388,Z2336,Z2336⟩,⟨(R u108 Z3092 108),(R (R Z7414 u16 16) u85 85),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z927,Z4336,Z927,Z927⟩,⟨Z1656,Z5415,Z1656,Z1656⟩,⟨(R u108 Z2473 108),Z6552,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3264,(R Z7491 u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3564,(R Z7603 u85 85),(R u4 Z149 4)⟩,⟨(R u120 Z1240 120),Z4700,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z1936 101),Z5700,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2688,(R (R Z7230 u24 24) u40 40),Z2688,Z2688⟩⟩,⟨⟨(R u108 Z604 108),Z3762,(R (R Z7685 u24 24) u118 118),(R u108 Z604 108)⟩,⟨(R u91 Z1426 91),Z5109,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2250 108),Z6220,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2933 121),(R Z7337 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z760,Z4116,(R Z7774 u40 40),Z760⟩,⟨Z1550,Z5275,Z1550,Z1550⟩,⟨Z2367,(R (R Z6438 u85 85) u118 118),Z2367,Z2367⟩,⟨(R u121 Z3143 121),(R (R Z7432 u16 16) u24 24),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z973 91),Z4412,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1750,Z5452,Z1750,Z1750⟩,⟨(R u121 Z2532 121),(R Z6606 u40 40),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3297,(R Z7511 u24 24),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3596,(R (R Z7627 u85 85) u118 118),(R u65 Z434 65)⟩,⟨Z1344,Z4980,Z1344,Z1344⟩,⟨(R u120 Z2043 120),Z5759,(R u120 Z2043 120),(R u120 Z2043 120)⟩,⟨Z2762,Z7255,Z2762,Z2762⟩⟩,⟨⟨Z648,Z3818,(R Z7707 u40 40),Z648⟩,⟨(R Z1495 u85 85),Z5137,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2266 108),(R Z6284 u118 118),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2950 57),Z7360,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z822,Z4184,(R (R Z7809 u40 40) u118 118),Z822⟩,⟨(R u91 Z1585 91),Z5326,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2389,(R Z6470 u24 24),Z2389,Z2389⟩,⟨Z3183,(R (R Z7450 u16 16) u118 118),Z3183,Z3183⟩⟩,⟨⟨Z1033,Z4480,Z1033,Z1033⟩,⟨Z1812,Z5474,Z1812,Z1812⟩,⟨Z2582,Z6676,Z2582,Z2582⟩,⟨Z3327,Z7535,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z491,Z3645,(R (R Z7644 u24 24) u40 40),Z491⟩,⟨(R u27 Z1372 27),Z5067,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2138 u44 44),Z5788,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u120 Z2836 120),Z7289,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u6 Z688 6),Z3861,(R Z7731 u118 118),(R u6 Z688 6)⟩,⟨Z1512,Z5164,Z1512,Z1512⟩,⟨(R u37 Z2291 37),(R Z6328 u16 16),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2982 121),(R Z7392 u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z892,Z4268,Z7844,Z892⟩,⟨Z1635,Z5377,Z1635,Z1635⟩,⟨Z2434,Z6496,Z2434,Z2434⟩,⟨Z3220,(R Z7474 u16 16),Z3220,Z3220⟩⟩,⟨⟨(R u6 Z1101 6),Z4552,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u108 Z1858 108),Z5496,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2623,(R Z7173 u16 16),Z2623,Z2623⟩,⟨Z3433,(R Z7564 u118 118),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3445,(R (R Z7569 u24 24) u85 85),(R u1 Z10 1)⟩,⟨(R u6 Z1112 6),Z4572,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u37 Z1875 37),Z5502,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2639,Z7179,Z2639,Z2639⟩⟩,⟨⟨Z501,Z3663,(R Z7650 u24 24),Z501⟩,⟨(R u91 Z1381 91),Z5074,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2144 108),Z5835,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2858,(R Z7296 u16 16),Z2858,Z2858⟩⟩,⟨⟨Z698,Z3868,(R Z7738 u118 118),Z698⟩,⟨Z1517,Z5172,Z1517,Z1517⟩,⟨(R u101 Z2310 101),(R (R Z6340 u16 16) u118 118),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7398 u16 16) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z904 u2 2),Z4288,(R Z7850 u118 118),(R Z904 u2 2)⟩,⟨Z1644,Z5387,Z1644,Z1644⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z6504 u40 40),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3240,(R Z7479 u16 16),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3515,(R (R Z7589 u40 40) u85 85),(R u65 Z69 65)⟩,⟨(R u71 Z1184 71),Z4648,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1901 101),Z5602,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2667,Z7209,Z2667,Z2667⟩⟩,⟨⟨(R u91 Z554 91),Z3724,(R Z7674 u24 24),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z5094,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2170,Z6178,Z2170,Z2170⟩,⟨(R u120 (R Z2911 u118 118) 120),(R Z7322 u85 85),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨Z737,Z4068,Z7762,Z737⟩,⟨Z1539,Z5198,Z1539,Z1539⟩,⟨Z2348,(R (R Z6404 u24 24) u85 85),Z2348,Z2348⟩,⟨Z3100,(R (R (R Z7420 u16 16) u85 85) u118 118),Z3100,Z3100⟩⟩,⟨⟨Z933,Z4352,Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5432,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2478 108),(R Z6570 u40 40),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3271,(R Z7497 u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z3572,(R (R (R Z7609 u40 40) u85 85) u118 118),(R u4 (R Z165 u2 2) 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4731,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1972 37),Z5716,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2700,(R Z7237 u24 24),Z2700,Z2700⟩⟩,⟨⟨Z621,Z3784,Z7691,Z621⟩,⟨Z1446,Z5115,Z1446,Z1446⟩,⟨(R u108 Z2255 108),(R Z6246 u24 24),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2938 121),(R Z7342 u24 24),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u71 Z770 71),Z4136,Z7790,(R u71 Z770 71)⟩,⟨(R u27 Z1558 27),Z5310,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2374,(R Z6448 u85 85),Z2374,Z2374⟩,⟨Z3158,(R Z7438 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z985,Z4432,Z985,Z985⟩,⟨Z1763,Z5462,Z1763,Z1763⟩,⟨Z2548,(R Z6616 u40 40),Z2548,Z2548⟩,⟨(R u120 Z3304 120),(R Z7519 u118 118),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z455,Z3618,(R Z7632 u85 85),Z455⟩,⟨Z1351,Z5014,Z1351,Z1351⟩,⟨(R Z2059 u72 72),Z5772,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R Z2776 u56 56),(R Z7267 u40 40),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R Z666 u69 69),Z3825,Z7719,(R Z666 u69 69)⟩,⟨Z1501,Z5150,Z1501,Z1501⟩,⟨(R u108 Z2271 108),(R (R Z6300 u16 16) u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2955 57),(R Z7371 u40 40),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4208,(R Z7814 u40 40),(R Z828 u72 72)⟩,⟨(R u91 Z1596 91),Z5356,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2403,(R Z6478 u24 24),Z2403,Z2403⟩,⟨Z3197,(R Z7456 u16 16),Z3197,Z3197⟩⟩,⟨⟨(R Z1040 u68 68),Z4504,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1821,Z5480,Z1821,Z1821⟩,⟨(R Z2590 u118 118),(R Z6692 u118 118),(R Z2590 u118 118),(R Z2590 u118 118)⟩,⟨Z3341,(R (R Z7543 u40 40) u118 118),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3456,(R (R Z7574 u24 24) u85 85),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z1117 u24 24),Z4592,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u37 Z1883 37),Z5529,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2645,(R (R Z7190 u16 16) u24 24),Z2645,Z2645⟩⟩,⟨⟨Z507,Z3670,(R Z7655 u24 24),Z507⟩,⟨(R u91 Z1385 91),Z5081,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2150,Z5841,Z2150,Z2150⟩,⟨(R u120 Z2893 120),(R Z7301 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z704,Z3876,(R Z7744 u40 40),Z704⟩,⟨Z1527,Z5177,Z1527,Z1527⟩,⟨(R u101 Z2317 101),(R Z6354 u24 24),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,(R Z7402 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z911,Z4308,Z911,Z911⟩,⟨Z1649,Z5403,Z1649,Z1649⟩,⟨Z2465,Z6520,Z2465,Z2465⟩,⟨Z3253,(R Z7484 u16 16),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z88,Z3525,(R (R Z7594 u85 85) u118 118),Z88⟩,⟨Z1228,Z4668,Z1228,Z1228⟩,⟨(R u37 Z1911 37),Z5661,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2674 120),(R Z7217 u85 85),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z560,Z3749,(R Z7678 u24 24),Z560⟩,⟨(R u27 Z1403 27),Z5099,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2194 u44 44),Z6194,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2924 57),(R (R Z7329 u85 85) u118 118),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4084,(R Z7766 u118 118),(R (R Z749 u7 7) u16 16)⟩,⟨Z1543,Z5214,Z1543,Z1543⟩,⟨Z2353,(R Z6416 u85 85),Z2353,Z2353⟩,⟨(R u57 Z3117 57),(R (R Z7424 u16 16) u24 24),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u27 Z941 27),Z4380,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5442,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2488,Z6586,Z2488,Z2488⟩,⟨Z3280,(R Z7501 u24 24),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3578,(R Z7619 u85 85),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4910,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z5736,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨(R u37 Z2714 37),Z7244,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z634,Z3799,Z7695,Z634⟩,⟨Z1468,Z5128,Z1468,Z1468⟩,⟨(R u108 Z2259 108),Z6256,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2942 121),Z7349,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z807,Z4152,(R Z7795 u118 118),Z807⟩,⟨(R u27 Z1565 27),Z5318,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2378,(R Z6456 u24 24),Z2378,Z2378⟩,⟨Z3172,(R Z7442 u16 16),Z3172,Z3172⟩⟩,⟨⟨(R Z1011 u24 24),Z4448,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1775,Z5466,Z1775,Z1775⟩,⟨Z2558,(R Z6624 u40 40),Z2558,Z2558⟩,⟨(R u120 Z3308 120),(R Z7523 u40 40),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨Z475,Z3633,(R Z7637 u24 24),Z475⟩,⟨Z1355,Z5056,Z1355,Z1355⟩,⟨(R u121 Z2093 121),Z5777,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,(R Z7271 u40 40),Z2806,Z2806⟩⟩,⟨⟨Z671,Z3839,Z7723,Z671⟩,⟨Z1505,Z5155,Z1505,Z1505⟩,⟨(R u108 Z2275 108),(R Z6312 u16 16),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2975 121),(R Z7375 u40 40),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u1 Z842 1),Z4232,(R Z7834 u118 118),(R u1 Z842 1)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5366,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2418,(R (R Z6484 u24 24) u118 118),Z2418,Z2418⟩,⟨(R Z3206 u118 118),(R Z7460 u16 16),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1060,Z4520,Z1060,Z1060⟩,⟨Z1845,Z5487,Z1845,Z1845⟩,⟨Z2598,Z6700,Z2598,Z2598⟩,⟨Z3375,(R Z7554 u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R Z7579 u85 85),(R u65 Z23 65)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z4612,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u101 Z1890 101),Z5550,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2650,(R Z7196 u16 16),Z2650,Z2650⟩⟩,⟨⟨Z511,Z3710,(R Z7659 u24 24),Z511⟩,⟨(R u91 Z1390 91),Z5086,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2156 108),Z5851,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u120 Z2903 120),(R Z7305 u16 16),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z713,Z3881,Z7754,Z713⟩,⟨Z1531,Z5182,Z1531,Z1531⟩,⟨Z2329,(R Z6370 u40 40),Z2329,Z2329⟩,⟨(R Z3076 u44 44),(R (R Z7408 u16 16) u118 118),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z922,Z4324,Z922,Z922⟩,⟨Z1653,Z5409,Z1653,Z1653⟩,⟨Z2470,Z6536,Z2470,Z2470⟩,⟨Z3260,(R Z7488 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3539,(R Z7600 u85 85),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 Z1234 120),Z4684,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 (R u6 Z1915 6) 37),Z5671,(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨(R u120 Z2684 120),(R Z7227 u24 24),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3756,(R (R Z7682 u24 24) u118 118),(R u108 Z595 108)⟩,⟨(R u91 Z1423 91),Z5106,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2201 108),(R Z6202 u40 40),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2930 121),(R Z7333 u24 24),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u71 Z755 71),Z4100,(R Z7771 u40 40),(R u71 Z755 71)⟩,⟨Z1547,Z5221,Z1547,Z1547⟩,⟨Z2362,(R Z6432 u85 85),Z2362,Z2362⟩,⟨(R u121 Z3137 121),(R (R Z7429 u16 16) u24 24),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z967 91),Z4396,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1734 u2 2),Z5447,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u121 Z2519 121),Z6596,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3293,(R Z7507 u24 24),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z3593,(R (R Z7624 u85 85) u118 118),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1329,Z4919,Z1329,Z1329⟩,⟨(R u101 Z1998 101),Z5754,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2748 u85 85) u118 118),Z7252,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨(R Z643 u5 5),Z3814,(R Z7702 u118 118),(R Z643 u5 5)⟩,⟨Z1483,Z5133,Z1483,Z1483⟩,⟨(R u108 Z2263 108),Z6272,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2947 57),Z7357,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z815,Z4168,(R Z7806 u40 40),Z815⟩,⟨(R u27 Z1572 27),Z5322,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2382,(R (R Z6462 u24 24) u40 40),Z2382,Z2382⟩,⟨Z3178,(R Z7447 u16 16),Z3178,Z3178⟩⟩,⟨⟨Z1026,Z4468,Z1026,Z1026⟩,⟨Z1799,Z5471,Z1799,Z1799⟩,⟨Z2570,Z6666,Z2570,Z2570⟩,⟨Z3317,(R Z7528 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z484 u2 2),Z3641,(R Z7641 u24 24),(R Z484 u2 2)⟩,⟨(R u27 Z1363 27),Z5064,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2117,Z5782,Z2117,Z2117⟩,⟨(R Z2830 u56 56),(R Z7284 u118 118),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u6 Z679 6),Z3858,Z7728,(R u6 Z679 6)⟩,⟨Z1509,Z5160,Z1509,Z1509⟩,⟨(R u37 Z2285 37),(R (R Z6319 u16 16) u40 40),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2979 121),(R Z7385 u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4256,Z7839,(R Z878 u85 85)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5373,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2431,(R Z6492 u24 24),Z2431,Z2431⟩,⟨(R Z3210 u118 118),(R (R (R Z7465 u16 16) u40 40) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z1067 u5 5),Z4536,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u108 Z1852 108),Z5492,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2618,(R Z6708 u118 118),Z2618,Z2618⟩,⟨Z3415,(R Z7561 u118 118),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3496,(R (R Z7585 u85 85) u118 118),(R u65 Z31 65)⟩,⟨(R Z1170 u24 24),Z4628,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u101 Z1895 101),Z5576,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2657,(R Z7200 u16 16),Z2657,Z2657⟩⟩,⟨⟨(R u27 Z531 27),Z3716,(R (R (R Z7664 u24 24) u40 40) u118 118),(R u27 Z531 27)⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨Z2160,Z5861,Z2160,Z2160⟩,⟨(R u120 (R Z2907 u118 118) 120),Z7316,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨(R Z721 u70 70),Z3886,Z7758,(R Z721 u70 70)⟩,⟨Z1535,Z5190,Z1535,Z1535⟩,⟨Z2339,(R Z6390 u118 118),Z2339,Z2339⟩,⟨(R u108 Z3094 108),(R (R (R Z7415 u16 16) u40 40) u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z929,Z4340,Z929,Z929⟩,⟨Z1657,Z5417,Z1657,Z1657⟩,⟨(R u108 Z2474 108),Z6554,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3265,(R Z7492 u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3566,(R Z7604 u85 85),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u120 Z1242 120),Z4704,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R (R Z1957 u70 70) u118 118),Z5705,(R (R Z1957 u70 70) u118 118),(R (R Z1957 u70 70) u118 118)⟩,⟨(R u120 Z2690 120),(R Z7232 u24 24),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u108 Z607 108),Z3763,(R (R Z7686 u24 24) u118 118),(R u108 Z607 108)⟩,⟨(R u91 Z1427 91),Z5110,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2251 108),(R Z6222 u118 118),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2934 121),(R Z7338 u24 24),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4120,(R Z7775 u40 40),(R u71 Z761 71)⟩,⟨Z1551,Z5276,Z1551,Z1551⟩,⟨Z2368,(R (R Z6440 u85 85) u118 118),Z2368,Z2368⟩,⟨(R u121 Z3144 121),(R (R Z7433 u16 16) u24 24),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z977 91),Z4416,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1759,Z5454,Z1759,Z1759⟩,⟨Z2537,(R Z6608 u40 40),Z2537,Z2537⟩,⟨(R u120 Z3298 120),Z7512,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3613,(R Z7628 u85 85),(R u65 Z437 65)⟩,⟨Z1345,Z4981,Z1345,Z1345⟩,⟨(R u120 Z2045 120),Z5760,(R u120 Z2045 120),(R u120 Z2045 120)⟩,⟨Z2770,(R Z7257 u40 40),Z2770,Z2770⟩⟩,⟨⟨Z650,Z3820,(R Z7708 u40 40),Z650⟩,⟨Z1496,Z5139,Z1496,Z1496⟩,⟨(R u108 Z2267 108),Z6286,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2951 57),(R Z7362 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4188,(R Z7810 u40 40),(R Z824 u72 72)⟩,⟨(R u91 Z1586 91),Z5330,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2392,(R Z6472 u24 24),Z2392,Z2392⟩,⟨Z3187,(R Z7451 u16 16),Z3187,Z3187⟩⟩,⟨⟨(R Z1036 u68 68),Z4484,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1813,Z5475,Z1813,Z1813⟩,⟨Z2583,(R Z6678 u118 118),Z2583,Z2583⟩,⟨Z3328,Z7538,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z495,Z3647,(R Z7646 u24 24),Z495⟩,⟨(R u27 Z1377 27),Z5070,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2139 u44 44),Z5796,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u120 Z2837 120),(R Z7290 u118 118),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u6 Z689 6),Z3862,Z7732,(R u6 Z689 6)⟩,⟨Z1513,Z5165,Z1513,Z1513⟩,⟨(R u37 Z2294 37),(R Z6332 u16 16),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7393,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z894,Z4272,Z7845,Z894⟩,⟨Z1640,Z5379,Z1640,Z1640⟩,⟨Z2435,Z6498,Z2435,Z2435⟩,⟨Z3233,(R Z7475 u16 16),Z3233,Z3233⟩⟩,⟨⟨Z1102,Z4556,Z1102,Z1102⟩,⟨(R u108 Z1861 108),Z5497,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2624,Z7174,Z2624,Z2624⟩,⟨Z3437,(R Z7565 u118 118),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R (R (R Z7570 u24 24) u40 40) u85 85),(R u1 Z15 1)⟩,⟨Z1113,Z4580,Z1113,Z1113⟩,⟨(R u37 Z1876 37),Z5506,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2641,(R Z7180 u40 40),Z2641,Z2641⟩⟩,⟨⟨Z504,Z3665,(R Z7651 u24 24),Z504⟩,⟨(R u91 Z1382 91),Z5076,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2145 108),Z5837,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u120 Z2890 120),(R Z7297 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z700,Z3873,Z7740,Z700⟩,⟨Z1518,Z5173,Z1518,Z1518⟩,⟨(R u101 Z2311 101),(R Z6344 u16 16),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7399 u16 16) u24 24),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z906 u2 2),Z4292,Z7851,(R Z906 u2 2)⟩,⟨Z1646,Z5388,Z1646,Z1646⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z6510,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3245,(R (R Z7480 u16 16) u118 118),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R Z7591 u85 85),(R u65 Z70 65)⟩,⟨(R u71 Z1193 71),Z4652,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5606,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2668 u56 56),Z7211,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3742,(R (R Z7675 u24 24) u118 118),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),Z5095,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2181,Z6180,Z2181,Z2181⟩,⟨(R u57 Z2915 57),(R Z7323 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z4072,(R Z7763 u118 118),(R (R Z745 u7 7) u16 16)⟩,⟨Z1540,Z5206,Z1540,Z1540⟩,⟨Z2350,(R Z6406 u85 85),Z2350,Z2350⟩,⟨Z3105,(R (R Z7421 u16 16) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z934,Z4360,Z934,Z934⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5436,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u108 Z2479 108),(R Z6572 u40 40),(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3274,(R (R Z7498 u85 85) u118 118),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3574,(R (R Z7610 u40 40) u85 85),(R u8 (R u6 Z261 6) 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4732,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1985 101),Z5732,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u37 Z2703 37),Z7238,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z624,Z3786,Z7692,Z624⟩,⟨Z1447,Z5116,Z1447,Z1447⟩,⟨(R u108 Z2256 108),(R Z6248 u24 24),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2939 121),Z7343,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z773,Z4140,(R Z7791 u118 118),Z773⟩,⟨(R u27 Z1559 27),Z5312,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2375,(R Z6450 u24 24),Z2375,Z2375⟩,⟨Z3160,(R Z7439 u16 16),Z3160,Z3160⟩⟩,⟨⟨Z989,Z4436,Z989,Z989⟩,⟨Z1765,Z5463,Z1765,Z1765⟩,⟨Z2553,(R (R Z6618 u40 40) u118 118),Z2553,Z2553⟩,⟨(R u120 Z3305 120),Z7520,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨Z459,Z3619,(R Z7633 u24 24),Z459⟩,⟨Z1352,Z5019,Z1352,Z1352⟩,⟨(R u57 Z2067 57),Z5773,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2777 u56 56),(R Z7268 u40 40),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R Z668 u69 69),Z3830,(R Z7720 u118 118),(R Z668 u69 69)⟩,⟨Z1502,Z5151,Z1502,Z1502⟩,⟨(R u108 Z2272 108),(R (R Z6302 u16 16) u24 24),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2956 57),(R Z7372 u40 40),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4212,(R (R Z7815 u40 40) u118 118),(R Z829 u72 72)⟩,⟨(R u91 Z1597 91),Z5360,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2406,(R Z6479 u24 24),Z2406,Z2406⟩,⟨Z3200,(R Z7457 u16 16),Z3200,Z3200⟩⟩,⟨⟨(R Z1041 u68 68),Z4508,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u4 Z1822 4),Z5481,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2592 u118 118),Z6694,(R Z2592 u118 118),(R Z2592 u118 118)⟩,⟨Z3351,(R Z7544 u40 40),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R (R (R Z7575 u24 24) u85 85) u118 118),(R u65 Z19 65)⟩,⟨Z1132,Z4596,Z1132,Z1132⟩,⟨(R u37 Z1885 37),Z5530,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2646,(R Z7191 u16 16),Z2646,Z2646⟩⟩,⟨⟨Z508,Z3697,(R Z7656 u24 24),Z508⟩,⟨(R u91 Z1387 91),Z5082,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2152,Z5844,Z2152,Z2152⟩,⟨(R u120 Z2894 120),(R Z7302 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z707,Z3878,(R (R Z7745 u40 40) u118 118),Z707⟩,⟨Z1528,Z5178,Z1528,Z1528⟩,⟨(R u101 Z2320 101),Z6362,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3073 u44 44),(R (R Z7403 u16 16) u40 40),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z914,Z4312,Z914,Z914⟩,⟨Z1650,Z5405,Z1650,Z1650⟩,⟨(R u108 Z2466 108),(R Z6522 u118 118),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3257,(R Z7485 u16 16),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3530,(R Z7595 u85 85),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1229,Z4671,Z1229,Z1229⟩,⟨(R u37 (R u6 Z1912 6) 37),Z5665,(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨(R u120 Z2678 120),(R (R Z7219 u40 40) u85 85),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z565,Z3750,(R (R Z7679 u24 24) u118 118),Z565⟩,⟨(R u27 Z1404 27),Z5100,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2195 u44 44),Z6196,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2925 57),(R Z7330 u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u71 Z752 71),Z4088,(R Z7767 u118 118),(R u71 Z752 71)⟩,⟨Z1544,Z5215,Z1544,Z1544⟩,⟨Z2354,(R (R Z6417 u40 40) u85 85),Z2354,Z2354⟩,⟨(R u57 Z3118 57),(R (R Z7425 u16 16) u24 24),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z945 27),Z4384,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5443,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2490 57),Z6588,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3283,(R Z7502 u24 24),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z348 u69 69) 71) u72 72),Z3579,(R (R Z7620 u85 85) u118 118),(R (R u71 (R Z348 u69 69) 71) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4911,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1995 101),Z5737,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 Z2716 37),Z7248,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z639 u5 5),Z3810,Z7696,(R Z639 u5 5)⟩,⟨Z1469,Z5129,Z1469,Z1469⟩,⟨(R u108 Z2260 108),Z6260,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2943 121),Z7353,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z809,Z4156,(R Z7803 u40 40),Z809⟩,⟨(R u27 Z1566 27),Z5319,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2379,(R Z6458 u24 24),Z2379,Z2379⟩,⟨Z3173,(R Z7443 u16 16),Z3173,Z3173⟩⟩,⟨⟨Z1016,Z4452,Z1016,Z1016⟩,⟨Z1786,Z5467,Z1786,Z1786⟩,⟨Z2560,(R Z6626 u40 40),Z2560,Z2560⟩,⟨Z3309,Z7525,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z478,Z3635,(R Z7638 u24 24),Z478⟩,⟨Z1356,Z5058,Z1356,Z1356⟩,⟨(R u121 Z2100 121),Z5778,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2824,Z7279,Z2824,Z2824⟩⟩,⟨⟨(R u6 Z676 6),Z3840,(R Z7724 u118 118),(R u6 Z676 6)⟩,⟨Z1506,Z5156,Z1506,Z1506⟩,⟨Z2276,(R Z6316 u16 16),Z2276,Z2276⟩,⟨(R u121 Z2976 121),(R Z7376 u40 40),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z849 1),Z4244,Z7836,(R u1 Z849 1)⟩,⟨(R Z1628 u24 24),Z5370,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2427,(R Z6486 u24 24),Z2427,Z2427⟩,⟨Z3207,(R (R Z7462 u16 16) u40 40),Z3207,Z3207⟩⟩,⟨⟨(R Z1063 u5 5),Z4524,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u108 Z1846 108),Z5488,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2600,(R Z6702 u118 118),Z2600,Z2600⟩,⟨Z3376,Z7557,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R (R Z7580 u40 40) u85 85),(R u65 Z25 65)⟩,⟨(R (R Z1147 u70 70) u118 118),Z4616,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u101 Z1891 101),Z5564,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2651,(R Z7197 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z512,Z3712,(R (R Z7661 u24 24) u40 40),Z512⟩,⟨(R u91 Z1391 91),Z5087,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2157 108),Z5852,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u120 Z2904 120),(R Z7306 u16 16),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z716,Z3882,Z7755,Z716⟩,⟨Z1532,Z5184,Z1532,Z1532⟩,⟨Z2332,(R Z6372 u40 40),Z2332,Z2332⟩,⟨(R Z3077 u44 44),(R (R (R Z7411 u16 16) u24 24) u85 85),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z923,Z4328,Z923,Z923⟩,⟨Z1654,Z5410,Z1654,Z1654⟩,⟨Z2471,(R Z6538 u40 40),Z2471,Z2471⟩,⟨Z3262,(R (R Z7489 u24 24) u85 85),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R Z7601 u85 85),(R u65 Z129 65)⟩,⟨(R u120 Z1236 120),Z4688,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 Z1932 101),Z5685,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u120 Z2685 120),(R Z7228 u24 24),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u108 Z598 108),Z3758,(R Z7683 u24 24),(R u108 Z598 108)⟩,⟨(R u91 Z1424 91),Z5107,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2205 108),(R Z6204 u40 40),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2931 121),(R Z7334 u24 24),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u71 Z758 71),Z4104,(R Z7772 u40 40),(R u71 Z758 71)⟩,⟨Z1548,Z5233,Z1548,Z1548⟩,⟨Z2365,(R Z6434 u85 85),Z2365,Z2365⟩,⟨(R u121 Z3138 121),(R (R Z7430 u16 16) u24 24),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z970 91),Z4400,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1735 u2 2),Z5448,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u121 Z2525 121),Z6598,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3294,(R Z7508 u24 24),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z406,Z3594,(R Z7625 u85 85),Z406⟩,⟨Z1330,Z4937,Z1330,Z1330⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5755,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2758,Z7253,Z2758,Z2758⟩⟩,⟨⟨Z645,Z3816,Z7704,Z645⟩,⟨Z1489,Z5135,Z1489,Z1489⟩,⟨(R u108 Z2264 108),Z6276,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2948 57),Z7358,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z816,Z4172,(R Z7807 u40 40),Z816⟩,⟨(R u91 Z1580 91),Z5324,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2383,(R (R Z6463 u24 24) u40 40),Z2383,Z2383⟩,⟨Z3180,(R Z7448 u16 16),Z3180,Z3180⟩⟩,⟨⟨Z1028,Z4472,Z1028,Z1028⟩,⟨Z1801,Z5472,Z1801,Z1801⟩,⟨Z2577,Z6672,Z2577,Z2577⟩,⟨Z3321,Z7530,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z485 u2 2),Z3642,(R Z7642 u24 24),(R Z485 u2 2)⟩,⟨(R u27 Z1365 27),Z5065,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2126,Z5786,Z2126,Z2126⟩,⟨(R Z2831 u56 56),(R Z7287 u118 118),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u6 Z680 6),Z3859,Z7729,(R u6 Z680 6)⟩,⟨Z1510,Z5162,Z1510,Z1510⟩,⟨(R u37 Z2287 37),(R (R Z6320 u16 16) u40 40),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2980 121),Z7388,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z883,Z4260,(R Z7841 u118 118),Z883⟩,⟨(R (R Z1632 u16 16) u24 24),Z5375,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2432,Z6493,Z2432,Z2432⟩,⟨Z3211,(R (R Z7466 u16 16) u40 40),Z3211,Z3211⟩⟩,⟨⟨Z1095,Z4544,Z1095,Z1095⟩,⟨(R u108 Z1855 108),Z5493,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2619,Z6710,Z2619,Z2619⟩,⟨Z3417,Z7562,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3508,(R Z7586 u85 85),(R u65 Z32 65)⟩,⟨(R (R Z1173 u7 7) u24 24),Z4632,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u101 Z1896 101),Z5587,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2661,(R Z7203 u24 24),Z2661,Z2661⟩⟩,⟨⟨(R u91 Z544 91),Z3718,(R (R Z7665 u24 24) u40 40),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),Z5091,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2161,Z5862,Z2161,Z2161⟩,⟨(R u120 (R Z2908 u118 118) 120),(R Z7317 u118 118),(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R Z722 u70 70),Z4052,Z7759,(R Z722 u70 70)⟩,⟨Z1536,Z5191,Z1536,Z1536⟩,⟨Z2341,(R Z6392 u118 118),Z2341,Z2341⟩,⟨(R u108 Z3095 108),(R (R Z7417 u16 16) u85 85),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z930,Z4343,Z930,Z930⟩,⟨Z1658,Z5421,Z1658,Z1658⟩,⟨Z2475,Z6556,Z2475,Z2475⟩,⟨Z3267,(R (R Z7493 u40 40) u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3568,(R (R Z7606 u40 40) u85 85),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u120 Z1245 120),Z4708,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1958,Z5707,Z1958,Z1958⟩,⟨(R u120 Z2691 120),(R Z7233 u24 24),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u108 Z610 108),Z3776,(R Z7687 u24 24),(R u108 Z610 108)⟩,⟨(R u91 Z1428 91),Z5112,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2252 108),(R Z6224 u118 118),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2935 121),(R Z7339 u24 24),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4124,Z7783,(R u71 Z764 71)⟩,⟨Z1552,Z5290,Z1552,Z1552⟩,⟨Z2369,(R Z6442 u85 85),Z2369,Z2369⟩,⟨(R u121 Z3149 121),(R Z7434 u16 16),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z979 91),Z4420,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1760,Z5457,Z1760,Z1760⟩,⟨Z2541,(R Z6610 u40 40),Z2541,Z2541⟩,⟨(R u120 Z3299 120),(R Z7514 u40 40),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3614,(R Z7629 u85 85),(R u65 Z441 65)⟩,⟨Z1346,Z5002,Z1346,Z1346⟩,⟨(R u120 Z2049 120),Z5766,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨Z2771,Z7259,Z2771,Z2771⟩⟩,⟨⟨Z656,Z3822,(R (R Z7709 u40 40) u118 118),Z656⟩,⟨(R Z1498 u85 85),Z5142,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2268 108),Z6288,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2952 57),Z7366,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4196,(R Z7811 u40 40),(R Z825 u72 72)⟩,⟨(R u91 Z1590 91),Z5334,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2395,(R Z6474 u24 24),Z2395,Z2395⟩,⟨Z3188,(R Z7452 u16 16),Z3188,Z3188⟩⟩,⟨⟨Z1037,Z4488,Z1037,Z1037⟩,⟨Z1814,Z5476,Z1814,Z1814⟩,⟨Z2587,(R Z6680 u118 118),Z2587,Z2587⟩,⟨Z3331,(R Z7540 u40 40),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z497,Z3649,(R Z7647 u24 24),Z497⟩,⟨(R u91 Z1378 91),Z5071,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2140 u44 44),Z5805,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u120 Z2838 120),(R Z7293 u16 16),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨Z690,Z3863,(R Z7733 u40 40),Z690⟩,⟨Z1514,Z5169,Z1514,Z1514⟩,⟨(R u37 Z2296 37),(R Z6334 u16 16),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7394,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z896,Z4276,(R Z7846 u118 118),Z896⟩,⟨Z1641,Z5380,Z1641,Z1641⟩,⟨Z2438,(R Z6501 u40 40),Z2438,Z2438⟩,⟨Z3234,(R (R Z7476 u16 16) u118 118),Z3234,Z3234⟩⟩,⟨⟨(R u6 Z1103 6),Z4560,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R Z1867 u68 68),Z5498,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2626,(R Z7176 u24 24),Z2626,Z2626⟩,⟨Z3439,Z7566,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3447,(R (R Z7572 u24 24) u85 85),(R u1 Z16 1)⟩,⟨(R u6 Z1114 6),Z4584,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u37 Z1880 37),Z5507,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2642,Z7182,Z2642,Z2642⟩⟩,⟨⟨Z505,Z3666,(R (R Z7652 u24 24) u40 40),Z505⟩,⟨(R u91 Z1383 91),Z5078,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2147 108),Z5838,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u120 Z2891 120),(R Z7298 u16 16),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z701,Z3874,(R Z7742 u40 40),Z701⟩,⟨Z1519,Z5175,Z1519,Z1519⟩,⟨(R u101 Z2313 101),(R Z6348 u16 16),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7400 u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z908 u2 2),Z4296,(R Z7852 u118 118),(R Z908 u2 2)⟩,⟨Z1647,Z5398,Z1647,Z1647⟩,⟨(R u108 Z2462 108),Z6512,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3247,(R Z7482 u16 16),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R Z7592 u85 85),(R u65 Z71 65)⟩,⟨(R u71 Z1194 71),Z4656,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z1905,Z5616,Z1905,Z1905⟩,⟨(R Z2670 u56 56),(R Z7212 u118 118),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3746,(R Z7676 u24 24),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),Z5096,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2188,(R Z6186 u24 24),Z2188,Z2188⟩,⟨(R u57 Z2917 57),(R (R Z7324 u40 40) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z746 u7 7) u16 16),Z4076,Z7764,(R (R Z746 u7 7) u16 16)⟩,⟨Z1541,Z5212,Z1541,Z1541⟩,⟨Z2351,(R Z6412 u85 85),Z2351,Z2351⟩,⟨(R u57 Z3106 57),(R (R Z7422 u16 16) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z935,Z4364,Z935,Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5440,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 Z2480 108),Z6578,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3276,(R Z7499 u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z3575,(R (R Z7611 u40 40) u85 85),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4905,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1986 101),Z5733,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u37 Z2710 37),(R Z7240 u40 40),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z628,Z3789,Z7693,Z628⟩,⟨Z1449,Z5121,Z1449,Z1449⟩,⟨(R u108 Z2257 108),Z6252,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2940 121),(R Z7345 u40 40),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z804,Z4144,Z7792,Z804⟩,⟨(R u27 Z1560 27),Z5315,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2376,(R Z6452 u24 24),Z2376,Z2376⟩,⟨Z3166,(R Z7440 u16 16),Z3166,Z3166⟩⟩,⟨⟨(R u4 Z999 4),Z4440,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1771,Z5464,Z1771,Z1771⟩,⟨Z2554,(R (R Z6620 u40 40) u118 118),Z2554,Z2554⟩,⟨Z3306,Z7521,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z471,Z3620,(R Z7634 u24 24),Z471⟩,⟨Z1353,Z5020,Z1353,Z1353⟩,⟨(R u57 Z2076 57),Z5774,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2778,(R (R Z7269 u40 40) u118 118),Z2778,Z2778⟩⟩,⟨⟨(R Z669 u69 69),Z3833,Z7721,(R Z669 u69 69)⟩,⟨Z1503,Z5152,Z1503,Z1503⟩,⟨(R u108 Z2273 108),(R (R Z6304 u16 16) u24 24),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2973 121),(R Z7373 u40 40),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z830,Z4220,(R (R Z7816 u40 40) u118 118),Z830⟩,⟨(R u91 Z1598 91),Z5361,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2414,(R Z6480 u24 24),Z2414,Z2414⟩,⟨Z3203,(R (R Z7458 u16 16) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z1044,Z4512,Z1044,Z1044⟩,⟨(R u4 Z1828 4),Z5485,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2593 u118 118),Z6696,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3372,(R Z7545 u40 40),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R (R Z7577 u24 24) u85 85),(R u65 Z21 65)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z4600,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5536,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2647,(R Z7192 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z509,Z3707,(R (R Z7657 u24 24) u118 118),Z509⟩,⟨(R u91 Z1388 91),Z5083,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2154 108),Z5845,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u120 Z2895 120),(R Z7303 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z709,Z3879,(R Z7746 u40 40),Z709⟩,⟨Z1529,Z5180,Z1529,Z1529⟩,⟨(R u101 Z2322 101),Z6364,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3074,(R Z7405 u16 16),Z3074,Z3074⟩⟩,⟨⟨Z918,Z4316,Z918,Z918⟩,⟨Z1651,Z5406,Z1651,Z1651⟩,⟨(R u108 Z2467 108),Z6526,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3258,(R (R Z7486 u16 16) u118 118),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3536,(R (R Z7597 u40 40) u85 85),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 Z1231 120),Z4672,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u37 Z1913 37),Z5669,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2679 120),(R (R Z7224 u85 85) u118 118),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3752,(R Z7680 u24 24),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1421 91),Z5103,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2197 108),Z6198,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2926 57),(R Z7331 u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z753,Z4092,Z7768,Z753⟩,⟨Z1545,Z5219,Z1545,Z1545⟩,⟨Z2355,(R (R Z6418 u40 40) u85 85),Z2355,Z2355⟩,⟨(R u121 Z3132 121),(R (R (R Z7426 u16 16) u24 24) u40 40),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u27 Z954 27),Z4388,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,Z5444,Z1712,Z1712⟩,⟨(R u57 Z2497 57),(R Z6590 u118 118),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3291,(R (R Z7504 u24 24) u40 40),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u69 69) 71) u72 72),Z3589,(R Z7621 u85 85),(R (R u71 (R Z349 u69 69) 71) u72 72)⟩,⟨Z1307,Z4915,Z1307,Z1307⟩,⟨(R u101 Z1996 101),Z5741,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2738 101),(R Z7249 u40 40),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z640 u5 5),Z3811,(R Z7697 u40 40),(R Z640 u5 5)⟩,⟨Z1470,Z5131,Z1470,Z1470⟩,⟨(R u108 Z2261 108),(R Z6262 u40 40),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2945 121),(R Z7354 u40 40),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z810,Z4160,(R Z7804 u40 40),Z810⟩,⟨(R u27 Z1570 27),Z5320,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2380,(R Z6460 u24 24),Z2380,Z2380⟩,⟨Z3174,(R Z7444 u16 16),Z3174,Z3174⟩⟩,⟨⟨Z1019,Z4460,Z1019,Z1019⟩,⟨Z1787,Z5468,Z1787,Z1787⟩,⟨Z2563,(R Z6628 u40 40),Z2563,Z2563⟩,⟨(R u120 Z3310 120),Z7526,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R Z480 u2 2),Z3637,(R Z7639 u24 24),(R Z480 u2 2)⟩,⟨Z1357,Z5061,Z1357,Z1357⟩,⟨(R u121 Z2106 121),Z5780,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2827 u56 56),(R Z7280 u118 118),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z677,Z3841,Z7726,Z677⟩,⟨Z1507,Z5158,Z1507,Z1507⟩,⟨(R u37 Z2278 37),(R (R Z6317 u16 16) u40 40),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),Z7383,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4248,(R Z7837 u118 118),(R u65 Z859 65)⟩,⟨(R Z1629 u16 16),Z5371,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2429,(R Z6489 u24 24),Z2429,Z2429⟩,⟨(R Z3208 u118 118),(R (R Z7463 u16 16) u40 40),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z1065 u5 5),Z4528,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨Z1847,Z5489,Z1847,Z1847⟩,⟨Z2606,(R Z6704 u118 118),Z2606,Z2606⟩,⟨Z3378,(R Z7558 u118 118),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R Z7582 u85 85),(R u65 Z26 65)⟩,⟨Z1148,Z4620,Z1148,Z1148⟩,⟨(R u101 Z1892 101),Z5572,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2655,(R Z7198 u16 16),Z2655,Z2655⟩⟩,⟨⟨(R u27 Z518 27),Z3713,(R (R Z7662 u24 24) u40 40),(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),Z5088,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2158 108),Z5854,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u120 Z2905 120),Z7310,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z718 u70 70),Z3884,(R Z7756 u118 118),(R Z718 u70 70)⟩,⟨Z1533,Z5185,Z1533,Z1533⟩,⟨Z2333,Z6386,Z2333,Z2333⟩,⟨(R u108 Z3090 108),(R (R Z7413 u16 16) u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z924,Z4332,Z924,Z924⟩,⟨Z1655,Z5411,Z1655,Z1655⟩,⟨(R u108 Z2472 108),(R Z6540 u40 40),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3263,(R Z7490 u85 85),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R (R Z7602 u85 85) u118 118),(R u65 Z130 65)⟩,⟨Z1238,Z4692,Z1238,Z1238⟩,⟨(R u101 Z1933 101),Z5696,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2686 120),(R Z7229 u24 24),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z603,Z3760,(R Z7684 u24 24),Z603⟩,⟨(R u91 Z1425 91),Z5108,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2222,Z6216,Z2222,Z2222⟩,⟨(R u121 Z2932 121),(R (R Z7335 u24 24) u40 40),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u71 Z759 71),Z4112,(R (R Z7773 u40 40) u118 118),(R u71 Z759 71)⟩,⟨Z1549,Z5256,Z1549,Z1549⟩,⟨Z2366,(R Z6436 u85 85),Z2366,Z2366⟩,⟨(R u121 Z3142 121),(R (R (R Z7431 u16 16) u24 24) u118 118),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z971 91),Z4404,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1737 u2 2),Z5451,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u121 Z2529 121),Z6600,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3295 120),(R (R Z7509 u24 24) u118 118),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3595,(R Z7626 u85 85),(R u1 Z411 1)⟩,⟨Z1331,Z4964,Z1331,Z1331⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5758,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2760,(R Z7254 u118 118),Z2760,Z2760⟩⟩,⟨⟨Z647,Z3817,(R Z7706 u40 40),Z647⟩,⟨(R Z1494 u85 85),Z5136,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2265 108),Z6280,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2949 57),(R Z7359 u118 118),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z819,Z4180,(R Z7808 u40 40),Z819⟩,⟨(R u91 Z1584 91),Z5325,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2388,(R (R Z6464 u24 24) u40 40),Z2388,Z2388⟩,⟨Z3181,(R Z7449 u16 16),Z3181,Z3181⟩⟩,⟨⟨Z1030,Z4476,Z1030,Z1030⟩,⟨Z1811,Z5473,Z1811,Z1811⟩,⟨Z2581,Z6674,Z2581,Z2581⟩,⟨Z3326,(R Z7531 u40 40),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z488,Z3644,(R Z7643 u24 24),Z488⟩,⟨(R u27 Z1371 27),Z5066,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2135,Z5787,Z2135,Z2135⟩,⟨(R u120 Z2834 120),Z7288,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z681,Z3860,(R Z7730 u118 118),Z681⟩,⟨Z1511,Z5163,Z1511,Z1511⟩,⟨(R u37 Z2290 37),(R Z6326 u16 16),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2981 121),(R Z7389 u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z888,Z4264,(R Z7843 u118 118),Z888⟩,⟨Z1634,Z5376,Z1634,Z1634⟩,⟨Z2433,Z6495,Z2433,Z2433⟩,⟨Z3219,(R (R Z7467 u16 16) u40 40),Z3219,Z3219⟩⟩,⟨⟨Z1100,Z4548,Z1100,Z1100⟩,⟨Z1856,Z5494,Z1856,Z1856⟩,⟨Z2621,Z6712,Z2621,Z2621⟩,⟨Z3432,Z7563,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3510,(R Z7587 u85 85),(R u65 Z33 65)⟩,⟨(R u71 Z1180 71),Z4640,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z1898 101),Z5596,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2662,Z7205,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z548 91),Z3719,(R (R Z7666 u24 24) u40 40),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),Z5092,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2163,(R Z6174 u16 16),Z2163,Z2163⟩,⟨(R u120 (R Z2909 u118 118) 120),Z7319,(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨(R Z723 u70 70),Z4060,(R Z7760 u118 118),(R Z723 u70 70)⟩,⟨Z1537,Z5192,Z1537,Z1537⟩,⟨Z2342,Z6398,Z2342,Z2342⟩,⟨(R u108 Z3097 108),(R (R Z7418 u16 16) u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z931,Z4344,Z931,Z931⟩,⟨Z1659,Z5428,Z1659,Z1659⟩,⟨Z2476,Z6562,Z2476,Z2476⟩,⟨Z3268,(R Z7495 u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3569,(R (R Z7607 u40 40) u85 85),(R u8 (R u4 Z160 4) 8)⟩,⟨(R Z1248 u72 72),Z4724,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1969 37),Z5711,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2692 120),(R Z7234 u24 24),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3780,Z7688,(R Z612 u68 68)⟩,⟨(R u91 Z1429 91),Z5113,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2253 108),(R Z6234 u16 16),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2936 121),(R (R Z7340 u24 24) u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u71 Z765 71),Z4128,Z7787,(R u71 Z765 71)⟩,⟨Z1553,Z5301,Z1553,Z1553⟩,⟨Z2370,(R Z6444 u85 85),Z2370,Z2370⟩,⟨(R u121 Z3150 121),(R Z7435 u16 16),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4424,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1761,Z5458,Z1761,Z1761⟩,⟨Z2544,(R Z6612 u40 40),Z2544,Z2544⟩,⟨(R u120 Z3301 120),Z7516,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3615,(R (R Z7630 u85 85) u118 118),(R u65 Z443 65)⟩,⟨Z1347,Z5003,Z1347,Z1347⟩,⟨(R u120 Z2051 120),Z5767,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R Z2774 u56 56),Z7261,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z660,Z3823,(R Z7710 u40 40),Z660⟩,⟨(R Z1499 u85 85),Z5148,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2269 108),(R Z6296 u16 16),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2953 57),(R Z7367 u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z826,Z4200,(R (R Z7812 u40 40) u118 118),Z826⟩,⟨(R u91 Z1591 91),Z5337,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2401,(R Z6476 u24 24),Z2401,Z2401⟩,⟨Z3194,(R (R Z7453 u16 16) u40 40),Z3194,Z3194⟩⟩,⟨⟨(R Z1038 u68 68),Z4492,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1817,Z5478,Z1817,Z1817⟩,⟨(R Z2588 u118 118),Z6684,(R Z2588 u118 118),(R Z2588 u118 118)⟩,⟨Z3337,(R Z7541 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z498,Z3651,(R Z7648 u24 24),Z498⟩,⟨(R u91 Z1379 91),Z5072,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2141 u44 44),Z5826,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u120 Z2839 120),(R (R Z7294 u16 16) u85 85),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u6 Z691 6),Z3864,Z7735,(R u6 Z691 6)⟩,⟨Z1515,Z5170,Z1515,Z1515⟩,⟨(R u101 Z2304 101),(R Z6336 u16 16),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7395 u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z898,Z4280,(R Z7847 u118 118),Z898⟩,⟨Z1642,Z5381,Z1642,Z1642⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6502 u40 40),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3236,(R Z7477 u16 16),Z3236,Z3236⟩⟩,⟨⟨Z1104,Z4564,Z1104,Z1104⟩,⟨(R u37 Z1873 37),Z5500,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2630,Z7177,Z2630,Z2630⟩,⟨Z3441,(R (R Z7567 u24 24) u85 85),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38352 ok38352)
