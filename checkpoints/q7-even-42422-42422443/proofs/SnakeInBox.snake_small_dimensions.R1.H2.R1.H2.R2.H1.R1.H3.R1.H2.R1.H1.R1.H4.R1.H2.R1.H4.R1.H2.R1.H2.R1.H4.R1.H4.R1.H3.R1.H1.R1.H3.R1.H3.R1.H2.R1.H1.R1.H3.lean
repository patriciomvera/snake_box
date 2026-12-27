import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s31247 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 90117) (lf 90117)) (node (lf 97318524477583) (lf 963886881576763476) (lf 97318524477583) (lf 97318524477583)) (node (lf 909391) (lf 8855446071655795523656) (lf 909391) (lf 909391)) (node (lf 68727060930667) (lf 84671925518362) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117108525703317) (lf 3490133) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 7822176177757792567324) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 129754385711212) (lf 66526963769417) (lf 66526963769417)) (node (lf 132507192107185) (lf 1062971567380463710) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506572230805) (lf 3539327) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135012671898730676) (lf 9150611967044938924060) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9371954918371161129118) (lf 81373391061012) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 113643491687329514818043960) (lf 122056528871492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 29140078370853) (lf 107215269134380) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 1135012667535654956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 11812307032) (lf 1908841) (lf 1908841)) (node (lf 141304358756543) (lf 1153052358302761070) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 565253) (lf 3375413) (lf 565253) (lf 565253)) (node (lf 132504104607913) (lf 1080987068958376032) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698602707) (lf 9298185950421209350228) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007368016167116) (lf 129753110659180) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671562903) (lf 3318163) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 1035913683047645212) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 846775146168942612) (lf 14698569883) (lf 14698569883)) (node (lf 111830139851395718072385586) (lf 846773496901500948) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8117414155484147122316) (lf 878288799225069596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575611) (lf 1134993975837818910) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474209) (lf 87970863480852) (lf 141302345474209) (lf 141302345474209)) (node (lf 16980599003) (lf 8560136017098110894116) (lf 16980599003) (lf 16980599003))) (node (node (lf 8412526037914533249156) (lf 1008913530592428078) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 9150611976940543574062) (lf 7047028807) (lf 7047028807)) (node (lf 57731139051561) (lf 120955675050052) (lf 57731139051561) (lf 57731139051561)) (node (lf 70927023743073) (lf 1062977062656868420) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 598057) (lf 3522875) (lf 598057) (lf 598057)) (node (lf 93091568025198314593337364) (lf 1135043458626453624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120960574963860) (lf 9371981942711529554020) (lf 120960574963860) (lf 120960574963860)) (node (lf 110620845065368920025317422) (lf 120958091378780) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87971199107220) (lf 3260781) (lf 87971199107220) (lf 87971199107220)) (node (lf 35738222026797) (lf 7822257242551085383708) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 1153019921904435236) (lf 139103053766813) (lf 139103053766813)) (node (lf 8121131109) (lf 8707854076080038838292) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076303) (lf 1116999920441557020) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441222253865304120) (lf 9150422822457658785832) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 59930162274341) (lf 84671791136794) (lf 59930162274341) (lf 59930162274341)) (node (lf 114852675792889672658288700) (lf 1062952877964492860) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8486285992611741450374) (lf 1135014320561684532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15570903238) (lf 8412670162993851039802) (lf 15570903238) (lf 15570903238)) (node (lf 128108608430249) (lf 130851279847512) (lf 128108608430249) (lf 128108608430249)) (lf 141304359002337))) (node (node (node (lf 14161191059) (lf 3211591) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123072213014) (lf 9150548914451132366872) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332287348821) (lf 98417297686564) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372026984762097385646) (lf 120955809267780) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981886983818403986) (lf 3449251) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570810925) (lf 8265096193911231774748) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701855) (lf 1071960077420576828) (lf 69825498701855) (lf 69825498701855)) (node (lf 16443547861) (lf 1153006175592841242) (lf 16443547861) (lf 16443547861))) (node (node (lf 123705863938201) (lf 107213658357800) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933327044768) (lf 8855464068462118993960) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 129753110642796) (lf 1892455) (lf 1892455)) (node (lf 139104664395965) (lf 1071965574777389126) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12483674274) (lf 1008913531800387648) (lf 12483674274) (lf 12483674274)) (node (lf 1794243) (lf 9150593972437638709312) (lf 1794243) (lf 1794243)) (node (lf 9150666052578913616040) (lf 87970863497236) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 9482770506747171700960)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 131403519221903) (lf 1080980471888609364) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972615) (lf 9150611991234194735176) (lf 14966972615) (lf 14966972615)) (node (lf 68727060930605) (lf 1062934183985119258) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 8855193845887406506012) (lf 8120639541) (lf 8120639541)) (node (lf 103971162662587912732344344) (lf 140754065391744) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141303419347177) (lf 792718206744870932) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 103914654638229) (lf 878300893584719896) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898681500) (lf 9298194926834138529820) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 53332690051161) (lf 11812323468) (lf 53332690051161) (lf 53332690051161)) (node (lf 141303956185273) (lf 1071978767843180638) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88255274414894044026257412) (lf 123158389325868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 1008923970718318636) (lf 118210990497927) (lf 118210990497927)) (node (lf 57731273498665) (lf 129754184384620) (lf 57731273498665) (lf 57731273498665)) (node (lf 9445881521099734106302) (lf 1044938474622844988) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074117765) (lf 3506485) (lf 11074117765) (lf 11074117765)) (node (lf 131954281685166) (lf 1035953271707844708) (lf 131954281685166) (lf 131954281685166)) (node (lf 48933972369477) (lf 9150621006130030886998) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135037413930598604) (lf 90169483493412) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14429642899) (lf 3375461) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1144000075715149852) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 98416626008090) (lf 68725987057749) (lf 68725987057749)) (node (lf 2007251) (lf 999895884232376340) (lf 2007251) (lf 2007251))) (node (node (lf 10551960982613777399830) (lf 878300893853155356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325103) (lf 9150539910550412492830) (lf 12819325103) (lf 12819325103)) (node (lf 140752589668512) (lf 81373256253460) (lf 140752589668512) (lf 140752589668512)) (node (lf 17114816699) (lf 8781541981979301953572) (lf 17114816699) (lf 17114816699))) (node (node (lf 3154452519) (lf 1135014320159031342) (lf 3154452519) (lf 3154452519)) (node (lf 5973286981) (lf 8265006135112823734324) (lf 5973286981) (lf 5973286981)) (node (lf 66527500509225) (lf 130851279847492) (lf 66527500509225) (lf 66527500509225)) (node (lf 70926889590881) (lf 1071965570348023878) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 112160656171140) (lf 3375425) (lf 112160656171140) (lf 112160656171140)) (node (lf 103915996881045) (lf 900803493190008856) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 9150666050922397696102) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 130853696028782) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 101165808427156) (lf 3285391) (lf 101165808427156) (lf 101165808427156)) (node (lf 33539064504349) (lf 8855274910680699322396) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218701) (lf 16577331268) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389566549) (lf 8560027925209495666714) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191075032088930599054) (lf 107212987269150) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197744801) (lf 8412616109902717845544) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474425509) (lf 999883789067599898) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224768189) (lf 11811881028) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 97318121824421) (lf 954870335869190202) (lf 97318121824421) (lf 97318121824421)) (node (lf 876621) (lf 9298113878533520130106) (lf 876621) (lf 876621)) (node (lf 136904835899593) (lf 1062970467734618204) (lf 136904835899593) (lf 136904835899593)) (lf 141304358904033))) (node (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515671) (lf 711654505984540700) (lf 1515671) (lf 1515671)) (node (lf 53332287348809) (lf 16577331340) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926084202605) (lf 130851414065220) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 51129237069845) (lf 3187075) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714816837451367415836) (lf 9298113862040845713436) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105785658228184424664121374) (lf 12013207620) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 991351) (lf 1044925284241702948) (lf 991351) (lf 991351))) (node (node (lf 1008894837821505688) (lf 900827139132686376) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630403) (lf 8855473075661373751336) (lf 1630403) (lf 1630403)) (node (lf 108203214755541699262988326) (lf 846766899294863396) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9445872513900345000124) (lf 129754184122456) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128655344124066) (lf 1116999922857476160) (lf 128655344124066) (lf 128655344124066)) (node (lf 630853) (lf 9298239982621621616704) (lf 630853) (lf 630853)) (node (lf 8255299691) (lf 81373390471188) (lf 8255299691) (lf 8255299691)) (lf 9482770504547611443392)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 16040583343) (lf 1008923977362178134) (lf 16040583343) (lf 16040583343)) (node (lf 14966972559) (lf 9371981927318366765128) (lf 14966972559) (lf 14966972559)) (node (lf 110016382146554406048989228) (lf 11812470926) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957885309074) (lf 3178845) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639529) (lf 783712100156801052) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 12013928590) (lf 6376087579) (lf 6376087579)) (node (lf 1153054011731837160) (lf 87970862891028) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 121508719763613) (lf 954870333587488792) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592287) (lf 9372026939125384740892) (lf 4362592287) (lf 4362592287)) (node (lf 8657838175) (lf 9530605656) (lf 8657838175) (lf 8657838175)) (node (lf 1121531563521933496) (lf 96768029655076) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 125906229436579) (lf 136352529055788) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 1117018059967332396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 103363488972860) (lf 66527500755017) (lf 66527500755017)) (node (lf 2105473) (lf 108857557303364) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10134610055) (lf 10134610055)) (node (lf 483379) (lf 1144039662764933220) (lf 483379) (lf 483379)) (node (lf 51132995510293) (lf 9298240000213807661152) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826572574827) (lf 999889286759956516) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7895918115861830975622) (lf 3359079) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819341499) (lf 9150368772665060474908) (lf 12819341499) (lf 12819341499)) (node (lf 105181121531399715726983244) (lf 16577200216) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056403) (lf 846758098370002964) (lf 2056403) (lf 2056403))) (node (node (lf 105014166282395) (lf 954870333855924252) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325167) (lf 1035920280117411880) (lf 17114325167) (lf 17114325167)) (node (lf 15772475619) (lf 999880490532716564) (lf 15772475619) (lf 15772475619)) (node (lf 70926889607277) (lf 8707908128071660404772) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 11745435815) (lf 900827139937992756) (lf 11745435815) (lf 11745435815)) (node (lf 7047028805) (lf 8412616116499787612212) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 999907978323411014) (lf 136904835916005) (lf 136904835916005)) (node (lf 70926889394241) (lf 999920069864292440) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 95668115988614) (lf 3547567) (lf 95668115988614) (lf 95668115988614)) (node (lf 6936804533563976614036) (lf 7896107267041817853976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 9372081032898448162936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203773485231) (lf 990895281644732476) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85231410240267290920763402) (lf 3359091) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723570860061) (lf 7379562406379015110684) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265136760400524181660) (lf 135804451422300) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 7852433461) (lf 990888685380272154) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140077751713934) (lf 900827138461597726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288670369) (lf 7896161319033439420456) (lf 106115288670369) (lf 106115288670369)) (node (lf 134705812644005) (lf 11812470924) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224719085) (lf 129754184122436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 128104984289445) (lf 1035935129162006586) (lf 128104984289445) (lf 128104984289445)) (node (lf 99740291233317385855844362) (lf 9150611983537613340730) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 136905372803241) (lf 1071978766501003358) (lf 136905372803241) (lf 136905372803241)) (lf 141304224751841))) (node (node (node (lf 83417800140907063963435012) (lf 3178833) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466519) (lf 8264852999531353325596) (lf 1466519) (lf 1466519)) (node (lf 48934106505241) (lf 16577036356) (lf 48934106505241) (lf 48934106505241)) (node (lf 8657969263) (lf 999907978457628742) (lf 8657969263) (lf 8657969263))) (node (node (lf 1279072875734867994) (lf 3416479) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 103916399665309) (lf 9150548916650155622428) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025162911) (lf 135805256138820) (lf 123710025162911) (lf 123710025162911)) (node (lf 2040055) (lf 108863463620678) (lf 2040055) (lf 2040055))) (node (node (lf 1008911880453062808) (lf 1026927928699289640) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 97926681115943860034904130) (lf 9150666016837537234984) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108608413863) (lf 990882087370981412) (lf 128108608413863) (lf 128108608413863)) (node (lf 2089087) (lf 1044956071641022556) (lf 2089087) (lf 2089087))) (node (node (lf 166030416928806) (lf 963880284506996808) (lf 166030416928806) (lf 166030416928806)) (node (lf 7315497029) (lf 9372081002112122585152) (lf 7315497029) (lf 7315497029)) (node (lf 1941739) (lf 1044916486940721172) (lf 1941739) (lf 1941739)) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3408175) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8781505959783715618958) (lf 1135024766928781398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 925793) (lf 9372062992111659581512) (lf 925793) (lf 925793)) (node (lf 139104396091627) (lf 10738581592) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 3342685) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 900805692213264412) (lf 12416622745) (lf 12416622745)) (node (lf 14832853147) (lf 135804451143772) (lf 14832853147) (lf 14832853147)) (node (lf 1153054011597586608) (lf 8117306064141126238228) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 121508719730829) (lf 1080971123154092056) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341883) (lf 7822176178857304195102) (lf 8523341883) (lf 8523341883)) (node (lf 12987084341976450695256) (lf 129751902683244) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8389615675) (lf 999895885306118180) (lf 8389615675) (lf 8389615675))) (node (node (lf 125906229436549) (lf 878307492130979886) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528773) (lf 1117024657037197356) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 1062952875548573756) (lf 62129454227529) (lf 62129454227529)) (node (lf 70927023841345) (lf 120952453791812) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 13356032135) (lf 13356032135)) (node (lf 1466515) (lf 1144040762276560998) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400518164) (lf 9372081019704308629600) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826438324327) (lf 103365905334332) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10330573028832560988180) (lf 3309929) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16845856923) (lf 7084360458003596869660) (lf 16845856923) (lf 16845856923)) (node (lf 105181121531399715324264476) (lf 135800692441124) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1728691) (lf 999880487445495828) (lf 1728691) (lf 1728691))) (node (node (lf 105014166282383) (lf 1026927927893983260) (lf 105014166282383) (lf 105014166282383)) (node (lf 11806492703664705601592) (lf 7822257249148155150376) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 59930162520101) (lf 1153002877863591956) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889492541) (lf 103365904891964) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15503515811) (lf 1026927929504596020) (lf 15503515811) (lf 15503515811)) (node (lf 7047159881) (lf 8265006138411358617658) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 120955675050072) (lf 132506789404873) (lf 132506789404873)) (node (lf 70926084087873) (lf 8781650099156684619868) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 927837191354310790) (lf 3260741) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9002857884217955877012) (lf 7896161310237346398232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 98416626597914) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372026984762366017742) (lf 1071960074937548860) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221912093) (lf 8855337961075482624028) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976408625308) (lf 103366106054716) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16712114357) (lf 1153018271965904922) (lf 16712114357) (lf 16712114357))) (node (node (lf 106113677910169) (lf 1080971123556745246) (lf 106113677910169) (lf 106113677910169)) (node (lf 7121298999747529801888) (lf 9150548923247225389096) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1062977070778040484) (lf 10738565208) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304224653501) (lf 990900781484572742) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1044931881915957412) (lf 1144021520219095098) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1925325) (lf 9150666026733141884986) (lf 1925325) (lf 1925325)) (node (lf 9150666052579048063144) (lf 1153049057351958632) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 141304224555201))) (node (node (node (lf 83418980840616371656237060) (lf 3293521) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1368215) (lf 9371657643955939688476) (lf 1368215) (lf 1368215)) (node (lf 53332287332377) (lf 135804451127388) (lf 53332287332377) (lf 53332287332377)) (node (lf 8657969257) (lf 1044956069359321180) (lf 8657969257) (lf 8657969257))) (node (node (lf 103914654638235) (lf 3383707) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472885) (lf 9150593952646429409308) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 135804584968280) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926621024345) (lf 127555161292904) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 15235063971) (lf 1135014319756378152) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943859833552900) (lf 1135006070465789996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266394278) (lf 1071946880663797796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 115457138711704186634616894) (lf 1071978768916922462) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11879702695) (lf 1080973874818842696) (lf 11879702695) (lf 11879702695)) (node (lf 15906480269) (lf 9371900862525073948744) (lf 15906480269) (lf 15906480269)) (node (lf 1925347) (lf 87971266150426) (lf 1925347) (lf 1925347)) (lf 3375385))))) (node (node (node (node (node (lf 548883) (lf 3359007) (lf 548883) (lf 548883)) (node (lf 131403519221927) (lf 1008922877850550356) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 9150593976835685220424) (lf 6375989319) (lf 6375989319)) (node (lf 68726792478821) (lf 990876589947060250) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 99516071190661) (lf 3539285) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 8264898035527627112476) (lf 4362543157) (lf 4362543157)) (node (lf 53332287234073) (lf 130853897338990) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303419363561) (lf 1062977064938602600) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 103914386186381) (lf 3309953) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 9298185919634883772444) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918370892693662) (lf 84671925944346) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 113643749955258445145505848) (lf 130852622024772) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 55528357437477) (lf 109964249595948) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 954873077803057196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 120958091362396) (lf 62129454243941) (lf 62129454243941)) (node (lf 140204578824415) (lf 891816085010546748) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 105564995961000) (lf 1117015865977405536) (lf 105564995961000) (lf 105564995961000)) (node (lf 14430134419) (lf 9298239993616737894484) (lf 14430134419) (lf 14430134419)) (node (lf 1135039063399416036) (lf 130852622286958) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268893319) (lf 3440993) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 1080949679992438812) (lf 12416524441) (lf 12416524441)) (node (lf 16846119067) (lf 98416223354900) (lf 16846119067) (lf 16846119067)) (node (lf 2023669) (lf 96766955913236) (lf 2023669) (lf 2023669))) (node (node (lf 8117414157133615890572) (lf 878294296783290396) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575599) (lf 1144001175226777630) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 738671712144752660) (lf 140752589668572) (lf 140752589668572)) (node (lf 16980598971) (lf 990882084149559332) (lf 16980598971) (lf 16980598971))) (node (node (lf 1026919682161262724) (lf 1026927929101942830) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 598087) (lf 7084387492795500675124) (lf 598087) (lf 598087)) (node (lf 66528037642313) (lf 122055186694212) (lf 66528037642313) (lf 66528037642313)) (node (lf 70927023743041) (lf 1071986461069115460) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4899282969) (lf 3277117) (lf 4899282969) (lf 4899282969)) (node (lf 93091568007182266614972436) (lf 1144050657881211000) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134154714497172) (lf 9150666049822886068324) (lf 134154714497172) (lf 134154714497172)) (node (lf 110621361578709332567638062) (lf 122057603006558) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 828750302635278484) (lf 3309933) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738222026781) (lf 8264979100320919928860) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928845) (lf 103366106939452) (lf 123709890928845) (lf 123709890928845)) (node (lf 8121131093) (lf 96767761924122) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218043535) (lf 1134992876326379548) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691421857) (lf 9297996775047603634216) (lf 106115691421857) (lf 106115691421857)) (node (lf 107598678076773038304280612) (lf 891797398010511386) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 114852565098911132447113276) (lf 1071960077219250236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1384489) (lf 1144021519816441908) (lf 1384489) (lf 1384489)) (node (lf 15570903238) (lf 8486457139288823463994) (lf 15570903238) (lf 15570903238)) (node (lf 136905372803301) (lf 140746884644952) (lf 136905372803301) (lf 136905372803301)) (lf 141304359002305))) (node (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 9150593950447406153752) (lf 1515699) (lf 1515699)) (node (lf 48934106603593) (lf 11812306995) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372022478413690945710) (lf 122055320911940) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981886983952621714) (lf 3473785) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570810909) (lf 8412670146501176623132) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 1112519962461585468) (lf 69825364418591) (lf 69825364418591)) (node (lf 16443547829) (lf 96768030408740) (lf 16443547829) (lf 16443547829))) (node (node (lf 123708011454621) (lf 878300894658461736) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 9150611973642008690728) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273482279) (lf 130852622270574) (lf 57731273482279) (lf 57731273482279)) (node (lf 139104127525053) (lf 1153030368070205510) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15704899746) (lf 1026927930309902400) (lf 15704899746) (lf 15704899746)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315)) (node (lf 1925227) (lf 738671712278970388) (lf 1925227) (lf 1925227)) (lf 9482770506747171700928)))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 11745419407) (lf 1117009268907638868) (lf 11745419407) (lf 11745419407)) (node (lf 16040714439) (lf 9298185943824139583560) (lf 16040714439) (lf 16040714439)) (node (lf 68726792429613) (lf 1071941383239876634) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117110136283269) (lf 3539287) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543145) (lf 9150341751067296202780) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 12013797518) (lf 1794139) (lf 1794139)) (node (lf 132507057856689) (lf 8117261028144852451348) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 121506840682645) (lf 878304192119652376) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 9371981903129110954012) (lf 1564735) (lf 1564735)) (node (lf 6510338141) (lf 103363623616572) (lf 6510338141) (lf 6510338141)) (node (lf 1153058410315284712) (lf 1071986464424575084) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88255274414894044227608580) (lf 125357412614188) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127007083520135) (lf 1144031961552699436) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642343) (lf 130853696012398) (lf 66528037642343) (lf 66528037642343)) (node (lf 9445881521099733975230) (lf 1071960072789721148) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475564880040) (lf 1080989267981631588) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 51133264076869) (lf 9298185957018279116896) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135039063399366860) (lf 891802895702868004) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10671546503) (lf 3391845) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751533025091634) (lf 6862972507520915324956) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555767837) (lf 135800693194788) (lf 53332555767837) (lf 53332555767837)) (node (lf 2007219) (lf 1062946279015677972) (lf 2007219) (lf 2007219))) (node (node (lf 1288081174635470870) (lf 878304192388087836) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819325087) (lf 9298167906335885885470) (lf 12819325087) (lf 12819325087)) (node (lf 140752589652128) (lf 891794099475628052) (lf 140752589652128) (lf 140752589652128)) (node (lf 16846119099) (lf 1071946878650351652) (lf 16846119099) (lf 16846119099))) (node (node (lf 6912548903) (lf 1144021519413788718) (lf 6912548903) (lf 6912548903)) (node (lf 7047028805) (lf 9298023803242437673012) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 140746884644932) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 70926889590849) (lf 8781641079862801956934) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13691363460) (lf 3408193) (lf 13691363460) (lf 13691363460)) (node (lf 134702859460773) (lf 7379508360984463310872) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232775721031) (lf 9298276037806919712880) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203907735727) (lf 140749300678784) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9150422815860589019164) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 12013928536) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389566517) (lf 846773497304154138) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104918) (lf 878300893987373086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 8486403086197690269736) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497681061) (lf 1044919785341386778) (lf 130307497681061) (lf 130307497681061)) (node (lf 139105067180253) (lf 120958090969156) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 128104447402149) (lf 963877535123947578) (lf 128104447402149) (lf 128104447402149)) (node (lf 745551) (lf 9371900854828492554298) (lf 745551) (lf 745551)) (node (lf 136904835899561) (lf 1071977666989375580) (lf 136904835899561) (lf 136904835899561)) (lf 141304358904001))) (node (node (node (lf 46731190542357) (lf 3195211) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023609) (lf 6862900449926877265948) (lf 2023609) (lf 2023609)) (node (lf 66526963769431) (lf 103366106644540) (lf 66526963769431) (lf 66526963769431)) (node (lf 7584211053) (lf 140747018862660) (lf 7584211053) (lf 7584211053))) (node (node (lf 51131384569883) (lf 3219847) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187765) (lf 9371900838335818137628) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424395685918) (lf 16576610372) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1040503) (lf 1071946882005975076) (lf 1040503) (lf 1040503))) (node (node (lf 8265006124671624773784) (lf 954870334661230632) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1728707) (lf 9150620980841263448104) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 90169349275684) (lf 131407277777123) (lf 131407277777123)) (node (lf 9445872513899808129212) (lf 130853695766616) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 59927477723173) (lf 1135014321366990912) (lf 59927477723173) (lf 59927477723173)) (node (lf 761933) (lf 9372026958916594040896) (lf 761933) (lf 761933)) (node (lf 16040960235) (lf 81373390635028) (lf 16040960235) (lf 16040960235)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1335443) (lf 3522857) (lf 1335443) (lf 1335443)) (node (lf 16040452239) (lf 1026938375871692886) (lf 16040452239) (lf 16040452239)) (node (lf 16040714383) (lf 9150666034429723279432) (lf 16040714383) (lf 16040714383)) (node (lf 110016824881924623630434348) (lf 103364831592508) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7822230218758660702340) (lf 3195229) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639513) (lf 810733698323677212) (lf 8120639513) (lf 8120639513)) (node (lf 14967087323) (lf 16577331342) (lf 14967087323) (lf 14967087323)) (node (lf 1085498367919587504) (lf 792723704303091732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 103914386137229) (lf 963877532842246168) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 9298275991627431346204) (lf 8523358271) (lf 8523358271)) (node (lf 6510321753) (lf 120955809661020) (lf 6510321753) (lf 6510321753)) (node (lf 1153058410315186360) (lf 891809494249029668) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99517145063557) (lf 138551552344108) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 1135032458745249836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 990895281510514748) (lf 66527500754985) (lf 66527500754985)) (node (lf 70927023841401) (lf 990900775847247940) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 11208351879) (lf 11208351879)) (node (lf 1482931) (lf 1080990367493259366) (lf 1482931) (lf 1482931)) (node (lf 102762974726248130400632900) (lf 9372026976508780085344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826572574823) (lf 1044925283033743396) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 9297942725255005323292) (lf 12685107355) (lf 12685107355)) (node (lf 105180088500219139439820828) (lf 135804585508958) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2056371) (lf 891794094777991188) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326811) (lf 963877533110681628) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325151) (lf 1080956277062205480) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 1044916486806503444) (lf 15504007331) (lf 15504007331)) (node (lf 70926889558125) (lf 8781695104366632828964) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11342766215) (lf 954870335466537012) (lf 11342766215) (lf 11342766215)) (node (lf 7047159881) (lf 9371846808334429126708) (lf 7047159881) (lf 7047159881)) (node (lf 128108608659657) (lf 1044943974597197894) (lf 128108608659657) (lf 128108608659657)) (node (lf 70926621089889) (lf 1153042459476590680) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 113260302033030) (lf 3178821) (lf 113260302033030) (lf 113260302033030)) (node (lf 9002857885867424759972) (lf 8265042148516679974936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 12013650060) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773452495) (lf 999902480899489852) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 85232590831888008332066826) (lf 3391859) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221977645) (lf 8265042150715703230492) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344028) (lf 135805256728680) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980582645) (lf 999895884635029530) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357631641) (lf 954870333990141982) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197695665) (lf 8265096200508301541416) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081079461) (lf 103364831576124) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224719069) (lf 130853695766596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 128105521160357) (lf 1080971125435793466) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695949) (lf 8855473085556978401338) (lf 1695949) (lf 1695949)) (node (lf 132506789159081) (lf 1153043559793819742) (lf 132506789159081) (lf 132506789159081)) (lf 141304224751809))) (node (node (node (lf 83418980732527781374738436) (lf 3211601) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564839) (lf 8855148809891132719132) (lf 1564839) (lf 1564839)) (node (lf 66526426882073) (lf 108863664783430) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926084186217) (lf 120955809267800) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1279072875734867988) (lf 3441021) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 139100906021045) (lf 9371909845535072895004) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025097375) (lf 129754385449028) (lf 123710025097375) (lf 123710025097375)) (node (lf 2089207) (lf 11812470872) (lf 2089207) (lf 2089207))) (node (node (lf 1335331) (lf 1035935127954047016) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 837768490630152236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 999889286625738788) (lf 131407143526599) (lf 131407143526599)) (node (lf 70927023726687) (lf 1062970470150537308) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1360147564766552102) (lf 1008916280780783688) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 7315628109) (lf 8265096218100487585864) (lf 7315628109) (lf 7315628109)) (node (lf 16040943843) (lf 1062930885450235924) (lf 16040943843) (lf 16040943843)) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 3440943) (lf 1089541) (lf 1089541)) (node (lf 106114751783081) (lf 1144031966183538774) (lf 106114751783081) (lf 106114751783081)) (node (lf 12396716473472877428808) (lf 8265105231896812109908) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 139104127639781) (lf 120957017636956) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2080579607) (lf 3162463) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 954848888547016732) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 129754385727596) (lf 14967070931) (lf 14967070931)) (node (lf 1007733) (lf 8560027921910960783380) (lf 1007733) (lf 1007733))) (node (node (lf 6936696433977169445004) (lf 1116999920173121560) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228243487) (lf 9150341752166807830558) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490653) (lf 130851414311022) (lf 141302345490653) (lf 141302345490653)) (node (lf 8523833403) (lf 1044931881579905060) (lf 8523833403) (lf 8523833403))) (node (node (lf 810740302977712260) (lf 900827139535339566) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 57729259987013) (lf 1135043453861691436) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227497) (lf 1153024868096147516) (lf 62129454227497) (lf 62129454227497)) (node (lf 70927023808625) (lf 127550328864836) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 891803995751956615) (lf 3391803) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1482805) (lf 1117024662070427760) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 8855473108646722584676) (lf 121510330785941) (lf 121510330785941)) (node (lf 61030076833839) (lf 11812323396) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88520954929301) (lf 3178861) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224227824150620029082) (lf 7379508363183486566428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 891811143516471332) (lf 139103322218715) (lf 139103322218715)) (node (lf 9224480056518695862450) (lf 8117459186528457113620) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326799) (lf 1035935127148740636) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806492703664705601592) (lf 8412553059507934543912) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 59930430971973) (lf 87971266134042) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889361469) (lf 990895283926433852) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 11745419399) (lf 1035935128759353396) (lf 11745419399) (lf 11745419399)) (node (lf 15570903238) (lf 9298023806540972556346) (lf 15570903238) (lf 15570903238)) (node (lf 132506789404841) (lf 122055186694232) (lf 132506789404841) (lf 132506789404841)) (node (lf 116061638510497148659695712) (lf 9445732885811436437596) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1812111379) (lf 3293509) (lf 1812111379) (lf 1812111379)) (node (lf 516153) (lf 8265096191712208519192) (lf 516153) (lf 516153)) (node (lf 1108003719927611542) (lf 135800021942298) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762366017710) (lf 1153024868230365244) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 837756402579759250) (lf 3375481) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311917) (lf 9150485866255372320796) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 103362079522876) (lf 1826911) (lf 1826911)) (node (lf 16980549861) (lf 846761396904886298) (lf 16980549861) (lf 16980549861))) (node (node (lf 123705863954585) (lf 1116999920575774750) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595545776) (lf 9150593959243499175976) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099005867797004452) (lf 120957017620572) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304224522429) (lf 999907980739330118) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1044936279962468516) (lf 900827140743299136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695939) (lf 7822320312737077985344) (lf 1695939) (lf 1695939)) (node (lf 8855486620552901755048) (lf 1071986463082397804) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 141303956250817))) (node (node (node (lf 99516071190675) (lf 3375445) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023591) (lf 756690502258327580) (lf 2023591) (lf 2023591)) (node (lf 66526426865737) (lf 135804585345118) (lf 66526426865737) (lf 66526426865737)) (node (lf 13577380161132323242088) (lf 1062970467868835932) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 121506840682651) (lf 3408255) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472861) (lf 9298167905236374257692) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194702) (lf 135805256138840) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 113643749955258445950943320) (lf 129754184548460) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1368227) (lf 1144021519011135528) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 864793387331960876) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 103365905317948) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 115457138711701987074490430) (lf 1062977067220303976) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12819243183) (lf 1117002671837872200) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 8265105225299742343240) (lf 1695823) (lf 1695823)) (node (lf 2056427) (lf 96767359172634) (lf 2056427) (lf 2056427)) (lf 3408153))))) (node (node (node (node (node (lf 1106053) (lf 3473695) (lf 1106053) (lf 1106053)) (node (lf 105015240155279) (lf 1026937276360065108) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731143) (lf 8486529204579442917448) (lf 7449731143) (lf 7449731143)) (node (lf 68727060930661) (lf 999883789201817626) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117108257235077) (lf 3359063) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639465) (lf 8412471988117571960860) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769369) (lf 135805659086958) (lf 66526963769369) (lf 66526963769369)) (node (lf 132507192074417) (lf 1071986463216615532) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 121506572230797) (lf 878287699444989976) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 8855473069064303984668) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9371950412022486253726) (lf 10738581644) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141303956283625) (lf 122056528871512) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 55528894308389) (lf 116561319460908) (lf 55528894308389) (lf 55528894308389)) (node (lf 113812943986823) (lf 1008916274136809516) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500755045) (lf 122057602990174) (lf 66527500755045) (lf 66527500755045)) (node (lf 140203773386943) (lf 103359999148092) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (node (lf 1080969475564880040) (lf 1135030264486920288) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8043744303020015894674) (lf 9150593984532266614870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1080994218402152652) (lf 140748226936960) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14429659287) (lf 3490145) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 1116978477548273692) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 135799618699284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056437) (lf 96766956077076) (lf 2056437) (lf 2056437))) (node (node (lf 1302559) (lf 107212853051420) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 7822257243650597011486) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095008) (lf 96766956503060) (lf 123709958095008) (lf 123709958095008)) (node (lf 17114816747) (lf 1044925280483311652) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026919682362613892) (lf 1080971124630487086) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973286983) (lf 8264979113515059462196) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642281) (lf 127552744915012) (lf 66528037642281) (lf 66528037642281)) (node (lf 70927023611969) (lf 990900775847395398) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 221195) (lf 3326269) (lf 221195) (lf 221195)) (node (lf 103916265447573) (lf 1144052856904466556) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364884) (lf 9298276031209849946212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 110621361578709332299202606) (lf 127555161145448) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 101165338640532) (lf 3162479) (lf 101165338640532) (lf 101165338640532)) (node (lf 68723839311931) (lf 8412553052910864777244) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 135802303938620) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131061) (lf 792723704705744922) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592719) (lf 1135014318951071772) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115691323553) (lf 7822320299542938452008) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678058756990325784612) (lf 84671791300634) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304224768237) (lf 1153024870512066620) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 7046766629) (lf 878307492936286266) (lf 7046766629) (lf 7046766629)) (node (lf 1900745) (lf 8855392020763685584954) (lf 1900745) (lf 1900745)) (node (lf 132506789388489) (lf 999920072951316572) (lf 132506789388489) (lf 132506789388489)) (lf 141304358969585))) (node (node (node (lf 7748434236364146507923) (lf 3260743) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564857) (lf 9150611964845915668504) (lf 1564857) (lf 1564857)) (node (lf 66526426882133) (lf 12013928588) (lf 66526426882133) (lf 66526426882133)) (node (lf 1974385) (lf 127552879132740) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 8855392004271011168284) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424664186958) (lf 108863664209988) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16443416757) (lf 846766900637040676) (lf 16443416757) (lf 16443416757))) (node (node (lf 123708011454617) (lf 878304193193394216) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 9298185926231953539112) (lf 565315) (lf 565315)) (node (lf 61029942616135) (lf 140748226920576) (lf 61029942616135) (lf 61029942616135)) (node (lf 9445872513900345131228) (lf 120958090969176) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15704998062) (lf 1035935129564659776) (lf 15704998062) (lf 15704998062)) (node (lf 1925339) (lf 9371954901322555981888) (lf 1925339) (lf 1925339)) (node (lf 7449976939) (lf 96766956519444) (lf 7449976939) (lf 7449976939)) (lf 9482770506747171569856)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 1135023667417153620) (lf 16040452263) (lf 16040452263)) (node (lf 13893165199) (lf 8855473093253559795784) (lf 13893165199) (lf 13893165199)) (node (lf 110016824881924623630630988) (lf 1153006176532693018) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 6641530511650192507012) (lf 3211609) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543129) (lf 9297915703657241051164) (lf 4362543129) (lf 4362543129)) (node (lf 6376104027) (lf 16577200270) (lf 6376104027) (lf 6376104027)) (node (lf 141303419347121) (lf 738678309751390228) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 103914654638221) (lf 878307490654584856) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592315) (lf 9150666010240467468316) (lf 4362592315) (lf 4362592315)) (node (lf 6510338137) (lf 9530605636) (lf 6510338137) (lf 6510338137)) (node (lf 9445854497302812360888) (lf 1153052357229019246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99517145063587) (lf 126456924258348) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023109831) (lf 1144037459110920236) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243913) (lf 140749300662400) (lf 62129454243913) (lf 62129454243913)) (node (lf 9445881518900173848766) (lf 1153024867290349628) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 131954281685160) (lf 1117018065000661092) (lf 131954281685160) (lf 131954281685160)) (node (lf 51133264076821) (lf 9298194964217533874272) (lf 51133264076821) (lf 51133264076821)) (node (lf 1957999) (lf 90169483657252) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 3457381) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550665754) (lf 7822203199355556839452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 12013928608) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 1071953478270435348) (lf 2056439) (lf 2056439))) (node (node (lf 88521357615255) (lf 878307490923020316) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325179) (lf 9298275992726942973982) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 81373256417300) (lf 6913040483) (lf 6913040483)) (node (lf 9372081034554964132026) (lf 8560280132286187012132) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6912598055) (lf 878304193998700596) (lf 6912598055) (lf 6912598055)) (node (lf 598085) (lf 7822320306140008218676) (lf 598085) (lf 598085)) (node (lf 108807751488355205353373736) (lf 108861047111750) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 70926889525345) (lf 8781650087062056714310) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13691486349) (lf 3440961) (lf 13691486349) (lf 13691486349)) (node (lf 134702859460757) (lf 7379562404179991855128) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151126) (lf 9372063014101892137072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507191861423) (lf 103363623026748) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 32437673631771) (lf 3457393) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 9297996768450533867548) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 16577331288) (lf 139103053717661) (lf 139103053717661)) (node (lf 7852564565) (lf 96767358566426) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843104910) (lf 878304192522305566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197728433) (lf 8855337967672552390696) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081112293) (lf 1062934183850901530) (lf 134706081112293) (lf 134706081112293)) (node (lf 139105067180221) (lf 122057602613316) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128104984289447) (lf 1008913531397734458) (lf 128104984289447) (lf 128104984289447)) (node (lf 876623) (lf 9298167921729048674362) (lf 876623) (lf 876623)) (node (lf 128108474212521) (lf 1044957168736731230) (lf 128108474212521) (lf 128108474212521)) (lf 141304358772929))) (node (node (node (lf 46732801155093) (lf 3244363) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564851) (lf 7822131141761518780444) (lf 1564851) (lf 1564851)) (node (lf 53332287348761) (lf 135802303643708) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926084202601) (lf 108861181329478) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 51131384569877) (lf 3375485) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 8265105201110486532124) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025195735) (lf 135804584968260) (lf 123710025195735) (lf 123710025195735)) (node (lf 974951) (lf 103365905481788) (lf 974951) (lf 974951))) (node (node (lf 1008911880453079196) (lf 963877533915988008) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1859779) (lf 9298194933431208296488) (lf 1859779) (lf 1859779)) (node (lf 131407277777095) (lf 891802895568650276) (lf 131407277777095) (lf 131407277777095)) (node (lf 9335178535360133824700) (lf 140749300564056) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351139265865949220) (lf 1144021520621748288) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 893005) (lf 9298276011418640646208) (lf 893005) (lf 893005)) (node (lf 15906726115) (lf 990873291412176916) (lf 15906726115) (lf 15906726115)) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3440941) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 1080981571400237142) (lf 131403384938639) (lf 131403384938639)) (node (lf 794697) (lf 9298239987019668127816) (lf 794697) (lf 794697)) (node (lf 110016824868412175078228012) (lf 10738581572) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7822230220957683957892) (lf 3244381) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 837755296490553372) (lf 12953526453) (lf 12953526453)) (node (lf 14832853203) (lf 103366106660924) (lf 14832853203) (lf 14832853203)) (node (lf 1153054011731837104) (lf 738671707312914452) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 121506572181645) (lf 1008913529116033048) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341807) (lf 9372062967922403770396) (lf 4228341807) (lf 4228341807)) (node (lf 8657838173) (lf 122055321288798) (lf 8657838173) (lf 8657838173)) (node (lf 2056315) (lf 96768029818916) (lf 2056315) (lf 2056315))) (node (node (lf 125906229469349) (lf 139651063988268) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 1080990361923141676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273269289) (lf 999902480765272124) (lf 57731273269289) (lf 57731273269289)) (node (lf 70927023841393) (lf 1044943972181000260) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 13355835527) (lf 13355835527)) (node (lf 1532083) (lf 1117019164512288870) (lf 1532083) (lf 1532083)) (node (lf 102762089264516544363790356) (lf 9298276029010826690656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856897071) (lf 1062939681543258148) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5972893719) (lf 3457383) (lf 5972893719) (lf 5972893719)) (node (lf 16845873339) (lf 9371729701549977747484) (lf 16845873339) (lf 16845873339)) (node (lf 105181121531399715726917660) (lf 846775147242684452) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1859795) (lf 81369766592532) (lf 1859795) (lf 1859795))) (node (node (lf 88521357582479) (lf 1008892084880957468) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 1116985074618040360) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 1062930885316018196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889558109) (lf 103365904728124) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 15503532199) (lf 963877534721294388) (lf 15503532199) (lf 15503532199)) (node (lf 729161) (lf 9298167918430513791028) (lf 729161) (lf 729161)) (node (lf 128108608659625) (lf 1062958373106712646) (lf 128108608659625) (lf 128108608659625)) (node (lf 70926621089857) (lf 1044957166320730200) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 113261375774854) (lf 3195205) (lf 113261375774854) (lf 113261375774854)) (node (lf 9002857885867424759956) (lf 8855337958876459368472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 16577052812) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773452463) (lf 1044938477173276732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85232590957988797898440714) (lf 3473779) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221977629) (lf 8412616103305648078876) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811278492) (lf 130853897633902) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16712114405) (lf 1062946279418331162) (lf 16712114405) (lf 16712114405))) (node (node (lf 106113677910173) (lf 1008913529518686238) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695649) (lf 9150539916047970631720) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008067021611234) (lf 10738565188) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224719037) (lf 140749300564036) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 128105521225897) (lf 1116999922454822970) (lf 128105521225897) (lf 128105521225897)) (node (lf 1679555) (lf 9150620990736868098106) (lf 1679555) (lf 1679555)) (node (lf 136904835670185) (lf 1062977064804384872) (lf 136904835670185) (lf 136904835670185)) (lf 141304224686305))) (node (node (node (lf 83418980840614172431630340) (lf 3244369) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564823) (lf 9150296715071022415900) (lf 1564823) (lf 1564823)) (node (lf 53332287332425) (lf 135802974732358) (lf 53332287332425) (lf 53332287332425)) (node (lf 7584194665) (lf 129751902421080) (lf 7584194665) (lf 7584194665))) (node (node (lf 88521223397525) (lf 3539325) (lf 88521223397525) (lf 88521223397525)) (node (lf 139100906021021) (lf 8412724189696705167388) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862815) (lf 135805658841156) (lf 140202833862815) (lf 140202833862815)) (node (lf 2023655) (lf 120958091526236) (lf 2023655) (lf 2023655))) (node (node (lf 11208532131) (lf 1080971124227833896) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 864790088797028396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 1044925282899525668) (lf 131407143297191) (lf 131407143297191)) (node (lf 70927023726655) (lf 1071977669405294684) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1360147564766552102) (lf 1026930679290298440) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 15906611405) (lf 8855392028460266979400) (lf 15906611405) (lf 15906611405)) (node (lf 16846282987) (lf 1071938084704993300) (lf 16846282987) (lf 16846282987)) (lf 3277077)))) (node (node (node (node (lf 172037) (lf 3457327) (lf 172037) (lf 172037)) (node (lf 132503030849705) (lf 1026943873429831776) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 9150548947436481200212) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091621) (lf 122056529264734) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838675991) (lf 3211615) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 1008892084880769052) (lf 12953526441) (lf 12953526441)) (node (lf 16846151899) (lf 130853897355374) (lf 16846151899) (lf 16846151899)) (node (lf 958547) (lf 8707601874500905631764) (lf 958547) (lf 958547))) (node (node (lf 8117414157133615939732) (lf 1135014318682636312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341871) (lf 963857187447603230) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 140747018961024) (lf 123710025212065) (lf 123710025212065)) (node (lf 17114833147) (lf 1071953479344177188) (lf 17114833147) (lf 17114833147))) (node (node (lf 1026919682362613922) (lf 954870335063883822) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 4899528773) (lf 9150422825756193669166) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 108861046964292) (lf 66527500738633) (lf 66527500738633)) (node (lf 70927023808609) (lf 1044956066809086020) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 335897) (lf 3440955) (lf 335897) (lf 335897)) (node (lf 33538661720085) (lf 1135039060579942512) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 9150621013826612281444) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826438291503) (lf 108863463473222) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715631349909) (lf 3195245) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548349) (lf 7084387479601361141788) (lf 1548349) (lf 1548349)) (node (lf 139103053766869) (lf 990890335318802468) (lf 139103053766869) (lf 139103053766869)) (node (lf 2007157) (lf 990873288056700948) (lf 2007157) (lf 2007157))) (node (node (lf 122608365609119) (lf 1080949679992627228) (lf 122608365609119) (lf 122608365609119)) (node (lf 1441222253865320508) (lf 8486340035802906968104) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 59930430971941) (lf 96767359156250) (lf 59930430971941) (lf 59930430971941)) (node (lf 68726792364093) (lf 999902483181191228) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15503581351) (lf 1080971125033140276) (lf 15503581351) (lf 15503581351)) (node (lf 1646790) (lf 8412616119798322495546) (lf 1646790) (lf 1646790)) (node (lf 136904835915977) (lf 127552744915032) (lf 136904835915977) (lf 136904835915977)) (lf 141304359002361))) (node (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 466967) (lf 9150539907251877609496) (lf 466967) (lf 466967)) (node (lf 1108007568553853078) (lf 12013797516) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8855513644349823500462) (lf 108861181182020) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981871590655615122) (lf 3408249) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311901) (lf 9298059818845317169180) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701911) (lf 990895284127760444) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980549845) (lf 8117414153830718210074) (lf 16980549845) (lf 16980549845))) (node (node (lf 123708011454623) (lf 1135014319085289502) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545760) (lf 9298167911833444024360) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099008066820260004) (lf 122056529248350) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 139104664527069) (lf 1044943977013116998) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1044936280432255142) (lf 954870336271843392) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1794255) (lf 8265042170506912530496) (lf 1794255) (lf 1794255)) (node (lf 9150634525732254580904) (lf 1153052355886841966) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 141303956119745))) (node (node (node (lf 117108257235091) (lf 3391829) (lf 117108257235091) (lf 117108257235091)) (node (lf 2023575) (lf 6862945485923151052828) (lf 2023575) (lf 2023575)) (node (lf 48933972287513) (lf 127555362455656) (lf 48933972287513) (lf 48933972287513)) (node (lf 132507192107241) (lf 1071977667123593308) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86322065875085) (lf 3441023) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971869) (lf 9371954881531346681884) (lf 139100905971869) (lf 139100905971869)) (node (lf 8265145767599913156766) (lf 135805658841176) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 113643749955258445950943288) (lf 130853696176238) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1859747) (lf 107214463729708) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 1116994970222805036) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 11812307012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358887647) (lf 1071984266475061352) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11879702671) (lf 1135017070347386952) (lf 11879702671) (lf 11879702671)) (node (lf 647239) (lf 9150548940839411433544) (lf 647239) (lf 647239)) (node (lf 1941613) (lf 846761401870942234) (lf 1941613) (lf 1941613)) (lf 3490073))))) (node (node (node (node (node (lf 1204357) (lf 3490079) (lf 1204357) (lf 1204357)) (node (lf 131404458762415) (lf 1035944475614822484) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449862223) (lf 8855464086054305038408) (lf 7449862223) (lf 7449862223)) (node (lf 62129722662957) (lf 1044919785475604506) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136316053) (lf 3408215) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 8486258964412544385052) (lf 3825639449) (lf 3825639449)) (node (lf 66526426767385) (lf 140749501988992) (lf 66526426767385) (lf 66526426767385)) (node (lf 141303419363505) (lf 1153051256509431916) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88521223348365) (lf 107212584615960) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135011022429913244) (lf 9150620974244193681436) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1843297) (lf 90169484083236) (lf 1843297) (lf 1843297)) (node (lf 136905641238713) (lf 999920074293493852) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528894341157) (lf 117660831105068) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 1135023662652096556) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 127555161129064) (lf 57731273498697) (lf 57731273498697)) (node (lf 9445881521099734106334) (lf 990895278289092668) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000375941) (lf 3473717) (lf 10000375941) (lf 10000375941)) (node (lf 131953275027624) (lf 1144037463741677664) (lf 131953275027624) (lf 131953275027624)) (node (lf 1744981) (lf 9298167937122211463254) (lf 1744981) (lf 1744981)) (node (lf 1135039063399416012) (lf 96768030261284) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10671546515) (lf 3514795) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 1134992876326191132) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 1071955127537877012) (lf 1810525) (lf 1810525)) (node (lf 2007267) (lf 990888684977618964) (lf 2007267) (lf 2007267))) (node (node (lf 52228882915351) (lf 878297595318222876) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114341567) (lf 7822320294045380313118) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564941984) (lf 846758103201841172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17114816731) (lf 1062939679261229092) (lf 17114816731) (lf 17114816731))) (node (node (lf 1368103) (lf 1116999921649516590) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 9297996781644673400884) (lf 7047028807) (lf 7047028807)) (node (lf 62129453998121) (lf 129751768203332) (lf 62129453998121) (lf 62129453998121)) (node (lf 70926889590897) (lf 1044943972181147718) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10470137988) (lf 3350935) (lf 10470137988) (lf 10470137988)) (node (lf 101716973625493) (lf 8412417942723020161048) (lf 101716973625493) (lf 101716973625493)) (node (lf 134155184283796) (lf 9372063007504822370404) (lf 134155184283796) (lf 134155184283796)) (node (lf 140203907735783) (lf 129754184401004) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101165808427158) (lf 3211631) (lf 101165808427158) (lf 101165808427158)) (node (lf 33539064504365) (lf 8486340029205837201436) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890928797) (lf 12013928516) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566565) (lf 7305649328194964455450) (lf 8389566565) (lf 8389566565))) (node (node (lf 7010483411371519295630) (lf 1144021518205829148) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197744817) (lf 8265042157312772997160) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132963) (lf 990876589812842522) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224768221) (lf 108863462883396) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10920940896786378440740) (lf 900827140340645946) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 745549) (lf 9150539925943575281722) (lf 745549) (lf 745549)) (node (lf 132506789388457) (lf 1044956069225103452) (lf 132506789388457) (lf 132506789388457)) (lf 141304358969537))) (node (node (node (lf 1220629) (lf 3293511) (lf 1220629) (lf 1220629)) (node (lf 1515687) (lf 6198817663272125448220) (lf 1515687) (lf 1515687)) (node (lf 48934106603545) (lf 11812307063) (lf 48934106603545) (lf 48934106603545)) (node (lf 62129856946281) (lf 129751902421060) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 33537051025429) (lf 3539321) (lf 33537051025429) (lf 33537051025429)) (node (lf 95509714830349899919687708) (lf 9150539909450900865052) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 105784551419033653416149022) (lf 135802974158916) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9298276040562678857908) (lf 90170691452964) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 864779649745649816) (lf 878307491728326696) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 581699) (lf 9371972902526925963304) (lf 581699) (lf 581699)) (node (lf 108203214782563847118798886) (lf 96768030244900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9445872513900345131196) (lf 122057602613336) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15704998050) (lf 1080971125838446656) (lf 15704998050) (lf 15704998050)) (node (lf 1053962173398220994) (lf 9150666030031676768320) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7449960547) (lf 846758103336058900) (lf 7449960547) (lf 7449960547)) (lf 9482770506746634698944)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 12819226767) (lf 1144030866671910996) (lf 12819226767) (lf 12819226767)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 110016824881924623630630956) (lf 90170692059172) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7822122132367603810436) (lf 3277145) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120705081) (lf 9371702679952213475356) (lf 8120705081) (lf 8120705081)) (node (lf 6241869851) (lf 98417297702948) (lf 6241869851) (lf 6241869851)) (node (lf 141303419314353) (lf 96767761874964) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 121506840682637) (lf 900827138058944536) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592303) (lf 9298239962830412316700) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329689) (lf 108861181755462) (lf 70925010329689) (lf 70925010329689)) (node (lf 1153058410315284664) (lf 846773497975242788) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 125905424130211) (lf 131954482479148) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489772093634) (lf 1035953265466703916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129454243881) (lf 103363488809020) (lf 62129454243881) (lf 62129454243881)) (node (lf 9408965512754617893054) (lf 990895278289256508) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 581639) (lf 3408183) (lf 581639) (lf 581639)) (node (lf 434227) (lf 1135032463510175844) (lf 434227) (lf 434227)) (node (lf 48933972254741) (lf 9150666047623862812768) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856929895) (lf 990882087505199140) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14429642887) (lf 3539301) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751532957909018) (lf 8264925057125391384604) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718556701) (lf 16577331360) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056419) (lf 1153018271563251732) (lf 2056419) (lf 2056419))) (node (node (lf 88521357615247) (lf 900827138327379996) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819226783) (lf 1026913080728453160) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 990873291277959188) (lf 15504023779) (lf 15504023779)) (node (lf 2072701) (lf 8560289139485441769508) (lf 2072701) (lf 2072701))) (node (node (lf 11342766243) (lf 878307492533633076) (lf 11342766243) (lf 11342766243)) (node (lf 5973286981) (lf 8265042163909842763828) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 990900779068653638) (lf 132506789404901) (lf 132506789404901)) (node (lf 70926889525313) (lf 8707908146763358076998) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 112160656171140) (lf 3522881) (lf 112160656171140) (lf 112160656171140)) (node (lf 134702322458773) (lf 7822320290746845429784) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511405016791359471638) (lf 9372081028500401651824) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 131407411994799) (lf 103363623190588) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 50029859676187) (lf 3482023) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860077) (lf 9371783744745506291740) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344076) (lf 120958292983900) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 7852564533) (lf 96767358730266) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140627843072142) (lf 878307491057238046) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197728417) (lf 9150485872852442087464) (lf 141300197728417) (lf 141300197728417)) (node (lf 130307766132901) (lf 90170692042788) (lf 130307766132901) (lf 130307766132901)) (node (lf 139105067049149) (lf 127555160834116) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101716705222821) (lf 1026927929907249210) (lf 101716705222821) (lf 101716705222821)) (node (lf 876635) (lf 8486529196882861523002) (lf 876635) (lf 876635)) (node (lf 136905372803273) (lf 1062971567246245982) (lf 136905372803273) (lf 136905372803273)) (lf 141304224751857))) (node (node (node (lf 46732801187861) (lf 3293515) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466535) (lf 7895918118056491204636) (lf 1466535) (lf 1466535)) (node (lf 66526426882121) (lf 12013633604) (lf 66526426882121) (lf 66526426882121)) (node (lf 7584211049) (lf 990900779202871366) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164998020038606868) (lf 3391869) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139101174472891) (lf 8855401011470265925660) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862871) (lf 127555362160708) (lf 140202833862871) (lf 140202833862871)) (node (lf 974935) (lf 11812470852) (lf 974935) (lf 974935))) (node (node (lf 1008911880453079192) (lf 1008913530189774888) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042054213) (lf 9371981909726180720680) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 90169349439524) (lf 131407277777063) (lf 131407277777063)) (node (lf 9445872510601273245884) (lf 999920075367235676) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1433647) (lf 954873085252239432) (lf 1433647) (lf 1433647)) (node (lf 6241755205) (lf 9372062987713613070400) (lf 6241755205) (lf 6241755205)) (node (lf 16846266603) (lf 999880490666934292) (lf 16846266603) (lf 16846266603)) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3359023) (lf 1597603) (lf 1597603)) (node (lf 131404458745999) (lf 1117010368419266646) (lf 131404458745999) (lf 131404458745999)) (node (lf 925769) (lf 9372026963314640552008) (lf 925769) (lf 925769)) (node (lf 110016824881924623227781164) (lf 108862389731398) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7822230220957885309060) (lf 3277149) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622761) (lf 864776894657429532) (lf 12416622761) (lf 12416622761)) (node (lf 16846135515) (lf 12013649988) (lf 16846135515) (lf 16846135515)) (node (lf 1153054011731804336) (lf 738671708655091732) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 121508719730837) (lf 1026927927625547800) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228341791) (lf 9372080982320913285148) (lf 4228341791) (lf 4228341791)) (node (lf 8657838169) (lf 127552879427688) (lf 8657838169) (lf 8657838169)) (node (lf 8523849851) (lf 990888686051360804) (lf 8523849851) (lf 8523849851))) (node (node (lf 125905424130181) (lf 878300895061114926) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 1117019159478976556) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 1044938477039059004) (lf 66528037642341) (lf 66528037642341)) (node (lf 70927023841377) (lf 1062958370958917700) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 1135033563021803622) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632852) (lf 9372063005305799114848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826572574767) (lf 1071946880798015524) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5972893717) (lf 3539303) (lf 5972893717) (lf 5972893717)) (node (lf 12819325083) (lf 6862999529118679597084) (lf 12819325083) (lf 12819325083)) (node (lf 105181121517887267174711324) (lf 98417297096740) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1859763) (lf 990873288056537108) (lf 1859763) (lf 1859763))) (node (node (lf 122606352326807) (lf 1008913529384468508) (lf 122606352326807) (lf 122606352326807)) (node (lf 1441187619047702584) (lf 8412499016312405999656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 1071938084570775572) (lf 1876069) (lf 1876069)) (node (lf 70926889492573) (lf 891816092124102716) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11745419427) (lf 1008913530995081268) (lf 11745419427) (lf 11745419427)) (node (lf 860233) (lf 9150611980239078457396) (lf 860233) (lf 860233)) (node (lf 136905372803303) (lf 1071965572361470022) (lf 136905372803303) (lf 136905372803303)) (node (lf 70926620958785) (lf 1153043558988234840) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 113261375897743) (lf 3227973) (lf 113261375897743) (lf 113261375897743)) (node (lf 9002839869819446395028) (lf 9150485864056349065240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 98416223944724) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203773255855) (lf 1062952875682791484) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 102815008792731) (lf 3539315) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311925) (lf 8486403079600620503068) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298154428528259072156) (lf 135805659381870) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16712114389) (lf 1071953478673088538) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863954589) (lf 1026927928028200990) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 8265105207707556298792) (lf 141300197630113) (lf 141300197630113)) (node (lf 9003074085041039229092) (lf 108862389715014) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224653533) (lf 108863463030854) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8560118009301034123428) (lf 1135014320964337722) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794253) (lf 9298194943326812946490) (lf 1794253) (lf 1794253)) (node (lf 9150666052579048063176) (lf 1071984264059142248) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 141304224686273))) (node (node (node (lf 83418980840616371454885892) (lf 3260753) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2023615) (lf 9297870667660967264284) (lf 2023615) (lf 2023615)) (node (lf 66526963769429) (lf 16577036376) (lf 66526963769429) (lf 66526963769429)) (node (lf 8657969261) (lf 140747018862680) (lf 8657969261) (lf 8657969261))) (node (node (lf 88521223397517) (lf 3359103) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557138589) (lf 8855446047466539712540) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699612375) (lf 1112519963132674118) (lf 140202699612375) (lf 140202699612375)) (node (lf 2023639) (lf 122057603154014) (lf 2023639) (lf 2023639))) (node (node (lf 1351843) (lf 1116999921246863400) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 1026919677798285356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 1062939681409040420) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 115457138711704186634747966) (lf 1062971569662165086) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1360147564766552102) (lf 1035937878545055816) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14832738445) (lf 9150539933640156676168) (lf 14832738445) (lf 14832738445)) (node (lf 1958123) (lf 1153002877997809684) (lf 1958123) (lf 1958123)) (lf 3326229)))) (node (node (node (node (lf 303109) (lf 3506479) (lf 303109) (lf 303109)) (node (lf 132504104607919) (lf 1035951072684589152) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590605) (lf 127554087403624) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 3277151) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 1026906483658686492) (lf 12953526425) (lf 12953526425)) (node (lf 14967070875) (lf 806234503185203220) (lf 14967070875) (lf 14967070875)) (node (lf 811091) (lf 8781388850795878055956) (lf 811091) (lf 811091))) (node (node (lf 8117414157133615939724) (lf 1144021517937393688) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 1008893184392396830) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490593) (lf 693635715870965780) (lf 141302345490593) (lf 141302345490593)) (node (lf 16980599019) (lf 846766894463025188) (lf 16980599019) (lf 16980599019))) (node (node (lf 1026913085091496068) (lf 963877534318641198) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286983) (lf 9371846805035894243374) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 9395961924) (lf 66527500738601) (lf 66527500738601)) (node (lf 70927023808577) (lf 1062970465587003460) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 598041) (lf 3506491) (lf 598041) (lf 598041)) (node (lf 93091568025198314593337380) (lf 1144046259834699888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134155184283858) (lf 9298194966416557129828) (lf 134155184283858) (lf 134155184283858)) (node (lf 110621361578709332567834702) (lf 11812323416) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 828750302635278484) (lf 3244397) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738222026805) (lf 7379535384781250838556) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733455517) (lf 1071955128611618852) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389599349) (lf 8560280123490093989908) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421577519247) (lf 1080971123422527516) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441222253865320504) (lf 8855274917277769089064) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 57731139018789) (lf 846761401736724506) (lf 57731139018789) (lf 57731139018789)) (node (lf 114852675792889672658419772) (lf 1044938479454978108) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15503515783) (lf 1116999922052169780) (lf 15503515783) (lf 15503515783)) (node (lf 15570903238) (lf 8265096210403906191418) (lf 15570903238) (lf 15570903238)) (node (lf 136904835915945) (lf 129751768203352) (lf 136904835915945) (lf 136904835915945)) (lf 141304359002353))) (node (node (node (lf 10403094675) (lf 3162439) (lf 10403094675) (lf 10403094675)) (node (lf 319511) (lf 8265105198911463276568) (lf 319511) (lf 319511)) (node (lf 9076798001593970114710) (lf 16577200268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372026984762365821102) (lf 9530179652) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981886983952629915) (lf 3424633) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538661785629) (lf 7896161312436369653788) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690001951) (lf 1112510066856788028) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549813) (lf 990876586591584282) (lf 16980549813) (lf 16980549813))) (node (node (lf 106113677893785) (lf 1144021518340046878) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595480224) (lf 8486529186987256873000) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099008067021611172) (lf 127554087387240) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 139104664527037) (lf 1062958375522631750) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1044936280432255140) (lf 963877535526600768) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1925327) (lf 8855446067257749012544) (lf 1925327) (lf 1925327)) (node (lf 9150666052579047833768) (lf 693635716005183508) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 141303419248833))) (node (node (node (lf 99516339658901) (lf 3473749) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361316282518) (lf 7379454319987958022172) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526426865689) (lf 135805256433768) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303419363565) (lf 1153042460416409692) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 103914386186389) (lf 3473791) (lf 103914386186389) (lf 103914386186389)) (node (lf 864795044787683484) (lf 8486529180390187106332) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9371954918371161194654) (lf 1112519964609069148) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 113643749955258445950812216) (lf 140749300826240) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1351717) (lf 107214866432044) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 1135009369000722476) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870067985174806694) (lf 108863463456838) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358887615) (lf 1071986465498316908) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 16040468655) (lf 1144024269602144328) (lf 16040468655) (lf 16040468655)) (node (lf 778319) (lf 9371909869724328706120) (lf 778319) (lf 778319)) (node (lf 62129722712165) (lf 84671925354522) (lf 62129722712165) (lf 62129722712165)) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p31247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c32f42bb846a0cac15d51159ab603ac69d4b558de22d52889c235057544462fb81e2a21f1ce439e8e7ea21b05dc0f3445b8dee116a885c16d02d20a7c1ad48d391a61a82884c5f70cbd441e00680529f5b084c2fb8fac900f229c4035105912621ca86cc14121b122f645e88eb10e5440e059816ea023028480848a391be228a3ffc7ff11d2214a880c17d0031429624990a4a1ff43fc1f3508d8dee423287fc5f50be61aea7d6c1e9001e0162468c40107fe3eb243ec8d110f943f624f80dea1f705f40f450c58a3e431287cc7850a0143de014804ea1eb0db435d50f38bee0f9a876c0f721da0122878c29f06b143be00790daa1db0f5c06e50eb82ee066a421c8c9108543a61098054912723ac44950e7a1aa001402950e59fee12d2871c4930a014386249877d0a36140286fc2130bee409286ec05f0edd436e2fb81e8a1b3017c86bc49f01b943561fb810f0091434e37b86f30a09434637b86f309f522e6010853f038a22e41ba50cf822205c2866c3d32197082402a47078e0e1aea864c6870cbd431e0bb81e8a18b1df428047498e921d5435d50c382ee067a860c34906aa09fa85fc3d5217b08e411b8018a17737142898dbaa1731fac32587e4a16f04ec27e50b58a2e14342898fbaa1670fe40274ff387ea3fca858c135027209fa461c1ab0acd140e45088c289ff140c1ee84fea15f02a422c503f8de60cb481f478b8de61e2a856c2a503b942ae38b86eb0f2a18dc3bb50a9846601fc14c8254a14f09a41328150a14b147426a50a390aa21ca850c32706b51c3e378870e888f1bc422350678de2173c80247138de21c4a47bd06711ed427e47588bc9fdb1bc47f6509d854e3fb284dc5d12121426619387cb06c10ab611880cd0559425e11882aca12b2124849c8f911ed424637882a50e19423e13a836090ab23ac42a44478baa111a846c41f08b5422e44d88e910e1213e427885111e920964708824a11301b4120483991f220e22ddc5bb210d3d767ae83991e9d421e0da857a817f09d405f42538db60a7411982f9032a094a842c5470d75420e0a68240a07b1bc4152903ca1031bcc277878b04ea117a822d045048141fe37885cb0e1941f6378903ca0f71b6c30e8764a0a71ba41449052a0f31bc415286d30ba21c3283bc3310cb9415e36d9056a0eb0a74193822106b541ce04384d0a0e31ba43618fdd0e0222168338884a0df0c3c19b482b81da351a3f8c7f1105509061178240a0db1bcc38e8786a0d723c443e506984660be414a86df04a9419e47c88da9023233c4085065909a237e47088dea0c70b4c82a50618db61da282fc7ef11c909661198258a0bb1c743b3505b9022233c471505984660a5412a50578c3a1d9a82ac2910dd208bc362818120a71c0411f814d904623720a4c14904ea0532828c0e91a75413e36f8768a09b1fc4427504b8a5e155245ac8cf1169412637886d52082099c38650478de21b6414d870ca08b410c05c48d191e21fea3f9c7f311a21a82821c8230ff54106297857a904723c4411503f8e521e2a416c7f3105a0982407c8e1101d22c647c88b0a07b1b4c38648cd919e233281dc6b304fd40e638e86baa06f212419b50358de60cc43c5878d0d661ff6101827e8fdf1fbc3fe5033846a1bcc39486baa06308cc12942578466095a817c719055708c4155502d916223e4405502b91f22212814c71d0f11409e2f8902582ee078a626cc4d00e5408e0ba81c0989b21643fac8c90fe91dbe24c80dc84a308cc128476b8ede1a943b54b538de21b5452e455f8dba1db22acc6f116a50d8e37a81b90a6615e2064c5590d4e157a060c0c904d203021afc36304ca0d7a625cbe518661ed461b4be797ce312c3cc8c4ca043017c06e501f8dc2155280ec7cd064e1e2a80dc2a303b9406606380c5202f041c80ac0270091404e063813d04fd404614f900f82b2031a1a9c353068e09fa45cc85b0b561fb63f688b8a01b0fe4805c029009522fe45f885791b2215a804c29d03ba09cc1ad44518dde1142803c3f7004e045608a8048a00b0a84389488d90aa23ac446500383ea2d6e130881b11c220c21c9c36907252d663788447854a1c4a220c4410d52111a40ec6a50d6210fa0efc8cf103907660ec826703bd2976152871094b7296c52e8a6108c2298a5abc08708852d56153871296a70a9c3884b5196a22d645ad846116a92d465a88b5708ca2d4a5a8c46b08ee2d4252dca5914be119452d4a5988d611dc52c5001837a14bc2bc4fff8daa1c2a7fec1ff0cb93fee1b283f10a7600841ba4ff9852a0d727fbc8c9112d3fd61b283f10a8200941ba4ff38be20f9a7f8c5eb07cd0626012836506ea0624404c85b114220227f7c49b0d753fb6369870e9fd707f402a4fe98546075a7f3c29f06c13f9647888d290bf23a442f4fe384c2208447c882c9fb70ccc38e8fda9fc323a43ff4fdf89521b243a048a5914e22927eec41d08993f6e37984f50f821e2a7ecc32d0e520aea7ebc6cd0c0e3f1a7eac41300b13f4e14f815f01853f4637986551f9f06f42bf4fcd9f9a31242cd8b6a9f9b160c2c48b709f97160c2c38c129f9306d42bc4fc78b0614b42a14fc5850608bc0c382d3047d3f0e05284589f8307540e6827e98531bb43778c28973b0c341878b9c9f7f00dc1ca4fbd85060afc19c45678a5a159a37dc6e90df5) (ReplayFast.packedGroup 6 0x451a8f3c10100be03828f2c1910031446e202911a90ff22b443f502d835640b4461444d883a113421b906b110d47661b491d8a3c700e413f475d87ea1d7421e84d68a6b05f429a51e18532031a8efc1e303ce06c419482189f7b102c7de51dd8012013a8edc3f921ed47662f5914ca3af0fe402651b98db246e28eac08d0dca023a8e9c723057517be29084d48bdb17bc2f686baa37f0fd48df51d1811a023c3729030a39f189c1f3872f091612da8e6c17d0ab5472e34687570c4d47262258380a38f449c35d85ef07cd47161fa8624a387167454551c1842607a28dfc6250c521d5c34b51bd8af21ad422c5185880a46128ddd0410cb90ae625182b901c146e614d870e80c30184212513f8026067a04bd13f04a9024604b8007012146de2f881e2a36b128435d51b3a18a08248958139026a42c47e091b186a208aa8d7c213204d46b61fa862122431d743a5912722421aea8d5c12f22c546861f791a0a353103402a51a7885e0dca874c41321d146961fa87570c41468e29f8374a34310c41b9519f852e09528cec71d0f1d466e19687290f1d42162a69084a33314bc2bc486d8a8622b4436519787a60f7c312519580a600c413f441f883e11628c9c5eb0d0218928c5d1130d4a1abc391918b0c4d4646345855aa31f17ac33e8624a3171a2c8c5518d83fa409a8c5c55b0c51461629f839b2309462642f8852a30f14fc1d88374a30b0dd42b2885310be0e0a8c1c32922254606273889f10c945fe36e8768a2cb124c2048ff291d71a0c475877d22c945f602a8005008d034e02d80e901a545ee39582baa2f3029c0558018a2ef009c0235175a2620024023517390a6123c41a5171853240c28b7c41321cd45b60148046a2d70d5c8b4c68f16ad459e06e8007008d45961f286588a9305e42a4516381ea40828aac6b108b545168aa9144a2c310ac1b9515f82ea00628aec3570d0e08aa8adc00903c5456624f88ea86f310c41bc514f8efa1f9a06ac02b229d000e7f0848f01aa000c41a5157891e448e02d80d4a23715941c151178706190632088cb10cd43e63b8844909fd438605d80bd04fd15262a4856b0a69431610490718826015a829c3df03c5404e206803500b13f762b781c09f9717dc0f24fbd8ada0e4a66fc40d006a014a5abc1d1045929662098fac9207028480948b9876222e247cc6c520a523c6232907091df104c88b48eb881e4312474c40f21f1230e37688c291c31b945ab48d9890a29622b3c6ed0acd15a6376856886e70d941b9437786ca0dda1bcc36506f10dc61b2837086eb0d941ba42af84620aba226c6ef0899235e3778fdc8dff1ba437f47038dd21c0a37ec6e90df91c063748700889f1bbc22747798dd61de23bdc6eb0ef51dde375877681a3011406840d5808a03521bfc36706fd0e0e1b3838291ab16147e540d3808a034a11fc22f047d090e117824287030d9c1c048d3861a3ef2468c0f52235233e2099122914f104466f485187fa2342423c40f21c12106428884090272144409483191c220c2422c84710891fde42387f690d723ac4354889914e2222440c8a7110120064538800915b233c45648c991e2234a462c8f111dd22ae47888aa907723c441d481791f2205a401c8f9100522864508902911f2324447486391b2218a41ac8e91069226e47488c490df23a444d46a191ae1a82436c8d50d410f4643683d090d721ac1e8486990de0f4241ac86907a1098641a8260906720cc130483190620982417c82f04c144d61b283b10a7600841f89134a13b1bc484e50678fb6419a855c31d2155421e37a90868b771bd42dd50af884642ba814c6f3205141fe152907ea09316c482450418dea410283ac7cb20e94076379901c9fff1bc47ff50058de2401252ec6f114b9400637a90009ff70ec47fd439586d20e521c7c369071d3efe1b48fbe8f0f1bcc3c3478f8de61e3a3c4c6f30f1110961b584248e231bc4388470d8de21c32385c6f10e151e36379878c80cb08e40324255846609522bdc6f50af53f3e37a8fce8aff1bd42bf45778dea15da7e2c6cf1f893f2637a8fc88af31bd42bc457d8dea15f21c8c369072114d61b685349f871bdc7e144578dee115a22fc6f708bd116637b845888bb1bdc22e512b882644aa83cc7cf20f12d4e2e58b5298531ba4614515583fa04bc02b83df2049454e01a840d1fd5227e464889ea2a31be42d6514f84fe02f4123808ca29b102c1f35127892e449a8a5c3d307ba13428a4c12f0ede05b40068063068a0d440289147840209fa465c8a1119545160fe817703c240941ef85fb0576015a8a1c7730c8542de20884930a3a42da865c413219545061fb804ca27f00ac0cf513d868a081c115513b8bca190a89cc00f03c140b681681c6a26f0fdc087804ca26b0dd4308c8bf0c2144ce0bb91318bee44be0ff81e2a25b1cf425a4fe584c21a847f2882e834b074c13f419d834a00240ce512b8066085402a5129852a0a7c0465127892a1aea892c29f052a024a41bc26110a220da891c213221143ee2fc90faa20f0ef42ed4cdf893e05048834cdd99ba337c13f512186d60f9a7c6cf870e6e3e3288fd11f01d603b46ef511f9bda039c7014fd9846a3f6288ec9e113da1e744f44897912e232442c5107a20e03726a4cdc501d6352288dc12f21b94466393878a841f083c13f51178efe)) (q (ReplayFast.packedGroup 6 0x8dc0be9126814f029c604416b8426480402a408b81163ccc0b54a518ae60e5245cc3e9097b0d9445c40ab878637346de8db3089614341da8bfa814f0f941ee86f50de6198a045c499092605a485380ab097a45ec1a7875b0612029c26981930116291e3728256897b02ac249849902d2429c1f283d703ce079460f8013001208dc0bb817b02fa07fc10880a703ae05448e8868304fa0944893875314a21c149268d891a7a35ec6b38d7d1b0234940738541148d02ae53084bd02d2126424983e507ae0f7402780a722f6079c0f2823702fa08440a8827d015a449c3a98a5109a61b5c52d8fbf077a120c2ee8dbc814f126424983e1069e1d6c184830509a608cc372832b02a209f405580a72202449a530c49902d20f9400481e71e6645ea52fcd750a82375252bc3e91b4929463a986e109a5120e2418a5114be294c2358a5694bf11cc2368c0294a3120c5fd8a51090a2ff2241ca630906297c2408a608907121c2418c2494c711a4237847114c512f6249849902d20f9425e84d30eb61d4c8bd8bb702a209c413e912702fa079a5dbc277065e302225ec171097a0f5c1ab8495176d2ec65de8ad505922ec25dbc443202e342225ec4bd02d2126424983dd0dc21b5c799917b176e0d541a4835702a23f2c52d80ad04f216047df83bb03ba30125dbc49922f6160424987e50fd61dfc323864b0d0e054486d826904f205dc0eb83c518090ece1d98c0694cb0ffc286841a948f299457a8485148d2d26011929094cb2c045328069176d16662cc8b48a3eb1b148fa52998b262c1294bc83911d9303e2d2858f181d4a262c685a30b4e2daa908c3e507ba43ee37a86f30cb130161db8c04983f0f941eb804f0012079a60ec03707251f6e1f283dd0f8e1f6c32c4c1b8a7614f465b4c09a1b643ec11b912694b7195432487e091b3296c46c8c0908da119c60f4c09983a11e461248d988fe23642398c1a812300ac048808f04664842603c3ab07423e422cccc071812169c2cc8b629813301c5b885a11885301e2d185a90b3a2d825a4cb491812301c2cf8c129813166c2d28c0896932d345a78597169105ae24b849907ba084c0b5917b1f9505ae0b592671f59455e2f28401106943263be90c889d7049422484eaa28321548d04f3183ce078c194820d04fd3ba624683ff10d5136640b880a89a7134c1eb84d89d373a6c77444b99fee12e2796c11900993c961a582289e4303ec3b74f1b893e04cc27e4ec9843a078a74dcd75114f229c796810f251238ca453d14110b23fdc3fa88531fc23c6c74d801d114e0fac7928431252e3cc48eb80f7021a3b24790805b091e01de8ab8077059612da94bcf1b1d363c942188e3307d6450442c8ff7114e4a2407b810d1d923c84247873d096d034e24780d2a2fb17c40f351419c664504796810f2511450678d8e9b1e4a0eb48d050cd912e12da799c34f02e13c6e6ba8ee91e3638cc083917c9e5f0dcc44b84b2914f35d445380e522ed229e7748d751d3603948a08f2d01da03a47908ec9114e475c79848a79e4a0fbc1d68f1b1c66468486688a710ae3ccc7978875080219ac92251419aea03948a0529584ce0312949c3f920294a461f48372a51f0f641eb82b301c2004c0f3528d805e0e02945c021075e469a944cf1b22fb35d40fe917d07a60132943c05f250b0acc07050cd9aea0434023804d000a433471952838336067c940c5c3208d09963c6878704ca49fe352870e8c571b0437d46238c460f64315527d837a15e293dc2790af549e638e84ef203942f600c90bd036e09fa93bc71f0e420f9a93ac31d0eed49ce2c28566a4e3085c09c8056a4df0fdc08784d094bb1fa43f386d314b949b638e87c10ec949ae3628700a4d31c6c84b52678642444a932c16305ee0d728d4c0352351498e38b8776a4c31b2414682d72111497e3df83310c9640a292ec6df0e46444c1328329204e40c292dc79924b30c4c19d52578d4a1aa4277845904ea1e2a92ac6470f19494e23288d6a4a30bf4854524f80da02e215dc0d7057530166028b4f169616145a44c05a49e167c2c98c04a49f303c2c48c08a1170ffc20d908b09c949362f58626a4971c743c552498926491e20783e6a48b142c20d45ab8b561fb443352438e46079a920c17707ca126424b902503ce07ec889523f86661e3a91ec5150ce2106a91dc4cb009948e64088826901b071c4068542a3671a148d9514981f6452291bc3e50c4948d607d849909a12036455880ca4670f942685231821e475a917c0f502664082916c6f10bb147b61c091ed08da01ca915c4110276014a914c7570a4213541f28620a44f04cc0b6522586ae08b2911c83510e14886438841aa43f1d5c267521d90c621d28ddc5eb0d020824209912b2376189290dc13b218943fe1b490fea43310241c95217893e053a90ac0e522d9484e2f5865ea38317dc8e0521180ba09fa907c72322254836013920b87f2012a904d18906e9481e8a381438286014a902c1fd00960154901c3d92403003c0f151ff8a5e1aea8fec41100a547ee43183d0a3f3009c07e8048a1ff102c87f51f787ee041402451f585121bf28f9c105009947c639491ef865a1e228d0c023234147b623a8461070147ae056845ca3d3112c446c373111a12228a3c053228e015244cc29904a91fde3fb8898841f082c1075147865e) (ReplayFast.packedGroup 6 0x3d1632e865b066617d472dc4f50f15366e6cd8e5b1f7e3d128bdc49f245d036606c917aa3d302dc8f443a7874e446a92dc159152d1986204840f0aed196e33083df0cb50536961814d23e93d76285915711223d728e4c05f01b5457e1b4803922bd195e20191c88ca3194432b83e68e7f1c5c39f925a8e831c643a052cf8d9e090288ad1151aa54b36372808711314b2e14886fc91df0a4c47752a98c5a1dda84ac31925511dee84a877aa593027405c52c78352071a427c6cb04811cfe427873ea58b17445ac52c38d8a08fa960c295257f1b7c81852bd8fa60a847f652bb80fe030a95cc07f02352ec63628bb0a56f18dc3d1871b24e94ad638c9096a5670cc43c652b18e2e1de2957d1b916b20682956c84921261dda955c71b0ef14aa638d84e10ef14a8e36c92a2a54f0c941ae52a585360952951c29b0e214a8614d86d920614a7e34687590c4d4a763b1862687a3215c1e8529b86d20dac54950a185421f1c850528f825e03dc8768049001a0f4c02952878dae1562927c7610d7548de7ec84fea44703fc94347e58eb61f9290fc103251e013290cc3e30cc54816206803519be0e44092844909cd462e8c58f50a1cf104409d90e684a30a641284645806a21e432288cb079e18fa774c3eb1dd148062248394a3c70f8c00c51dd841246a28c5cda71f7e399a8c0c513085a2fca8b8d2230835190620286411e6545862978576a2bb004c070515b8166141c0b750cf81c6004c0f0412d8696433a031c063025a03728a6c10d008d44b6124819a8fcb04243f24f3f8be23cfa880c5530a961aea322c40d10f221c4465886f09d21394092844900b20e540f785610c8942e61eb9236a14f0a24121505b88020fa48d090a32479414e1188317106d15a62968568a03f0acc0f2486d875e45822f4c5e50bd221b27f2c5eb07ea492488c83e69f7f07f47df804b000a002482980549f7f07f41e983d922b648127d6c3f90be2012c0048f9583c6079c0fd918a87030e94017844b23020e027aec48d07e644b27a7c021075a4a4279fc1770566079a30cc3f507ca186426b4f33805e0e0a741c17703c139961b98e35912e12c2719c05302de00c401990c09aeb216c612c5030c19307e2a78622981f16bc8004c098276337a34ec4930a36487a21cc4931fe510d621c869d08692ff6143924e976f027c46b4bb185121bfa01bc03723c52e06473870096ff071c5bdd05b0e012de60bb81a2886f107421b4b7586d245325b9c52d1fc92d2e01a840d07212a5e14f835c9527029422d40bf817e0d72523c14d048523be23f86c30dfd229e26286dd0ec9202627a83330f1914d629a8e291c6614ec71a45358a6a14fc2a08e828a6b399c29e8e6488b3116c90c845889831ba4149809b106112fe2e983c2889b0b6416f82cd174502ae055821115260afc54b421181560b0c1648b7482d7303c5a7858b169502ae54a8b7305aa2dea053c0a717022de415f8b7e814f029c5bd82cb16e9029e16282d716e5022e1d183ad1f2101f6055875b0ea605ac03e808b0f861f5c4678d088117022c055875b0ea6029c260816c841b137c22640a78932124c8bd8bb7014e084c106416b89320f941ee81ff0d0e029c7ec865e80fb02ac3a9875b0982022c1eb90f722e201f2042c09f11e101f6055875b0982125c24c807d24ce45ec0b6407d87ae02ac26090f722ea1d4c3ad8757010a01f4053816b0dea1924893856b0a5e15cc0ec83bf0b32229c7a78f5d1e7e3dec2a08bb082d7124c24c808b01561d4c05382130422083426083d721ee1d5c04283e507ba05ac893853501921a0c32c87c302d90836050815082d709f490881510fae05b2055c3d702d6083425f808b00fa126424b80ab21ee183c3f28bfd183d1f961a783088c1f021c523416b841a01f41f2816b069e1f9485c86f30c1e296c0f1460f897e1b94184416b80fa126424b8bfd1012022c0b5815907ba3eb468440ab841a01f4045849509260f7413580bd053e0a8c7e187eb0fca42e433f86830c8e0f141c7860f0d4e407c60280ab01160a6414f820d097e0c241eb820d097e022c03e829f2172125c24c8bfd23ba436a3edc3af074a3e52307c49508861c1430740ab892602aa30bc37d1f4d183e24c83e507ba30247ec86628b63183c1e48616841b1c1403e808b092e12642698bfd02be05ae85c8fca810b08d435580a7042607fc648407d8116126424983e507c20f7437882a702d6296c2d8810b01761c443418d7509a6021403e8019041a23bc01d856d0cba1f6c61248ef87ca084c4778c09046a09fa106c3e507ba15bc106865c9aeb1a0c1f283dd0fa61ef4467865f184b08440a8816c980f0834108827e8e0b04443ad84d28b6305ac04582a70e221bc42d8810f018a09c405091270ad61f6c0b645b1854e1c4434186f107ca0f7438285b10cba07fc1098d088e0b0f94382912704e20312382c56b0a6905ae1f283dd0ea61b5c269810f02d6342404587530dae134c0888705054e0f941ee81ff0d0e49048ae865d036a076a5fecfd924ce1f92404c3570d0e1faa045c08b10112ef633f924c8117022c08883dd07ca043c0b592411a1120261ee83e50932022c087816b0982124c684835703fe1a1c0b7915d0cba1fac85381b50b7e076a0c5c3751012062a531c547224d2986681805b1a0102a6054801894b7))) (q (q (ReplayFast.packedGroup 6 0x19dc33583831b0e36344368d8a834b04ec20890b70a3a124c22485010ee206946c58453251a30246bf44538cd6219c465913b042b07bc98641a58276104428e84930a0242dc224802118d20fa42a488e90f06363433b8517083621cc438885510be3fd47a78ffb25160dd49468d67084e361c69285371afe042c01a845308aa15b480984d1042a192c0d245498276211a1e8c3d11fe906962a481a518ae00ac85f41a584fe069438385d8a6d3145c60053678e7a03ac25a486d8ac221b2301c8ad0a850006215851307d20d94532887310aa180c94880011dd149161ff9244a6cb1f0c8145363825e3c82989c87514c947de96682550dbe134a0ebc1b103ad47b6191835a8c2b0fc41ba88bf0c29436610981e28caf00bc32b485d806a4d82422c84510b921ae2f2840510d53d6e1f787da9e671f7c1af4c4d864e1e320e9c3ad1aa23ccc0e984011df9074e77d8f3300420fa41b281d3189a3bdc77e8ee30cd617947fa854110a6184498d81eb1d86487c7764c4d80420fa41b28efd1dc619ac2f28ff50a82214c42b861110ea07ac20d8eed0a0e43647968ef483a73bec79983e906ca00a40e98ef71dfa19ac2f2935b1dea142c20d887310e2215498d91a11d863a3c07e804683a700a401083e906ca10446268caf195a3bf477a866b1eb6106c283814321b2214c7fd83751df214dc02583d9204a4d5c0e9820ea1b3104442f91571d86050424f8cdf09fa3bc4224928c9eb70d94439887110aa455c8d090d8989b00a401083f71de647dc80380491d863a3c072805b016e2d242178c4c9e673bec8f6933508260fa47ad8ef11dee437c7718ff510a6215c42f886f10ea084c799856126c63bd4246850b0836015c33281252626196a9b1cee31fea084c429841307d20d9402a8005001e47dc9b1931b1d8547b677d90df266a104c1f483651de23b8c1fe8ff510a6084c02a8057000a003c0a08ec3008a4d8c41a848f1dea0ef48f653638bc6078a8f6cef1005e0ff4779802107d20fdc80380491d1e03040728105251610bc05b8a4f1d86214c42c84c700b6217c3fa91ed14a5436674790d91d854d1e0139346897312e442c536187220e542b683c4a6bf0f141c9535d80be052a8abc04522ad4d6e1fb900aa6b3179430953578052430a301c3cf10aa224c1b8860309614c76022931ca6ab232445988c2a2af123c8ab53539d863a3c09280d2a6734ce420d5351887e024a2d8c85b0a0616c29a7c2d702994d362a0933e9eb70ff41ff8f5aa693217c32b488da6964d24446534b804610bc44653499d5610ac8038f72a34700948d153478226011a9a2c0a104fd4d0e0bb912ca6831dc489d533f8bca184299ec6750cd63df299dca6521462d22994c40d26514ce68ab8870834b072c0d25023856607822b7c56f204520be84b883b105d4c6e022931aa66f0acc1825335842646a2978c3f725e1479e24c91e6840b081402b8325045147960cc91e4a6670674834822ca27f001c89f4247839e091c0ce530582464c1408f41438062050a998c6f30dee04ec282424984920424997c34b06114cb61eb83e50c4d451e0199146a65700d466f8135228d4ca637a86f7006a0e5230cc3f50c46186431447ff880219c428b841a81a746843ff80d29f7310041ff8fb8a64f0d2c1ab8d9aa64b0d440ea822ca64717c43124f0d9e1a144478451c787ea471a97bc3d325ed4c86200866f08354c7e202928ca63b0ffc98dc49110694c663458c1ea23700bc88d4fab88020ff47d553178be207f40f253158be207f480f4817847208d407041f59016205c0fa53138ee213a2988c4110282014a8dac4a32369460e0f3918303c54c3e00980da826304c48af80d4a61b104409d8056a617002c00b819aa613148c0b6530788b61412982c05f01c54c0e1e983df0c514c063719030a5ff1a94357855aa32b42c48ca522d8dea48b209fc13f1f814bf61138229053a076a8e6c5f103ce4be48e652fb85de079a44dc89b10e1450e2039142a5131b6c2ad4b49885e2d2291ec0a1228d1cfe05080c2889b1e6439f4003808a000a1c0c403070108462268210a2af0fb48ab522987ea48a28c2c401247923ae012918490db103c475414d851205323edc02110d9022e1da808a87730ee43ed416ba51205aa03ec52100f92d5e3458b56a4cb0a549325187803e461a1bcc02306f123e611788f8a4b70c9492d52c385124b0a955c3192555429e36290a694a3102c52847058a421c12796c3f71e594976179925ca4d70a249355269863249a2938c41324e14566099915891871624461461187e218441ba4145882205141988058a5830be496052f98be24432928c7d12139183e14c860ea11b1b7c92845f3814a42322a4c5f30a9142be37b90aea0ff1b5483f52f787be189a97ac7ff06e94a761fa929ca5e70d2c1164097812e0672978c49916e9446e1cd911aa5df428c1ba516586d24592976c49901f61352975c5f10c4d139e24684e6a5d31b8c2aa5077a0ee1962973c52f0b6a3f22896c02b2259437608090dca5cb0ff41d18f32a5c7428c20d52e182664b82158c2b103f60782970c49f01f2037296fc5f10562079296ec2a70e1d4b6e21684b2a5b30e647fa52d781ba0f7402952d580f60062969c4bb07cd47162f891c4a1eb0dac87a50d981fa4362968c6d70e1548be2fb86851ff9) (ReplayFast.packedGroup 6 0x34842298d589bbb358c6908d59214635925c8c40107fe37425c7c6791bb92cbe5c78b2f0b262e4202ec05d0296047c13480a123a1493e33c8f808c7f232c31f4f5f8d1a3d7a889c72324ba444c17a808ca3cf1a348f3474f8e9e493a9aec0e301ba0bb4116535985de038281dc6ad207530360718120969b05ac6098c0d0b262d32098c10b0261485e90b80e08393073c0e4827ea66f03e499b515ba34221647fb87f50862034c02d886d024a456c039461986ea0dcc29b84270c31293e05b842f149d4cce34581d10a9e4ccc98c534da486460a9a5d09d257a05c29a1c6d30ed14b7e96f8374a67f04241a58170a6630f9426b52df8a6e4c8a96bc1fb25bd4a4628a8e24a17342e42509084a51f1d1435d528b8be24a728cbc68b232d48f68dc870f0daa0682911c3270cbd469e10191a6a4431aac38751e7869a08b28dac233046e066a7fec5f71ff9469e103827ea2e71a140ff8226a27700c4192913aa2c748f4029515d9f82089a80fc2b3203e07841f2915ca27748b489d513d9fda1c3c36b84d6a2770684383c2330e0d436e0ff90daa21307fc88450fda4460f9480f456f806615ba87cc7d12371437e3478f5f869a08a2333c5e50a76199c3084ed781ea3b5a5bfc29116fd22fe45f8f5ea17f150430a43af875e0e747d2489b9136450a851c7ff2146114a85ec1fd26193ef6139857e9f5707447bc4f818a22106a7bccf7922893dfe865800f22613de61a581fd04453ab639b8eac9eef411c0d0407990b21fd403c4f6b83de450a7b4c1d126853d9e8b991a09ec707240fc82229ec311fc3804f5f8bca19a43064f438bca199c3064f1d8de6196a258c48d09613c562a0853b1d3535d66ba83749daf017c06a4ed5a37206822d8c5410b623fd2767c5170cee106a756c66926b104c624c8063021600ac24c916300be04c2755c6f10de61fa2736c13301f20acc87e4c1d983a05c23fed13d0ff933360ff8228983b02840b640398d1e102c2b68039183a33347e046138bca19ac30940398d1e00e2668d1b501c5333e1d483991cd91c262a886df033900e6205856d1f7a177c60e80390e1209fc666c2070efe196a048d0e10121332e205856d245d315e0dd90bc8c1f183c1844a598cd64cfa474c20b2181223615991e680bb01749ae487d8216134a42ec36d02f20062423c6db0ab91f6e2b092e48bd3044426945e78bce17a23c1c5fb03c510de05c887d086d1c1e14a827e8bff00a48a644e994b24a3a259c4072635114e01191a683a702dc0748072819f192c32a85d8805b0eb40e9802d07d20d942598453019e0014014802714b248ac7a183ff09d2143489b8783108e19ac62b45498cd64d32274c3651d9e3dac78a804509220f462f283d0819f12cc229802107d20d9494790d5019e1e0c38388470cd645342ff40cfa1aa4a3c259845307d20d94208813b181248ac0a1930d077a00cc0f78549019e1f6c215851310b2215c7fb887509d2405c08383d72662217420d840107fa3d8242ec6770cd63e0466a851f218205b2067c36507d207bc2a483bd1eea3b447d585e5019e041c02345499d9e3dac7b28f57008a123c33584010bca455c435887110c2231c20d928d0c86141c87c445388a60fa41b2928f070615241ff888d0a1a217424680010fb610ac42988591fee12c439e860126364534765485da1aa4a3c8959271082633447688ccf0922465442e8b271d4e041c87088e9024a0e0499a8f58964f02dc9a5485d88261124225885d1eb1223686a928f225649c41f48f6519963334767850b1f723a9408390e1042643a48a6800d001e023c86d881d2225152686a928f07d23dbc7b38ed30fb610ac289848f10b23fdc258873d229a3cf2274c3e908822fcc28f84e9083619dc757886d1db113a61e583fd09621cdc7b140cf808a00841b284411d4e10bc05b928b00b62c9c4298859106a1fd40678072896700841f483651ed212cc002802714b248ac7558ed51eee4a2c05b804507fe1434248885310ae223441a886f10ea11242258a651ebe103466f9361024a3dfc31884e889673da41f4928f21aa3b547b98513091e3d6c21588591fee15242594c579dae3c747568c571fe93d0e1b28f191ef23b4c7fa885322ae44dc7b74895820e45b22ffc48d0a160ffc1f483651dae3d0c022873d01d612d444888951fee20d442b887706ea17fc92250b78cee14546184fb9a342315e44b886c94b30014003812f01ee4b5a474c053001a023414a816690db123c21880e90965211e1f48365248a00044388ecf22ae3daa383cf671da63de428991570cd61c1a3c1cf651ede3ee47688f750a1a0114248866b26711c1e20092208a9345340758f4088ab428c9484453800a43a21c1c2132619069637b86f309fd00b61d681d3005a0ff41ff8d7f18123612016cd811b120fa40e98365005a361428681a51b0610ac00087db091a19ac42988591b163fdc25886010e7a4c6c6bd8d3d025e0acc52c41a583a636246c0802d1b0a0fa41b281a51b1619ac2f28a6510e621c442a931b251634f44688d24834b36040e98d89005a36142868c6518d20fa420981a514ca19dc6c69271225614848ca826907064cd46bf438386f6112c1de845d17f506966c4887310aa3fd486f8d66805b0fa409d81a51b06144c3ed885310ae217c43a922b1812106c0168d7f0cea)) (q (ReplayFast.packedGroup 6 0xd0412d833c8f8b1f147b24b8985c20b3c5d14b238d8a420c8fa4b1f89b642d49954b1d963a2e2458f84e317192c765c58b1d09ba2c8a5c5c4df09c22e2a5d3c2c105b60b4c5d34be797d22f9c6278beaa48b0fe49c54be98ee22fa22f7c3f50bdd48261d4933a8adf072c2b7486d87de21b2309c3ed0c253ee61f78fb8a3770fac9224f5da652482217fc10d05fd35d68068d74957b1b4455e4f4186324b7a72bc3f926ed2d261d48b4886f30fbc1bc441f815a107a3fbc3eb1eb9191620386448caf0e9432b41d3885a395c3fb81d29caf0fac28992da9b3336647a08fbf1cad45de26f8d94a193103c86444bd8a8e12f244bc375112e12d28aed0cb00620824342820522b93cf608391769ca7432c01a91ba9b2b3cf46ca8e52a71b0eb42a4538b8be2012c1f3800901b2079a9c4c65920ee44629c3c3df0c4136567df8d94981f1924607441f89e2107a9c2c7370e7a366a9c1c02322b54e068dc808c98471dac611537f85da079a7b2c64b06621e22628cc4f17ce2fb66278c5097d32fb45f38c4f17d12fb63cd87a30f2a2fb2628c7af18a1313e3da879f189d2fa63cd879317d1313e3d58c4e9d4b3d247b284311d49297e10d829d23d9193e52f853b0a7e35da0ebc21d03ad04fe32781bd027d17be3ab85eea6f704cc79051ff809600248c1514f8a3e453a5dec49b093a0f94207877d0cfe2ef431286590ea247fa9bbc75917791a761fa869c8a6706e4299857a9703026c243905317014d5612080ef100220a29a7c2a10daa4d263ee870e986f1eac9a74abd850e01b41214ab98dda14b49aa4ab7a5ee197a108cb11161a1e7457b40ab8156084455e8ab705822ae255ec2d3058e2af25f2cbe526922f843d18c36a6770fa499d53498f421ee45f74be58f6a1ecc3cd8be4814702840518052a667364c69380e91a7d4cae288850b1f653ec685a8fb70a2a3ec294ac27925294c5602a832f00a54b7e38d82aaa4930fd43ab8bbca413103499552078dae1c3a901c32706421cb28fbc237046a07828e3cc810bfa470662e91b58d661aac11a823306960bfc0888765060133ce11a92f8993700d420683929903326c52a8c80993729546798c9b1f7e00b28c2c027200e041c11c4cf394aa33ca8bec10d23b508e635586b9046608e421f809499ab3354645cc8b192143f61fc9016a1b704348eb4f5f81f614c2656c5eb07ea492217fc23504660d2c17f4c8b846e08d48e04c5d991632b47df8c5c9aeb1adc3558237046600a453185550345298e0148a6296ef08dc11a90da94c707448da4a5b8bfa1adc355823302fe08f40f585410aba2dda52ac237046a45f245ec1d1034122361d683a319c9185610484130bd61a0432e45318932205a25ec54d238d114e1d683b7076a3e6a1e8d3771ad505e629b860c827f14c42bc405d9f7e0172030c5130835017602e8d5f1aaa1594337937907d212f46b0918d1a9d01762298061027e01741d18d611aaa356c345802107d207f498a931726c2004c004937b10ae21d48c28f5f1ac9017609f806108a60dec62e8c5f1ac21a2c0bc805c827f01842298c5d18be35846aa802107d2296a030c3a308a60d9c030813f03fa3da487e8d551ab6353c69d8ff522ae214a09fc3ed0cd617941d1813f1aa635546ad873d03d600846a7802b03a2430c29b8d74827f0fb42f283a306f6354c6aa8d5b0e7a00842a488bd0c2618546a78d65117614dc0e8885f0fb62952030c3a308a6018408b888d1ed207f41f6866b0bca10146aa8d3b008a353c7fa8541027e216c42b848b0922140c43a8d5d0c1a106c208872f0a0e015490184d480c30fb41d18453080a0f440fe8d5318ba317c6aa81eb0042353c015817703a201840cf84490a6e219e904928c87a319ac2f283a308a6355401085490c22353c29b802b220d04fe202836707a101760fe9361001e0024114805500a204fc192841100b905e60e8802b0c5a1a2c2a79319048e067c384817902ea15fc2ec8a550e1d17ee439885525bd17e62a68a6280c300ac0bb81d1204a49040cd85fb0bf2093c35d843b00c118fe31f8866a2370a7c063510783a2430a6eed34910a5114e7df84529ab30fac774887324892956347910680f301e41b9451b853247da229cd550a360e641f48d5f2236218442a84528a37355428d839906f618b49998d610cd634841f480c11ab237741de80b70d1e2952529c411240d293e346937e8a37353c6aa839907d20dec3168d21005e23ac6af80c1077a35646ee8453016e293c347885314aa110442f84190cae294c28d8d5c9d5b0fac8c248bd87da461445e8eaca6270e8c9898656a6ff1d5c31143a7805e0e9a811c1fd20454df6202844b0cae1dcc432889f09c94dee1ba937b0a6e0bd4311537b86ea0dcc29b84270c46497404a45ab873a14fc2b281c50b56446a52dc68b07ea0e749b085f12646004c0be86270a6e15343a5837514b61aec429843b084a217c224931e827f08a41138051064a04fa756c3f31d594de67fd918922354dde0f58d8ea6eb0a440e353739f7e358a9b8cfbf1b814dbe20884388c5f0dfc3178a64a3970f7c1e991caa627218c989536d92fa06144c5536b814a11727d7c5291865316e1cc83ab1f5d050e20881428a9300942a44c5998b6316413f536183fa46da981c36d07aa0f8c31392890c49444e889930288a7) (ReplayFast.packedGroup 6 0xa64191821f16822d7c3718255215201ec8b68b4303761c1c59885a50b262f4c5ca8af316092cc6599858b150e2cc45798b3c96672a2459f8af316652d0e5a18b510b1625d48f24b5192e63a825a1c5a50b2628cc7504b35831a2d0c10f8b4116be1b8c8548b3496830c8c37a81bd0e0d2cd60e0916d1686087c191818d0b021e0c966829904661b8c12a807b16c62d940dd8707165e2d045cb8b350b1e2e625a0c6f716822d442c78b0715e62f525a8cb0d15e62f625a0ca8b16822d441668d9096cb2d945b3858f12ee47925b3ca3b23c92d9651a91e496c71bd48d3900096c32d340b58c490b2a2dc25a1c1c1158b1e0c7414147958a051a59dc325068a472488a4b3795b62a2c2ca8b06965f0594063418d83821e0c0c64b1b82be4aea579c2cd18d9063610d818d03c129f629b8c0716c121f603f8fd2905720ac68f80eb1a5d20ae073882a8d4f1a9c53e8a8d059e29ea353c4ff1a922c7417282cd168507ce53f859f15b5019612a86a900c9076e2c083c483830a6481886a70d46094403f807b01064b0495093010b021e0c11981c10e0e0d4c19283270646036c43e81db165e011c57981f3179e2bfc61e8c3f18820b343c98d9a83e72c6c2c98b3b150a2cdc5b28b670e320b340d6863d03e52c6e5e88c4716c62c045d08c450e320b3431e81ab03e52bce5798d9b16d616242c28a8b16822c6c0668d3e96d72dac2cf8b6d0f262dba5b5cb6b030635a20edc2990b02076a43ec2990b02076c128807f053240c4353808325824a84980858110fa2cbe7e5857890fb0d140238b2f10fa354a0e0c29904a201ec04192a126021e0c0e0883b11aa2d7c10f913904a20a6498092a10f0607040bd8cc490fb2df42c2859f10f92df65cd8aa505a22df25ebcb070b122a2a579caf3059e0b9453e859f15952bce57982cd151a167c5894af397ae16245a14ac5a42e036a54fcb03158a0b3c54f48d583722bca0e0c01707c6070410d81e887830da42c083c1076e27d446a89f68383005c0088c430382087c5af4c43837a0f8c00b81e8980f167c2cb897496c325dc51d859b14592d7e5af8fcd18862d8461e478386421e0c128829920621a8c38386a502f6499c03f807b0106301c1ac815921da40841f08cc50066342261cc29904660da401b8cc4980f0c8414c878320621a8c352926704a21c1c0bd81f900fe47840ac902107ca078a579c1bf198921f65438b3105ca2db23c1d1e1064205dc0b2815902be3bb4041807b18722bcc603878314de21f4383916d18f521f66ca92cd02ca056443e815f1d96499c391916d1b763714289893715f6331439e81bb204e373a61cc321034a3d048af87068f074b340b281591dda21f4127807b0106057c14c832115e6301c3c187072076499c81090ed07ca31e463d8c770a1240946368b1d05ca31a41ab81ff19121da4642877318711e0e966816502b23bb443e815f053205dc119827b1d96499c8b68783041e07e46c18d3d01d6342a765cecb20413d068bd8f4122aa499a7a0d17b246d3b2e1f083e5198a06ec8124af39dda057c0ac83210dee3b2c3834a6f94de2bcc57684e315f92bce27084df15e529be5388a6f09ba29e279dc723204e1db279cc0330402014243ed0dd10fa3cde39192669e6b19ac7a94f0f806601421c3c38708b53bb614c80c49d97020c03d915f08be1ac4210902124cd301e190829504661bcc8cd870702f6301c8884ea1a3ca4c0271cc299046609fc94a81b3035e331604192d4907706cc919481990723d020f9c31503e60aac41d881891d30fb499c486d9e6a3cdc79d83ad1dda35ec43691a1198a3a84787810723b600b471c486d91d2365479b8f3b0a163bb442c8ff71c7213a40168ecb21fa21b47504cc5875a3cdc79d8eed23423fd46628ea09e6f35ec89b8eec998b405c1fc8d9891d33cd477688e91e6e302471c4cc389ee19625a4c4311e5d23a61ce8cc519860fa47768d7b1c7200b427490fd1d963a845a48f3b1f72420c28585151b2a366c986814311d12d266bd90071d423ce45a48eed10a638e442f90e70cae365296fd07724954b6e2f892f902ee189431385530a964d3439190f50d7612841f352c98e163ffc3698620a52f00248984869a07e196a41ac86922e220d428188530c1a12a41b84fcb83fe3f2a947c47325911dee3bd833ea46706bc00c519d8d82165c37e50e5a21a0f6402547258e4a1e1a2f6c6890bd942fe0d88218a16b487c6fd4b5b96b607c27f8c4131fe1420e07493829fab0f649194f9b854244f27b6c4cb05f61daa7aac5f103c917b67aa85ed0ea215343114f558c4a189c2a68547251d1cae39591828a7b150429e8f9c9dff0da41e04bb5976a0afc5f144f189e247aa357c6b50d5e129276cc3f11fea3b6442c83cf21c93b6601290be9d5f1a94357855c9c97028427a814a987729741154b618b1e2d8a5afcb5f18762d842c28b689877167c2c98c3a96bf16942c5859716bd36362df9086989f18b47e743b9875a0ee47cd48ff919a23fa5f5c5a11747061474d411382264a4a0e9c027229901ce6c68eff1c9601cc75790fd005a3d52039c0731ea9007602d848f003a074a039ce4b00463bfc7b6842f016e00b45a488590fea363427490db1db2366c02d80e700e5085e10b8fd4971b4a5c84b4b8b852e4afa1a0c33123390cf63de906c84b7)))) (q (q (q (ReplayFast.packedGroup 6 0x84614c8b2f0421093e127807b010608cc662885d07c20f8c94d8b3e8423069419281f1012e1e0c10880e50a360944351802900920f4c1eb805701be206e40d881f90da3a9c0738ed09037447c6f380e91bf91a8e072835301b6037c00983e503d108460d280e5064a07c404b87830532472410884d91b0640641e980571c8113661e8901907a6015c43680eb1bf50f4643680eb1a7909766a48d9484230394966914b00ae401c68441a583e22cd404b8783259a0a641ac870702ca05640af86a32062095404191c902ee43940f481a51faa2c720f8c0970f064b3414c832306b21c1c0b2815902be1a8c12a808303e2003c19187070d4609548e49031166a43940d28b1d09a63f549a641a5834a1bdc5378c7a83e30a6404b832306b21c1c35182550f0605640af91c9010640c40b281a50dee2cd496690e504222b1458e8a6f124e33e20c6c32303761c1a032c29900f6019208ecb1f1f61046e1678a9c812f025c14c83d11dda40c435180c7077a0d1461c817b0e0d025e5b0811d127646e408d809709b22b5c57c818d0a2e366a0c6d2cd0f06025c08d811d127646e45b08ac124b6136456b8a75062e2be40bf818d053229b410f8221154a2ac454582cf03522c4c0f8881b103e203c40381c704ba031c095834509b613849258b1494db047449d91b909b22b5c08d809716c22be42308af10dee4b343c182991dda093c4938abe89b304749668783012e046c49d91b916c22b0492d82991dda093c493817f031a2b9c5368ae1062e11ac56f86f709b21e0c55fce8300f6020c1918abe89b3087c1108aad150206a49ba84d903e12b5e04b811b023a2d84232847715da1bdc14c92cd012e046c776824f023a249c03d80830f06031c1a2870702ea2d3400c4ac195822b2c23b8ac292770a6456b492792624a6c499846508c225049a48936842305dc662411d823a05fc776807b0106046c04b818d0f064b3414c8211032206544938019165e031c80883451d0601ec041821f03762afc59a86f7034a29bc67c4927924624c449386c316822dfc0d5893a924f249c49185e112610476776824f0532047456b870e823b3bb403d811b012e0f440c68783053225048f08165068a05641ab8af914ea08447508b4d166a1c1c58a81a509c20472108c233031a3bb48f083450422020c861421183a233ec0e4411d9f6a3edc2e287a10421046e583815f00fe047408d935b04a12c1e3c18299160e01fc80791c8960f0a64061829904aa1b8c35182510f0608cc1a2815902be07245994abf85321c1c71c8c57044d025e04b83c507a10d4e072851b1055025e0728097160e1e0c1a983d10b8a1a3c92d8b33157e087c9668b611faa0792599d1c901b644fc1284b07a2da011c0418250957f0a643c180970d1e496c55f821f222a0d14383817b03c12afe07286a320622ccc12a409786a603941e887830532025c37193010b92153c12a8abf0d5a1bcc5b08b070eda1f8492d8b33a39245b458ec27b04ee31e462c80eb18d92c1e14c8353012e4c043718abf16c21ab42a780e5259a134c3b38ad786ae031a562c3d507c2134255fc29906a6025c3718255260206441e88227064630e41de435381ca1e0c9668299046607445c5825120622cbc04186a309a6011c59d8fc0812f0a64119922d160e176436c92a1012e46e40ba8352905720ac9994a7b83522dfa2f0c1a926ea0a443618b7a8bbf358c2b8c05d1aad0f4614c83d10f06177c10f8e8320610f46776808300fe011c0c683d11b2e0f442ef86a31dda0a6434780c724b6020c03f8047068a1c1c79c8d0a87a3177c35186df0db21b8c5628eed010601fc02392cd049e01ec35286a90442087c3c1829904660f4459d870714f644542f0816502b20d5c34285dd0ae21e2446a8a9309fe352458f8b1d059a273253dd1c901c2056456b81468bc3177c35186df0dc62b14776824f031a1e0c03f92cd0106087c110804707a22cec383911502b23ce45b143d1957e29ec2f08f5507a12b1614c8ac5259a1b7c2ef821f0f0601fc0f283d9266129ee54f836f15350f461e8918a8bc3010453d45dfa59a0a642ef86df1666094403f8b650bc12a6e54d8ac1059e2ba25b2cb2f09a52b4e2718bb68bc3177c3718b3304a201fc36c86a3031a1e0c1198b6123c20d140ac870723923ce42f08b6308a62b4a2f0cfc10bc12d8e73c8e0701d63952569cad308322b625b0c16523c12cce59985de969b06ec7414ac59fa6146c0b280c28bbf0a64818878325f20a6481891e104aa0d5c8dc85df215245b41a2807b01060634562821b169a31fc3834b4d82ea06ec0cf885d0aa92b1614c8ac52061177e0e885df160f2d041134b05960a3e346cc4b058e761ce47cf418d8b024a8c0c64ad787ba451a2c6c58d15b229fc497858f11aa2b5a2c6c58d127e2a2446a8595160916362d3858d124623545434abf95ba2afc1678a9882d72d845a6816b0b2216a45b445758aea17ac2058b350cbd07060e08b07150e162c5444b078b4a4a620e0ca8b161a163c5834147864a051a0c6c1c10f0606347414b5f89fe29bc6ca4b5196a216442d48a8696a329fc2c98ad69687135c2954b3f884a1cb435d4b3d8c3a155259ac6f3064e1c1a39fc1590e7d2cce14c824f01892cc603d885d198a0da42bd4af3871600ec838857c831b2cd40c681c10f06) (ReplayFast.packedGroup 6 0xa6404b803b04e60d6c3c8835902be05643c192cd095a049c5948bc7062e03341688719212e3b7442091c911ea095435e8190824f01942568299012e00ec139835b0f220d640ac8783259a1afc09381a50b3e164c0db81c185a221b20dbd2cd053227245e08bc30dc6235412a41a58d7e12b43c881592596236c46e9093118a064459281a50f962f2c270831f256106963c884ad0d7e4b2c46e88c5032210645e2419185a21d02093cb1916720c5c06682d10e322e343a040658532025c01d827306b2057c3c192cd034a1cbc0328a9b10d9019614c8097007609cc1ac815f02ca4b340d2872f09a60644032835b0f2205640d3827b0f0624ec0db87cb03e207040ed84a90dd211dc37d88e70832049c1488a88824f136c20c8ac914e6414c26f812715de42bc06d8ede83e31cbc56a886c83831cbc49d8791095207040edc4191619070623b86fb037f228c28c41b78e5e24ec3c892cd036e29ac5678ac315822b2c18f8a8e836f1cbc49d82310e3206dc5388af915fa2a0c18b86e905224b2c46d8839212620b41578778836f1c6439781b714ea2c5484a88fb118a2afc7ef41b789521c64397893b259a134c11986e908ee1bec46e88e511ce23144528fdf0a320b3c26d8a6f14ce0a440db8a7920a63f0c09386a90d6a108c6688ede836f138453441a58322019414c8097007609cc1ac815f02b205941ad8783259a06940db8acd15d22c3c49d87cb14ed06de3e187d715ca2c345648a7315ee2c4436184e111ed06960c880650532025c01d827306b2057c0ac816506b609ec3c192cd034a06dc95f90690f8605d4041807b22be2a440dc8cc5031a2ab45558aaf156206fc55a41b9925624c44a38937037e25020dbc1a7259a25145598ae916262a3457d81bb036e24ec662847704a205fc5bf41a5853209cc1ac815f02b205941ad92cd03de3c3c0d281b915d22c4c57d84771c7d06e60dc815f02b20594139827b20d21f0c46a8c39125624c44a3893712822a440dfc6c311ed069614c827306b205640f78f0f0cca0d6c0af8165034a1f0c32d8e490c6e18d458541a588322bea0c8c299012e00ec139835b06b2057c13d8783259a1b6495090a10fa609540ba8083049e00cc0238d0880cb160495181910532025c01d827306b2057c0ac816506b64b340328b411e1e06fc83487d7034906fe42e84d307120e145468a81095211dc73941918b020a6404b803b04e60d6c1ac815f04f61e0c96686e3260206440cc825500f64a8c8af81a50f961f5c12781bf07862a720d2c581254616340e08eff11a900ee47f8581254623fc04b8a9f0075046e4978018807715d447f85810d46046c43e8211034a0c9413b81f1012e4b3411981db124e134c01d8a6d10ba07cc0328af300a20e241c28a8d15021ea42548e7f2182386a1c2c59f16060e14571438995ce2c4c1c2c4a91c8101960328bd7160101960328a850b0a2a1a032c5930b3e2bfa01dc6a3023621f42ba92cd012e076c49384d311fe16040328211034a0c9413b81f1166a1e0c14c852f07162a8c1c2805700760e245af8abf0d4e164c5638b09059e2a821c2c385077d2a8e14c86e304aa4c040c892cd049d16661ed9218871741041b4838b1d4114be04b88ff0b021a8c08d887d0422069419281f1153a41048098d0883b723fc351811b10fa08440f8829903b61b8c297930083b723fc2cc81db11fd15d604b88ff0aea2a7e2c0901a8aeb07c40d282110d46046c43e88ff0dbe0a6495f9069153e14bc2cc81c1010616041928af302ee2cc2297c581032a0704820852f0af215d48254a9f812e23fc2c086a3023621f410887d7153e187434c4a9f8b020a640ee8a6d078a07ca54ac63724e923fe04b88ff0236069419281f10f060a6495f8d0900ae0f7c8634a8f89c21bec47b88db159a424c9584a67951e13845334a77962e2ba453b8afb11ee2c4a548c4db26d629ba157c127055d23fe351811b10fa08440d2832503e22cd404b8783153e14dc6bd8a91152a0594493835f0c461e4447f8aa7161e181c6c448ff91fe182c6c448ff95522a8c31b90ab0c0a23fc33d4a95a59a2a6c36684d315aa2b7c2548ae114d22aa454a84e111ee2b5c5524ae18c163d547b94adf959a2c5c53b88f715ae2c4a47bc4770f3a23da54fc097153e21b256bce8325412a7e351811b10fa08440f8878305322a7c7419300957f2b2c58982cf15492a465558ab3059e2a4249dc6c30d922c4a43ec15f2571046e43e811b07ee401c49d471f8b4a4b2a08dc11b03e20a6495f86df211a476c3b6871f2049046e10881a5064a07c459a80970f064b3455f835f02ca057c56b91b915822b7c08d8b1308ee2bea08dd1b915c22bf457c87930236366a570c477095229d458a879709c239fc9868fba95af0d7c0af8165259a2b5c56fcae115d22bac3cb8a9b1b352b5e1af815f02ca46e456b8b13162e2bec53b879d1f6e4c3473b4ad7a3722b5c57e8af90f2601ca56bc4a91f661ea43cb8b1494ef2bec53b84e1162d2b56561811b15f52afe14c8233034a09dc86080c6953b2d4459b4a6d94da16848e14a6d960216a4542493ba1ee0942351c1a5064a1e0c14c86a307ca2c6c06f46a385322c6c351492782ca3cca47bc6fb11ee4aaa0f9c1f315a9217657c8af50b3e2a0a351c1f10f06069419291c9218e094228dc3f90c41)) (q (ReplayFast.packedGroup 6 0x20fa464cb85175e0b4c5ee48c5a6c604bc0068050906b0d941f58834917f472c7f944f7884213dc25248a3a69a189a44fc0fd252522362f883f907cd22163e3878890fb1c640c84877a33e068a41dd1a51fc912e641d8ec287e30fc439e8f5b085612e2432c41322b920ee41d8d3a90bb00bc475484187de2d2241dcfbf1bf115be104856f08261a140e890cb00ae08ac002800f2275207e33a92e31ff5081602a8031044e08140e447dd845e0c447f186b2886f119c04e8523094e10da3c1c3210fb20bbc1ae44c989924b4a3a0c6c308ca2b4c44286fe8e0f0a8438646b985421f7490346b7864e446235ac6c3083a2322197c32f26891ace36582d7047d1ac636b92dc8d4f2af48218bfc8d471b64952469f8db20a6c12b40af8d82121c38040a9815e02a22accb550ab21b4c3f34639915a209a318c2f5241d18be392906d0c4d184e39e8612823304648eb46118be248ec313455788960f3c1e483cd073e14342ab889f09ca18c431c8a65243a0dfa2abc39f08960f241e6886510ee18ba287c50f0aad169e2008d1a8b1b0bfc211861105fe325a27cc357229d0f0e262843e85ff320421183c309f231742118d7505fe46145bb8cbf19c2296c653457583d64e321e1c4230786314c62e84231aea0bfc647938d03d632522abc3a526f913e65bb8c82878707f48fb43899bba3d6a1c2cbe918a22fc2138c15d00a507860f08422846f00a487241e194aa13e41c2827103c21aac35b855719021acc35c8c5d05fe44dc1e18389230a11143b6823703d63efc64a4237996a327c65e873d086230820f0c235046e07840fe8c5284e3320427c83850d1e09c48e0857484e31a3c3428c8109f20e1462e91b5226e0e248c283ad04e207ac65f8cc1193e416c65e427184de09b4131827119c2366c66e905b194115d663081eb18d50e2665b8c6f03d60e2227cc237046613e4342868f14c60744640819b033a006c29b83ed238e320c6378c8718d60eb41ba8739117d13e652a86b70d5608dc11a82330aaa13e40ce4569806a10349af4385870a320226cc4110a3a04ec87143858ad2108c26c83850aea16342d386119f7e31ba2d3c39d0a923efc630458d99ca32ec44685488aeb108c8a984d88ad3108c26c85690466298c0e8857518e646a40ce8c0f0b8a326a2bac4230ad2298c1c281d10bca1994119837b18de223401086110a6e06722b4c42309b20e143328fbf0bca31bc89a8c7c8a5f16245d144f9843a078226cc385084619946298d75192e32042f284d90a82323a26cc02119020eb43084385870a320c1c284231f7e3272211cc810bfa331c0168c9087873c5460d8cee87171644516438998ba0bfc66c4385870a1a1c6454385870a32042fe8b770d310e16316868519a90d4e27c8333015a1e2c358845e855f0c6c04d882c855b19743c4425384a62a2c56d85a71619094e1298a7f0b462a22129c5a90b4a2b62127cef70a163bd2108c72d21e908368c8855c83e70f54313855c83e30c8c10f836083b70a4423d85a90e01072e193878a83830c9c3e38360837717ac55b41938326356a0dcc7271fdd00ce2088032836f35046d080e91a5106ce0168d08835f0edc1dc4193a0a234820c6c0e91a79049e1be8f46818f2374380409782b2014a041c8e311ba22b483585450d3e10ca03dc409077d00ee14c80c700760bdc14c807b012e011a03dc03b06860d2c1758299018a020c03d8127031a05ec0dd81e0831b05ec8f181e682eb014c684412798d21c1a06fcd87038a359a06dc3d507c618a2019c03300a5025e04180c480cb05943ef836080770a643c18097007609cc1ac816502b2057c03280db018a4b3426981b1035e06cc14c8067010601ec8e480df024e136400c83d5202a360a093c83b253624c44908945126e2504499893b095211dc04f820c81bf4a840e592a281b700ec03281b5035e0a6404b827306b2057c0ac816506b609ec3c192cd257e41a43e187d30fae094c0c9807b008e036c61c883b15220f040dc40db84e60d640ac815f02ca036a032c299012e00ec139835902be05640b2827b0f064b3403280df257e41a40ba808300f6036c86a9017024e0f5462b40dba3920f4406d8ac51a1200cc00c40df80ca0a6404b80df0db24a8485082550532025c01d827306b205d40af8165259a134c0ac827b0f06093c0c68127a392136406d40df8532025c01d827306b2057c0b292cd09a601940ac8783024e037c0db8bcd0956036a0dbc065095e0a6404b803b04e60d640af81590f06036e06d80cb103e360c9498f4b005a390206fc09700ca070406f41a5819649a20c8c3170559037e11881270532025c01d827306b61e441ac815902ca069c06f8c3516ba289459586e90d860a4418b8eed11aa30b42c992cb11b6238c458882d1022027c6138191206205fc9ba41918d521b8c22d8c2b06f615a206fc1270532025c01d827306b2057c0b292cd09a601940ac878301be0b340c8825104aa05d4371819f166600a41a941918956472476e8f8f019a11dc59640df8532025c01d827306b205645908065024e03343c18097053200ec139835902b2057c0b292cd09a612ac06dced101b6037c6c1800707ae0122093c065012e1e0c9668127179221b41668b86824f0a6404b803b04e60d640af8165259a134c0328783024e07045df412780ca) (ReplayFast.packedGroup 6 0x152c2a7927d037a06e4820407b8036141c0a2802b0052153c397853700f600a4002854f067901ee6e38d331b4a373424683ef086238d41bc401b80f605140158029003600142a78281067b345c9158d5e85031cbc52b8dc71a6636946e68431075a12342858e64842f142c44b41b98c36187c30e8b752422186c30f8ad516ea1c8488041998fa61c1a03dc61d0c36153c30f81b925921d643c886db0e220a0403d92bd0ab200ac0a28441033200a42298217067a34bc30e861f0c3600a4015819900f6051422081b9257a1b6c2a7871105024b243c884530ab21d6410b833d071a0ddc5f9438d885e36e21bbc1450a9e114c01584410c3a10645fa433d867a10c45fa8bf317f22f6c337850b06261dea19ec33d17062eb45fa8bf317f22f6c285831305a615e210bc21706ee3ad4758851311910dde22091811b3d0d062898bf2842f3adc7cc8f87016e292452582d3149906e601581450882065c014854f0c3a114c0dc821706820ddc6d043878dea002c2a5854f0c36187c33083e724ee126c8804377805210b46cf434188823ad475b87790a2630042d28c02842f05140158029042e34bc19ec42b1a59085e2178431028a00a46dc41b9968a2fd42d28bf6828b153c229874b0ec61d5c30e8197028a0e1c0dc816b0dea152c36d80290c3e153c10b8a55224e186c00583e70cc20d04563833d06ee368c6d585110cf230021bbc61d032e05141c381b902d61bd410b802b0052006c2a5854f0c36187c36d853714aa449c268842706ee214c42f83fb16ea0e321fdc5610af64a5424192e51b590e3693e9026837306e42a780291a2d0e1e0dc81970052153c36d861d0eae1c1c32843418dea001c2a5854f067a109452a9100867b0e3493d845c842f132c005861b09921d8c0048007042e13cc3b7934c842f1d8c004861b269a132c25d81b9032e00a4003861d01ba085c0ae8650842f186c25d84cb204a038419480dd098a085c0a780ad0849085e26584bb0e96186c29880e101ba4404812832904fa053a0dcc7570a9e3ffc0a281970052006c30e8537042e0fec2098411081a06bc8b0816b14ae36cc6e681b9089636f210bc7570a9e3ffc0a281970052002c2a5861b0c3e1b6c30e83e714aa449c37a816b18fd06e66d988671b4905162a783c480f729540a2871d0de6066401581970052002c002854b0a9e186c30f86db0c3a440403d83410372128419e91190d6e085a19ec7590eae1f0c0908fd9015608b46bd41b996ea0efa03dc6f3037201ec1f34145828a0cf41a0c341204d0cf62fe8c810c3e051438e86f30332065c2a5854f0c361b6c30e910115ae0cf20a2c71d0a96186c30f86db0bfa05143c2877d19021dfa0a2c1970052001430e838720520c9c198814515bd0e1e3e187590c3e1bcc0cb80290c3a0e1c11a92db082219461168d08870f153c36d91cc867b1c74379802b0052001c0bf8651067a41b491f878f23361e443ac87570f8633441c38121105605ac5724651805600a4005817f15c21e443ac87570f861ef432886550ca63cec1f384a1024220ac56d80ab1576094c0a6465182fe05ac5718651094204847ec882b15cb2b6c055814d15752b8e112865d08263422570c71d000a1dfc0e5821786660cc410b8adf844a342256cc2730af641da56bc1af15ab00142058391084247623bfd24b00161bcc3c481b9248d1de65a78b4508ee2d1a2bcc7a305060ce44268849104a424c120869b0ef10e1e139877f0af10296052838695a7038400981e8959f07f44624acd9ada0e7c6b74acb880a445a536c2a314d92b2638e86d30f7a1d9a0c6c18d1b052b1e266917e95870a248ce4ac180da2a0a55fc29d0442426255bc7cf25012ad66a98d2101da356a3b6c7230ed92ace36a8554956326a43d589a6955f1efc81444c383c21b8453b843f098643fa556c5b322c114ae263852a95570294050850495531b0c7b04aa781360c444164aa58646086c1b04aa38d96060411f9239258d2a863038d98953f0a1c03486cb05c6411254ec2f720b118e611f86391f8d2a6e0b080c09523119c04e8bfc83af075c0f148e9880223a206bc0d7065618c2547c5810d312a36367823e9517057c8784a89851e0cfc832919c81df4ad40778801107d2a1e01b8394950b1bbc130888908a104a6066812895070a1c4274a81895e3a2a49cc06f00d62422491c9231252061449c42af8dda0aba0dfc1bf0dfd0abe0d682ae94ff026c8294a79a4d6417c05c40bb817600ea53bc5c5077529d632c81bd0cbd0d8e1b1868722110066299857b06da0062539c5eb0cfa196229ecf9f0a7a3c8a538c63d1ef929be25e8ff094db06c41974a6b985e30c43d58bde94d317bc34485f9245118fe2b2863f074d0e3e37b86f5071d299e340924c94c701bc12044bd892a0f7425e487782ee21dc9ab4a5b86420c8c0f4493b87c60f544468626925f3414493c3d50016012a06dc88d01b523fe1448b2291ef005c00581a291eb1b7421f47518e8a1d4487a488d8e9a1d7c87a44b790b23fdc42d850301da1cf425b83cf0c1907960bd820b236d03662f88413042646dc0f2800f002e016406c888c84ab1b7c12a407780b6123c21891a110a621647f087f51fee01da44bc3ef0c4e18943978537112d23560d4937484a306b431e856680ff01fc1284129862e425c0948807900e))) (q (q (ReplayFast.packedGroup 6 0x2d9e17581e696cb1e6c5164b638dba11125b0c9bd137e1e6c4e14b5f941628243cd8a0e96bb0ef42ee4b5186da0da43248fce969f2cfc5a6c04312192d260668eda968b4db40c0818313712d064f584bb06d60da438889e720921eb43ca89e513c227b41be8af313bd2cfe4ed8b390b921c4259bcb371e8d2cee59c87110b9227e259cc5c50b86295a59bc39f1e912cd639089fc96672ccc52287a514492cce3d88799144d2c465888a410f6e2892598c46514212cb61e18a08965740cc0f343c38dba0f0a594ca430f322902592c6f107c60f541b683db0e4644849a14b2389762c443d587991012290a590c4bb13d627a43c987a913da20244f04b1f854a3fb258ec0551a112c6e97d835a96330f540058b178096342258ac975053a279a589c7a913c12c463d587b114452c3e48d87ab12192c36391904e96070f8c00b91ed16060d6a585c1af13b52c2652f9026960f0f8c00b81e296070c840f44b018c8e15da57fc3d50016205257ec36d06d22794843896681b741d40f080da95f70db41b48a29210e25c257ac9790f3225ea579c4ef08ad165e51a859714512b661f1836d07b60da456c470d807a246232ac6550e1a28ea578c5830b1225d2577c6f315cb1c7487a4adb93d216144f14ab193621ace14186b28b0f28bc2c389fc87172ac41c589f49563161c56d45958b2616544fd4815809635f202ec05d0016482c6be477993f627f43c989fe8cdb07640ee826b2201051e558899880bb005c336805d043a46da02ecaef0cda2b9430e83690ef20db40a3857700ba12ec5768af315f220547c4853115e22bd44c087ab13252bd61b6836b15f6275c4f582d30f3e270457a8a4495f70db41b582e105b61e4c4d789c513da2bd6371903295e32bd44c84815902a2bc42c98af495f32b7c4bc4af594820b6c4f44af3802e087c8db4af186d23e0c2b28f8a95df19b4572861d06d21de41b681470aee005c57791b695db0db400b800b15d92bbe25d836d002e002c10e821f131a2bb69418ae98daa156a572c66d06d21de41b681470aee0f8c00b8ae915ca28a40f1821d12e61684575c3bb13ed2ba6005920b1b492b963bc866d07c6005c1b481e3043a2b944b88ae78b2a0eec4fa4ae586d2161c2c48ae3877625a256dc58513f519b62c683d509761de40a393030cda01741ed92da8cdb0da41b6857719ce33c467a85650cda28ca56bc0170016411c55dd07f0335203e51a879b14711c362c989748503098c355870c828f0da43bc805d0b1a0f6c1f1868121f6203c55d814705012aee1ea9192901f1a041f183d50c4d07b61dd89f8828f0f8c1ea836d07b6448438e906080bb1de425d83e307b607b4678805d19ea1a0487d405d86d2339c37986f104fa1bd41f083db002a159451a8a390f261e7c3b98a3713ca33b41a582ef05f6434c02e814683db1de41f18017157607b4764880e931b2b6c51b480f86d206bc1f183d515760784446862906da156c36a86e306d21a042bb83bb101d20564c8898d0b262582407c98312d227ec4d889f70b26060474d41ed87c60f543bc8abb03c22234314836906da1a042bb82bd0bfa005c005817f15ae4a0c57083bf130625a44fd89f703da06ac2c98815101e4dd2570c369035d2b7e4b387ab12ed2b6e51a87ab13c92b5e25d836920fe088456ac3bf035e295e4ed89fb0f5627f23bcc4bb0d161de452b8abb8b1a24ea52bc3e307aa189c37886f314aa1d2c51f8a3b0f3e279a52ac2ef0efd1de634584bb07c60f841ed877904d609dc37886f321f633d43388a3f14761dcc3ce879f19da28844f390d302ba0d72526c3e307c20a84901835c8e231c4451e8a3b0f56279a464c8c9144628943d38a208ef31a2c1f183d50ef2189a525c945127e1e9c4a04a4987c200540a98c0c92fb0da41d18f929193232451e87b3148123263d687a91475219e4f989fd0f5a27e23bcc58d0ef11ef64db87a513851e164ca898f0f3626423bcc7790eff0f8c00b81e68e971d2c3d187b514851dee3cd89aa8ef31a2c1ea836b0e464214991476f8ede1e8c3d78a448edf28fc3cc8a3c8e9727b43cd89e88e43010c48e47118df627ac3d389e88df71ed43d78a408d6f1ed451144698d6e12042348a168d6f27ec23589f08cc30f841ed929b0a0919562c5858f12ed194e0da857e8c3f1b7c0d0461b898e15e604084408ab328ac4b885a5145914c629882c1058a264a298c981059e27aa279c4ed13020b1c4d744ed85820afc4be44c9921a0b0448344bb87aa002c025807300220f6c7f58d1c89131b942214483a372024a22ec6c30df50fee07383fa884b280c1c88a0a87f70fbc011807687230dac1b4848508d624445498a00871b24b44e282d113d50e1e134908e86f310b405b83b50a2612221bbc4410849094e2a78d170a9e46346c3401b8a9e0f1400d41b9874e34aa0b5c3ff1f0105161ff924e80f70fbc732401b828a00ac0cb8029001600142a5854f0c36187c30e801b00f606e4129837704c609bc83e816b0cc241041f384ed07210dde30e8029032e00ac0a2801b00f606e4129854f0c36187c1c3837684a71d6428f87d104a506e630e819700f6006c1bc87d102d629540dc425382462ad412943798036051429141b9832e00a4002854b0a9e18740dc82271a1246a402a84130aed0dde964816a850329d482086588373) (ReplayFast.packedGroup 6 0x3c8c4be8b770c162d144b8497d9e4601745cd896123722d12125c4bb00ba2c143d7872f0ffa005c0058bf5033e092c59d918b0e6e25f25fac4bb00ba2c141f1801700162fc483f87c503452fc625d87ab0e5e1ff41f180170e222f5c59442b587c60ad440c8beb80ba1dac5eec01717b70bd40f342b5856a2f6256ac36903a22b525ecc4bb14821e7c52287fd0e220f8c00b8bd783c62f561f180171eca1ca40f34bd380220f6c02980550c9620225e7c06d06fa3aca5e3c6d7141a0a941b583690e262a4c22385bf143227f451b846306fa3e425e2c8b10cd2230a5e1c6d7087d2e6e1b68b9a824f01741b6812720fe1b544bc85550b924b7459a4127802e002c00a91b9138206841529207088e28344fe8127123a024c036847d1d69049e22389fd06d60da45aa81d10b7e2a4c51b812714310ad6491805d002e002c4c982b5178628bc0d1819f208e17440e88a3d0c0e3d425e1c017001641fc8dc819a856b206402e836d16ee0ad45cdc6d50ab92dde1f1801725421f1617881e6856b248c51789930ffa017425d83e3002e270436782d31f8a061c4138f271e3e22b43038301147a078c15a8b510f8a28dc29685450b0e16242238af4924701741f180170da6490c3b245cb86da15542ae85cb261520663fe805d097624b45bb8b9b128220643d887a5128a251c369871d0ec920665cd8941103246e44944819926e2e6c4a08b770ffa24b402e800b06d6005411d8283124624140468bc3128a1dac36982bd088a1d9493689310e46251c3689089125620644104bc384762e6c4a08b770ffa24b402e84bb06da0dac3978799160a251c181918b20661cdc36b8eb700da24c2491cb9b12822ddc3fe892d00ba12ec00b800b16aa494496e89450daa1ebc49f918b0ba21cdc0d089231e452e6e3fe892d097600441ed87ab0f6e1e7c3da8945126e251c49f925f1fb601641ea800b009234325bbc7fd125a12ec1f0836d06d600441ed801515fe2ddc4a087b70f3e1ed449b8947127e1bcc92f8fdb0e3a078402c80dd0e9e43d47ec86df125624a415f8e4c96ef1ff44968aff00ba12ec1b6836b0de22ddc49b87b90f4a24fc4a38b8383c21d3c5644b778ffa24b457f9251120a131449880150016023c1f083d506d60da489e91b904d224a422d806d1266119c75a4aff89760f841ea800b06d600544a284d70f56250435891b90dae29e604684428ffb2e0c53c8163002a0f840ae80dd16ee1ff47ec877e8ffb2e0c53c816307aa002c024827102ca05745bb8aff00ba12ec1f0836b002200541b48bc30ed614742628f9b08ae023c5af80b120d22d8436887fd173624fc48c8a1500de0a1c21b47fd87c60f6c87d865f14be34241a8858d0ff92f0e5c18a7902c600541f0815d01ba0f54005804902ca2ddc57f805d09762f0c5828a3d128a2914415879b011e1ae45204bc382c60f54005804907c60f841ed84d70d722dbc5cd865f03fe35f25b7ca3b147e1e4c51e4a7995fe12ec5e18a79178e2f3c5b78bc5144228fc266879714792f3e53c8bc716ee2bfc02e84bb0ed62c1451e8a250f4229125e2cb83178605541f083db14f22f1c280815f16ee2bfc08586a316de28844ac8919141226f451f806d09c23ae25b7ca79178e017425d8bc5173529e657f8b831786057c0aa8b7716de160402e84bb11921dac08584cd20d22f3c20c8a23136e24544aa8a030512026c23f8a78979f28844ac8919147628244de809b051211dc53cc06d14f12f1e5bb805d15920a841ea8aff09760f8490384cf160a28f420c8a2497872e0c57f805d09760f8c00583db002a2f0c5e78b9b21f62f4c11982950176023c8ea90f5178e1c7490388c8978f12ec02e8bcf17362f4c14a8bc697a712ec02e8aff179e2e6c5e18b8316ee002c00a808d012a2edc14f86dd0ece1c745e34bcf97862ddc5c18aff00ba12ec005801514422f4c0468095176e1ac436e87670e3a2f3a5e9caff17862ddc5c18b6f0016005414a80bb23a205a448c832506b607445e8c03d12e92f3e51f8bcb8f3a28ea5e3cb7715fe2e8c5e3835a97870f845e18b7700ba0f543b584d117931b741b58442978f0f6c8844bc596ee0f6c57f8ba3054244241ad4bc396ee2e0c57f8b6f00ba12ec1f083d5002e002c00888c90de20a843518049178a2f0c5cd881700c62e8c13f835b039a080c7ee4bc5927e28f44de82e31b1d2f0e1f083d509aa06dc4a28bc18f5a24da5dfcca30e9d2ede25d800b002a023404a81650d62232230fc01700161b6c30f4baf85f23fe25d6c01722612e8e1f183db0646488a5d0c3d500160044865804b1a092e6e33b86711f450406302898a81ff03f407f810106ba4a9c190930497330f540058048972f01546824b9580aa24ba57fc3e3002e2dd457f4b8d9fb207a25c3c64b03d12e161f1801726fd2e0e4938d5496fb0f8c00b8b7496f713d481f4b77924e35541a58d7c96e3086c0f14b6f87c6005c5b78b7116eb087c0f14b0186da0da45804b7180ba1a645b7c4bb00ba2dbc57f83e307aa0db400b800b06d2012c89881e30aee086c5198da515e2195451586d50e0d2dbe33b86791f412db64bc89fd145e2fac4e04b6b9456182c51e455994fa1562125c36d002e002c06485550496066a5b4cb6916d6289c3c98a2496d71e743d48a4496d329045218797144509c600883db04e1)) (q (ReplayFast.packedGroup 6 0xad402e84bb108e2d1465b48478da61bc41b6836b0e9e43d456487230f7a061478f82bf139a19a63d289d88a730e9429b82b50ffa12ec29c89c105061b3c33489fd108e25e45b681850b4221ec2db8a37035614b42a288af1027204c0e3487b86d225e40c2853706da1dbc2ed8fd104563c42423c66913fa1b3c15a81d7094e206425d8847098e2834962876f12fa286420e84630866220c3f88fc51325211e25d83e107aa289426787b90dae426c51e46698cd2111c4bc4669856a0a0c02e84bb030a3c9c4238e9b0b9e16f451e8a370cd240b2423c4bb0ce610d451e4539874a0ad40eb8819097614e443d84bb00ba462c39c83a503ae206421a8041108e26c243dc7af137a0b5c423c1851e3e04447734539874a1b1c15a84bb0f621ebc0eb84a710320da429c876f137a28844ba897d098e111c50a8a0913f21074231843311061fc4930891916aa2fc47c84539874a1b1c15a84bb0f62075c253881900ba462c39892c512c625bc57a822f098e10d44be896b12d225b423186ef083a10cc43d88830fe61fc429c86b2874b0ad40eb88190ffa017425d836d001600541b485bf074a1bec5cd8a2f137225c43d787b10f3228ac50e8a310b761744263843512fa28a45aa8a0513ea284c48b8093179d1bee3888af90df628bc3d58a2c8df7171c06445bf86da132c23a88470a7b28743db8a2c88eb0db41b586f1173628743dc87a514562e0c51843a5856a12ec1d28a2f0f5e1eac5158a2d086a01044fa443586d2173c1dd43a5856a1ff402e84bb01922e6c37d804116750ad63fe805d09760db415a83a50aba03245cd86db167e1c442e3804112cd0e9615a81d7094e20643fe84bb06da0dac1b489e3074a078423a89eb099613344f089dd0d9a14f44b385bb20f227944f48adb0f3a11dc4f686f30e9e16fc4d7926b11ba020c8358435047a3e1229ec7fd13c611d44f5805d074a462c0f082b503ae20641b6836b0a7a21fc3a78b45197114f63fe881903ae11d44f584cd13ba1b3426589e1056a129c2df89af030a2b544f484770b3e14f256ac2b50ffa11d44f5881903ae132c4f085bf135e061478f805d0da61d9c39184f3138916fe3fe805d09761b7c950876713d21c743ce89ec88eb01748c587fd15a90e9615a81d710321ff402e84bb06d2279c1d289eb0e2218147cb8f2717f21ff425d85bf16b10e961f1836d002e0dac26589e10f421ecc4f689e90da62caa15ac819002e002c1d2847515ae0ad417e81a295af206400b83a5001611d40cf82bd0ffa278c02e918b10fe26bc367873313d22ace5a08b5890ff0bf456a89ea88eb1ff41d289e300ba11d44f58ad523151cce4f1817f06da005c0058369135e068496185bb104e279445685850b5f14b42a242b58ffa0e944f189eb00ba12ec1b489e70e221eb43ca860513c227b47cb897d13be16bc8dc82b48b5f005c00592ae88eb0e940eb84a710321ff402e84bb099613344f089dd08ea279c3d087b313da2b244f444758ffa278c0bf8017001611d42d789e9207a3dda2d7c6cd0ffa017425d879d08ee27b438e8b010ece279436f8585135e14f6041926a88eb1ff44f186cd02fe017425d858108ea27a43ce847713da020c38e926b0ece1b7c4d744758b02278c366817f002e002c83c85b70b9e06844f289db0d4614b423a80670a8a21fc21a43a583ae20643fe805d09760db41d2853d09961b6c3b389e10aaa1c744f687a10f3a279c2e189e88a7b1ff402e84bb06da14f4388907f0daa4b744b38b4f0aa914f63fe89eb00ba12ec1b6836b06d2462c39c87331f06336c29e85810aa22cfc2e385c30b5e259c4f489e50f261ea414881ab06fa27b44f089df206613bc1a98fc315ae271229ec9eb23161ce41b68f890aaa1b544f486f91f090e9640c87fd07c60e9429e82f1221914f64f584bb07c6005c005819b20fe27a4388879313da2f5481243a587c60bd488641d79032075c1f187fd074a2fac4f543a58ffa017425d83a5156603244f1853d0e6e462a559c4bb00ba0e945fa8b770ffa2acc5cd89e30b7e2fe64b38183130116fe2e885bf0baa279c4f289db0f5a1e541be89e113da2fde4be89de956712ec02e83a516ee1cbc3fe871123162acc2e38ad513c52ace3fe84bb13d21ea44f0879313da0174397871123162b544f18b3f0b5e2acc4f24ad58c162602559c3970ffa01741b583690ac20df42ee89df1d5e42021d2c4bb00ba2ddc39787fd06da005c005836b06d22acc4f487110dd21e4c35f87a9231627b44f0873715aa16041d2819f15be2cfc2a885af052240cc4f289c503560df44ef84ef06a63f0c56bc94f170224321d2c5d313b60e947cc4ad58976017439787fd0e22462c39b89e90f2627b47ce8b0113ca164c57c8ad50d312ace02e836d15ae2d045598ad7002e002c962819e9683005c00585c30ba2067a56bc4bb00ba2ddc39787fd13ce1eb43ca89e113da25f44ef91b90ffa005c00582b515ae068a15ac4bb002e002c15a8b3f13b617540d042b5802e002c5a0837d034216fc4f241d79032075c15a4bf59e4e1cdc7914bf1888e16fc4fc837d14652dde1b48f970e6e3e4a4bec36b06d22bca125c36b06d226dc4e189bb13620df457989b483af12ec3d7805d07c6005c1258bf112fa0a945bb85d103ad2dde5cd898f1456182c8c5497d80ba2e6c25d918b0e6e) (ReplayFast.packedGroup 6 0x1e2489781270ffa017425d86990e21049e3fe84bb07c6005c09387110fe227a44f5879313da21fc559c7291eca078a43fc07f0ffa1fc425d812713d627a43c989ed00ba1c448c587370e621ce41f1801710fe253c5c38b2090ff27140668191107e200407847f180fe03941ea800b009201fc07284bb024e2c4444188af0ffa1fc443f83091fb121fe3f8812700fe03943fe830310fd1fc603f80e50976049c5888883115e1ff43f8824d060a21fe03f80e50976049c5888883115e1ff4388801107b621fc40486850c962c7243fcab30f56275443f895a9567275c43f895c849b0db41b58fd9049a40ca457c3e1002a03845bd80dc91072ca43d5879f14891fc607283e107aa0dac0db84898912135a093c581024e1fc403f80e50ffa12ec005801506d2220c04a808d0dba17cc45784c515661edc3da8ad514422aee379871d03c243d2559c9df13c211ac3ce8ce919d62b944f648af80fe03940058015012a22ae36e836b087d220e03f87fd00ba0dac0eb89af05121b1440c876b057a220c46e882314c62d8c4ee4883851249ac22089dd15522206232890d2536277a40cc4bb0ffa01fc2c6881913da1e744f084c513ba01bc2d78eb105be260240cc71d0de603941f083d506da0dac00a874f21ea1b744ee84d100de3f6c75880dd05923f644e241d789760dac3cf87b503ae1b7422141d7903201fc07283d50016075c02e876b00fe03941f08015250921ee07283d50016075a40cc07f01ca0f841ea84d1103221ec75882d505863a444e189ad0a3a40fa43dc0e507c200543e28fdb01ba3f6443d887f135a01bc4e4487f85862d2243dc94b00de254a40cc3e107aa0394268836d06d600543b085af0f8a1bcc7ed90330e9e03740f08ca912b203344e947c5941e01bc4e145af86da0dac6528bbe824f01fc07287fd09760db4005836b002a27a409385af098a282c3f889bf012a0b540378ca519461f123f8c05d0ece1dfa3e2c74f1d611d9e36f872305e61d9a2d7c36b11ea017425d807f0ffa27a409380e507c20f5400580150b5e28ec3a5926d1fb61b7c06e86e7812a075a2d7c3e3002e490c2a2ca0b00ba01fc0728017001600543b2907b0dbe28b44df809500de068c4c882b5830e3a520ebc049036d049e07283e107aa002c00a8ad514461bcc38e8b1f03c243d436e86df09a2025450589bf0956020e0378eb680ff1ff425d83e307aa0db400b836b1032075c15a807f024e1b9c43d85450996133456a86f30e3a020c5118b1f03c2497c3a790f50c3e07443e2408389761ff440c81d7056a01fc09386e710f615142658ad50e3a1bcc266858102fe129c1b6836b051e1edc3da8a2114060784361874f21ea415c30f853d0ba627cc23d80830e0115160bf801700161c4458884c70a8a2be40d0804116711516388858106da0da42e385d30b76295c4c68545115e22ac3f888dd0b5e26fc3598a408b5f1eac50689c108f649aa2a2c5af0f562834517852d0d8615122d7ca2d14821b1c2d7487b824e01fc15a87fd00ba12ec1f1836d10f6155435286db0e2221fc5948f65204921fe02e84bb024e21ec1b685550db60ad43d58bd890f71b9c47b807e8f8b3bbc91a8b8c8df70db497446e780ba12ec09387fd1032075c15a83a506030da41de808b14ad049e03f805d002e002c18081270d9f3b54219c36d0daa170c2aa412788660ad40eb881900ba12ec09384cb159214e644187b90f46289a093c30100fe0ad43fe805d09760db400b800b2372068409386d50f5e155496e8538860346e425d92c5056a070c43f876f20fe01fc0bf81d7094e206409387af0f620c02219c2b5097621ec3678433258a1dba367c2b5097621ec03f81270f5e1ff402e836d002e002c0cf86d50aaa4b745a08539967624640218974886701fc559907f056a12ec40c887b00fe46e409387b10f5e05fc0eb84a7060326f45108a2b0d9e1acc263897d088e20a45048a1513f2220420e84630865045e00b800b1576068a03fc1d710320c0403f92a1022e1a7a03fc301056a075c40c87fd00ba12ec1f1801700fe1eac3cf83a50e222f5c52243a58976132c17e853880ff0c0415a81d71032017425d83a500fe132c29cc6df20ba2b521d2c3e3002e1f1203fc4bb00ba1ff452082b50602206403f8b0f074a00f456f43a5a31629040e186e70df50c0602e83a50a722b5c8c5830114821b9e3058990860314e41d2853715ae20640eb84bb056a2c4426386e70ffa0db41b587ab0f3e2704522903313ae0afc1808f1f030e264a56bc539056a075c40c84bb09962b5c35bcb1f0d6e288258fc7b90f6e28ea56bc4bb056a14e440c81d709962b5437984cd074a0db41b581e10e9e2b5c3db89bf163e2d3e0c38990963f2b541ea8f1f057e3b9c4ea92351fb12b5e0f084bb15aa1bcc38e90f50d7a497c4db8a031446268456b896f030a167c53d847f08ca245494d8a1095af0784379871d21ea1af41b683690b76287c2c2828315ae23744118fc513112b5e1b4870108f612fc4f94ad595aa289c3cf8a2295ab1edc3d28a42908f25bc3db89768a730ad40eb881900ba12ec29c84cb0da6211c43d8ac910fe426c4b6c96f0f4a25ea43fc81903ae132c15a84bb163e21fa441ca3f0f4a288243fc9750f7225ba43dc6f103ae0db41b5874f04c63fb2423c5391032075c26583a50a6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c4ea80cb8e523d945834087810e12ec19a80cb161e12ec12684bb11060cd45ea8710849b2c440b080f380220f6c02c892e81970b1438c8231066a12ec3d58b11110603cc043895b06221c44146809b019620c40a7c1490c8e192c4c681ad028d05260d384bb06da0da42bf898d035a051c95984db0256201c15540f389761c441b683690dda1bbc4c68a170c8e15fc27782730f19032e25d87ab010e256c1628311107a40ba043c4bb11062c4419a87110f560da4199815716462dec27a835324aa192c4ea8a17131a30a40a38b9d04620b140d6808712360a3404e8831107a4ad406580ef97a60522043c4bb066a1c44588888309ea0ccc0508bd3029d020e25d87ab066a002c00a80e505ba020c03382a30e222c4444188af010e02348ea808f049a275418680ef12b60ccc27a925501e503be1b580cd01de129c21f408781ca12ec1518b11110622bc03382dd0f560da41ce895b083e0c4404385f3137e110c50b8283109e275404f8821207e200c26d812a883f019c16e80e50016005404a8a0b049a12bc4ea830d019a03ba151c0e50016005415186b123720252151c0e5001600549c040f3931a0a8c37680e509762c4444188af066a1c4403382dd0f560db41b584a7087a40cc4ea8231061a110c043891b051a03bc066895b1646107c3258a17028e02740d68261100203ca221c06705ba03940058015137e0234141884f104220e443e895b073b0ccc0ad8e4a85471bb425d888316220cd438887ab06d610fc40e86e524ae3d944df8a17028e08bc141884f061e06b4410882d013e256c061c3331cb5020e04182a3073a12ec3d584410886030c4df444385ba0a0c42788291002110425380f2873b039425d87ab07c20f5426b8a0b095e110a151c08301ca12ec3d780170016151422091b905460e742e485cf0baa28ac0d08a09137a25d40c284af1d310e762c091b901ca151422082dd09761ebc027839d0b6e17442e184430e6e1cd425789b3140e25ac5028283109e14b40c28603104d110e1ea800b009234ba1cec369141227e4257839d1d750ebe02784bb03ae280c2e1830586de2872181c04f20fe174415aca2b06de2822151c083237203942a28441009e12ec00583691dfe0a8c1d58ebf1a661cdc8598c5a85470b7425d87b113e626c44f789ff16aa0a0c427897d121e20a44f887ef1521020e04191b909761eac19a804f06d2030c1518a0b00d62c3c15a86e3145a0dbc1de8a56856b220c072833506da0dac819830511310a8e1b581b78dca1112061c0e507c20f541b5848881070b7407284bb0f560cd402783e107aa0db41b583690106129c26a84d70a8a1c4444189bf045e0a0c3658069161e17cc50b84430dde1a943708f65145a051c18781b715f216ec151898d035a030c4168837104223b445b86b30a8214fc3a185670e3218b48f789d48187026404f80c302b6256a0dbc30f0506061439986b28107039425d87b10f5e005c00583690dce020c220805d00fe0a9c12588af12fa10d496e8b55036e1b54962923d0b6e12bc0748a01140a26cc4f7896b140e06141be8ec6849726dc0378a02836f01fc0278369086a2d542db81b7085e01bc1258fa4836f0da41d789ee81071eac4df806f0882282a03fc939136601a4488405d941201bc4de404f8976017403f80e5009e020c0db82b5060615148c58699148a1cdc75b86e788821f1234cc05d009e12ec04183030d321dbc219807f036e1e6418989c1145e0a0c16a86e7123a01a496787339046212c19b46e780ba013c25d808306061a643b78433145e06dc4e082b500fe005c00582a70d624b745068bc7247a01bc57a81851d291a6603f80e5009e0c0c15a8545036e1ff402e84bb13d626bc8c587371d6e01a4037890d0d6227722d7cb3313da27ac3cb89e0865b14e44f687a113cd0c0e181804f0da60ad4378807f01ca0f841ea836d00160dac00a913d0092098c87a874f0e4603846948d8f01ce3502181c923009d0ad60db804f00fe039400580150569020e0db804f00fe0394005801501060ad604a86b10119020e3fe832d056a26bc4f5804f00fe039402e84bb06da0dac2a28b05060640cc36b89dd095e020a196c04f00fe039402e83e107aa1b4c38e8aef0eca098c89e42b5809e01fc072805d07c20f5415a86b109ae0cb403f80e5001606dc00a804f056a1ac404a83d507c2135c4e08a0d00de3adc2558a25115e21ea15ac2b500fe039402781b700160054046854500ba0cb6196918a8a8b0f841ea836b09ae1b5c221432d80fe0b740db80e50ffa0c247c642b580fe03940db800b002a02343fe83d5123a270403482d51d623a44181903f25c2429443d41d783ae28f43dc8a2483af1ebc3d88a20836f46e4027c77f00fe03943fe805d0976002c00a804f0e96049c0db88830e461d9c453809503ae282c4df8a3b00de0b542a285af1d6106de25d87fd009e049c3a5807f01ca0174005801513d2279c4f6879313d61c8c3b388a7135e02544ee86c5103201bc3b5907b057a1ccc4f182b51301049e56a911c809f1ff425d836d06d640cc81f8127009e2c444f48b1313d5013e03f80e500ba0f841ea800b002a1d9c36e809509a21dac02781b725c23552093c36b06da40cc394807f01ca01741ea800b002a22bc7ec812705e6229c3b086e6824f0f8c00b8729065a) (ReplayFast.packedGroup 6 0x1e5450440b58ee20f6c1f18659009e12ec05a8a2f147a27044bc8a37050a061431988c31e5622cc2178823048502d63b883db07c6196437587950e2e26f45158975146608bc14281850a5a06ac05a929b142a10743f98821115208fc39c8542816b26f4142822f084e1bac0058015012624640368abd1d3e3a5c4108775016a20b223dc47b0f2a1e5c510447b947a1e84512431f875e419c1ce831f145e0ebc150804f13fa0dbc9038a0c863f0e741d782a10ee212ec1f183db06d21e5c18f8a1d053610d450289f508f605945aa81f1253616dc4d18663142628a431e846306fa3ea223dc39d086a27d448b90050ba2010c4b8431f875e419c25d8797075e0a8418f847b08fa481c501447d875e0a843b8801700160da414d91b9136611f40b28b5503e24b1494d923d0b6e16644ce896b1402281c31e818506fa3ca223ec29b12224b14021896a88f727cc14d89ee863f12ec3cb83af05421bac027836b06d20dbc4f990050b0216dc2e889f712d206ac8dc89b1045e0a140c2847b13e2116c94d84f10132243c4a88abd063e3f8a23dc185050a06ac027836f0d8e1c5c20e88130a5a1bac45b86a104a208bc118899b1362271c10f82eb23d90ebe3b88083009e12ec4f585af0f2a0a6c4f389dd03af0e7421a89e301e70dbc4ed4083809e12ec19a80830ee21e642d788830ede10d414d839d13fa28341b78a2e8107020c52284bb01e62c4419a8a41051e075c51783af14ae113e1b483bc888712ec388836d06d2069c155857f15f226342e981ad0d2e08740a343af9482013c25d836b06d216741b78a0d015e236c47388b120560a8c404895d23e2275c1d78af314310ebe374846f013e414c16ec4bb06da0da40d3857f131a06b41be814708a2136c95942a38e2218b43258647028e26340d68566815f16743608369015e1c0448e846f0be628620ebc4bb066a03cc0418a451622290414781d705462be40208a5685571c440d581a9131a2d440a342a389761c441b683690b76263415181ad17aa051a151ca410976295c388836d06d216ec4c685910b8e0aac16e8a0d0be60a8c2378a1885bb164423d836925360b72155ca410976295c388836d06d216ec4c685910b8e1ba448e84870546283455488e705560b7630b8a1885570da42778353207e257453f89d68547171c1b6836b0dc240cc2ad89d702fe065429888f91381075e07984bb066a1c441b48a7681e7020c079907f0daa25e496e8b350b923bfa079c083009e12ec51780f303ae28f414d8a0d0d9a0dbc4fe8eff088e16042de8979237228dc14581ab138214b40c281c7101a2f14405429b80160dac00a86b10dae481c16e829b14f103ce0418a2f009e0a8c2e885cf12f227f41b780f314190a8e0418a45054628dc82382ab13fa111c181c9c1145e005c0058979034214ba155d047145e013c00b800b072e0dbc50686d7213606845b642a38b6e2c0212bc5cf25a103ce3588720810f1b5c12b9046810712ec3d88083010e03cc1558b3303ae3d94352909b0545095e14d80891682095a155c0f30106021c027848906060ebc21a8b51083e25f4198864b1eca20243c686a50e2a1ca426d92dd2136110c155831108fa25ac50389111402272414581ab013a11c4227447d86de25c451489171426273c14581ab013a119c227c37d04622a12221c96913de27d448789f1138e27dc14581ab0d920274377841d04620c345b943af860612ec3d7804f06da0da43b78a0914560ad44be8fd10d9227e450a8a33088e1bbc20e8af10a5a25d48dc89bd045e06143598821104e1fcc45687310a850c0e25d87af066a0db41b5836920fe1b5482492dd073a1dbc5048975123228cc4be90330d920a2c37681ab142a274c20e809d08ce08c418682c5105a098441088892112113c4de837d1676411a079c083010e12ec3d7804f01e60ebc244830308861dbc21a839d083d110e25d87af009e0f8c1ed836912fa2dec40480c30d4a1c5496e847d088641241ce865c88fb0f6c77f84350b7a3d12221c62d088627e44b489ef13ea27c44e386470d9210741188ab913ed110e221836f12e2010c48b444392d6010c4884303809e41fc223841f01861a9484d9091060627e220fc9ff14620dbc50743af89761ec41d740f38106021c25d87b101e60ebe59981d7258a0a8e4b783af05460e7450e43af8976075c2e789f3075e1ac40218914854714dc4b780170016411c58081a1136e14bc50f40f38106021c15192c50106021c24482a301e60e7416d8435009e107c2c085b70886268c4b8828b154646e44dc44438d8e182c221836f08f912261b586d705ba2bfc21f444392d2266c22189f688fb26744b58a0708870a2c0d48183087b14b4406441f81060a8c0798087073a10d40278b55208e4b4420f83ad05b627fc4b4899b13622c041458aa30b1227da20fca0512ae27d448b89711372026c23e81810d4d0e7683f85c315d90a8e04384bb0f5e0db41b5893f0ede26944ac82dd12fa0c3c5048a150dde027c1518a2b20fe1b544ba92dd20660a2c0d4891913a608c41628aa7206d0a8e25d87af009e0dbc4fc844712ea46e414581a9137a06143ee40f38106249415180f285bb0dac2638bc28557255c1b789528547020c043843502c2241c01f8982849b0db41b489f70b7625a2043c4bb0f560cd44a087111106)) (q (ReplayFast.packedGroup 6 0x9d41368327064a0c841088343144e27644af85010db2117c4e18a1b059645da04ec09d007e0a841ad812b007e02741ce806507c60f841ea801703ce04a417680cb022e13544a38a27132a270c51884ad030e3c5a0a4c9890f5a263a095c4bb06d2022c1de8866813b12ec0328b7d00d20d1401f82a1175a49fc4424069947e1eb4513403f89760f8c00b8069007e0274095814916ea23220a4c4bb0f4e0f8c00b816516ea2462095c4bb007e027402782ff00d21ea43d3812b02ae06440a78149013625620c8c015002202cc1a28351034e2df45b786f304fe25f4058415796fa23220a7c069052600fc04e834b09761ea43d386e9025605244648b6f12b2058c4578fd91496274c06682310e320b4418b882e829300fc5be809c825705744648221007a25ba04ec301097500fe25d80690f52019404182710e2227b44f0803f0e5240fc8f88b7b1eca136c277862d0c8e253c0a389df131a0c6c04f81ad025620140ef81f6807f12ec03487a9010609c44f0806513da1c443748369138a08c438c81491642055c1a9815b0c96191c1c689df121a051c4c6809d05260c540d6883104c220dc41e88f30fde239c01f90968293020c13889c5097601a43d489e1129e03c40b0890d0a620a4c18b871909761ea404189e100ca27b438886e9029e20f4479909702921fe446d803f83220abc01f8a56855f0a4c25d87a913c21afc027839712fa3ee44ef874308e617f4547870083230a4c9478bf68293026c18b823100ca020c4f684bb0e2220b40a4864b0c8e051c157898c81e3020c4a789c50e3224b41c68191019a20f441f8825100203c425384af13ba053c4868303135e11041448067109d053e18b823100ca020c4f684bb0e22026c0a784c084e312ec03487a907c6005c13881e700ca12ec09482eb02c6251c0658a4a85d71ba425d8b69119226dc49b872923e208bc144815f02aa3d94323891512aa268450f809b063606b45ad427189761dfc1388b6901962322138c0e500160f5402480ae82530c8414a82eb06b502be1388d0881330334681406980ca020c1f1801713d2290c1938069052a02645b3835a8133020c4f484bb015e020c4f4834b00ca290c25d894117322df4464815d115e256c7ec89d5019a0b4469f4069810627a425d89bf0d9602641a580af12822e641718129128226fc0328a43010627a425d88c9176e05740b288af12b6246c7ec882b050e01a44ea84a7019a4d52094c9bf002e002c110899112ee066c0c08d68815f058c0af88c91236088401e89768133020c4f4806514860c9c25d8099119202bc15e907506b625dc14f80b5807a246a057c08313d226fc04c80af016a246c541806912822e1443640b589762324511808313d2019452183e107aa002c00a815902be256c06e894109aa012425680cb13aa03346a340af8976020c4f480651486026446483e3002e208441c80af123605640af895b128221f455989d4815f12ec04189e90132232401e803f12ee27ec2e98efe81330f5400583ae80cb020c25d83d500161dc405a8b69063e2dbc032879313d202bc4df809902520ebe138816304830124684412989761e4c4df809902521dfa04cc6cb045e1bac10f82211322269c4bb82e1063a06a41428181007a08fc48d8821053e20b404c8b2e82530c844df8017001600541af836105da0a7414f8991128225dc0cd891b011a06040348e92815f02d404184bb00ca1e4c4f48771063e2dbc5b483e3002e0a5405781f103d202e614a832105d60d72057c29509761e4c1f1801702ba05940b1895b1236250404d80af13aa0c841758b7506b502be38b836b06d20b4409484db09c6115c50b4065897602d43b88b6901060f841ea800b002a27ac5208065015e2834120891d052611fc1d7815d02c601244ae80dd09ae2514047809b00d620ac05c82bd05d61fe44eb88390e3606421d7c4bb016a1dc45b4808313d601941f18017075e296c93243af897602d43b88b69015e0f841ea8b4284830f841ed816500762aac29440af8ee212ec05a8065015e3bfc3bc8303007e2472108c3e307c209dc1908210815f0da41de84bb0ee202d40328303063e2dbc1b68369015e28dc2dd824086070dac47040af89761dc405a87791482247414980af04832cd44bc40af8b02020c4f58065016a290425d8771063e2dbc1f180170b8e28bc05788db116209444d48b6714bd019605a8a41010627ac25d8771063e2dbc5b4836d06d2270414486c5060628341d7829d044216ec51b841d0b02171c2e98a2f0ef202bc46d88dd1162208c12889a90646297c5528065057a058c48e824100d2251220ec4bb016a1dc40278eff08390ebe05a84bb0ee20da41de83af12f10c0e05a8a4109761dc418f8b6f009e0da4181847b06da0da42dd89791382005c0058a2f03420dbc2cf818513fa16e474d4303897602d43b8831f16de013c1b4830308fa28bc1b784bf13f911f605a84bb0ee20c7c5b7804f06d211ee53b841d875a1de2181c4bb016a1dc418f8b6f06d225e41818a77075f01043bc4303946e0da45ae8302863f1e6c3ca8a40816b013c25d801700160ebc18f847b053610748dc847d13821b44802934f0b0228bc1b780b513f911f625d831f08f60a6c20e86c90f2a0ebc0278017001640149a78581056a27e405ac4470b7a068405a441d941a) (ReplayFast.packedGroup 6 0x2f4c682409d80d20a6c03582a10de200fc032804f06da0da404e8a4d06ba09b4139832706422e8c87a91b9138627642bf86bd0daa0b2c20f84470141027603582a1007e01941f18017057a027477f84470b7a17248dc870f0d7a1a940508327038244bc44240b1968a25c44b1818712c1028651f897b147228c44e18605050a061431c409d80d20a6c0358065009e02749a7841e813b249c01f806b00d20a840e086f1009e0bfc04e836d00220da40508fd10162176c3838d050d4a294c80e40b180d24d3c03540a180220f6c5cb409d8542026e00883db154a2e52034c4bb01360194034809d06d60db436b90330efd027625d809b013a219c01f806b0542019403486f1064e0d7402782ff12760f841ea8017099e02845cd907f225a045c36a83e106da0dac00a9033153a03845cc8193178224fa050c04f09760ad43d6830514050276027803f00d60a8425d8065013601a40e082ff064e1bc41f183e106d60f6c1b4809d200a2a4c38785bd0d4a072c3c484fd0cba02848d3409d80d60a84903803f0976019404d8069064e0d7400b800b002a0274058904705ee17542e4808f033e1a7a058c9b70f5a26f204ec23b007e01ac15084bb00ca026c03486f1064e0d7402782ff12760f841ea800b002a133c049809d14062454510806d01621cdc0a4811717363a740c38a1c81633b043028673143a172475f409d8476002c00a80930f5a28240948918813701ac150803f03e20f54005801107b6021e0258b9680d7020c02784bb010e026c4f087ad13ce0e7409589e3121a01ac1b789dd0dae426c04e406b8106021c25d809b13c21eb44f3812b00d60f841ea89db04ae133c058409b810e020c03589af0d96026c4f380c313b63bfc22385c90b0216f44b389e313ca0a140c281ab0c0a10f2061c08305362774027836f13c641fc36a896725ba2d3204dc29b13ba075c02740878976020c01f89e90f5227842948083097627a43d489e100d626bc14486cb045e01944f6803f09b613bc27a89df129e027c06189c50e320b2c043809b121a11cc0638a57019a494c29589dc819b12ec388808313d20a24374806513da1bcc02783e106d6221c44588891046414c47292c32112110c935853f13ba130c4f140c7810627a4239822f0512030c4e2809f0dd212ec063888b1112414c47282ab24d616042c88afc818f020c4f48473013e1ba425d871100ca27b4027845106fa0e6c4f28b810c8e0b72061c09f010627a437484bb0e2201944f6836d06d61ca481991f11eca18b43238147131a0c6c0d6883304c222d4444927324a6278c37089dc8137020c03289ed097627a43d489e109de277c27a894f013e136c03589af05121ba4388822f010e186c4ee925311e2221c44585810d6a414c58085631319021e154808301e227a2035c065010627b425d836d06d646e44f486bf0f52278403580872066026c27a80f08137020c03289ed007e46e44f486bf09761ea44f0806b115e1c4404d80ef129d026e1b5836d00ca020c4f68087206646e44f486bf09761ea44f0806b024a03c2043c083007e46e44f486bf09761ea44f0806b07c20f543728b4280d7020c25d806513da0da404389dd00d6295c4be89df01361a9437180c313c6253c04f83bb010627a423284bb0e2201944f685810ba62be4148870111e2236c26d88b105461e1a04dc9e914ae25f44ef84650dd21c4411986f306da0dac87a90330e2a27141188eff0b022cfc2e985b913c62be44c6852d05221ad4063406b8106021c03589dc810f0dac04484c7036d01ae041806513da013c1f1836d002e0dac1b789e30dc62caa01fc08309760f841ea803f013601ac4f087ad13ce04ac04384d5237202c2043c083013600fc25d806b13c21eb44f3839d13c6013c0669047010e173c07989dc819b020c01f809b097601ac4f087ad13ce04ac06680b082570e744f1804f054e1ac44ee836f13b6173c38940b1935e12ec3d689e70016005448680b113ba024c094c4a908f201b475e40b18dae095c05840cd8106026c01f84bb00d627843d689e707c20f5426786b10dae095c48680b1a136276c04ec04312cd01ae0328083013627b401f829b12fa27744ef86c900d60584486809d0a3a46e44d7828700da10da04ec1610536002c00a8483053627740b0890d08ce1b2425d91b9135e0a1c548806d0ff63af4411873b211101ae04d8083007e0a6c4ee806513da25f44ef83e107aa002c00883db002a24b426b84af00d646e40ad89af012a014c0378dec80d724b44ee800b002a2434047806b08ce3af204dc03f00ca0f841ea800b002a0a8404e829b02c6059426b808f025202c4910809a81630f54005804905360f8426b80652372283c4a389c3095e01bc697409b86860af40b18015053605940ae82a10de200444be80b104fe069c095809b2372033204dc29b2372026a095c3e3002e3cc48f8409b929a242c4d689c91256272c04d8467153d033600a800b011e0f8406e812b1296242449489b3019a01ac540412b84620054005808f07aa01240a7807f1a5e12bc488895314020a1c04d8a83062e04aa0a7c231126224844828933062e0a1c04d8ac102571bbc7f1412982c600540058165011e0f5402483e102ba037441586a3128e24a449889051fb201b449582cb1a4d027601f806507c20dac1ed8369013a))) (q (q (ReplayFast.packedGroup 6 0xf8c1ed866314e2266a10cc1e100b2020c0ea81c3008600441ed8287049a276c168862d0c7a1a4c4cd85fd03620b745368fe900a6086419492f885bb1dc448780db215a0a3414b89fb13621afc16b844c85a3020c0ea804300b20a1c4ed83130ee200fc3c8926311f6208c0ec80db02fe0a5c55842ad82a60122143c36907650756021805901061dc414e80da839b0e2c57d89f70b3a28d206dc36d06d216ec1f1801107b607640ee81b100aa198c684900d0d25020e04180431631020e02c8043001600441ed805500ca020c3258693241607646a892f92456466a041c369035e27fa032ceff00b3010c58c8059007e1a2402183d5001600b440a405981061dfc19085d30b8e17442c0836d06d216ec0218a3713fa290451780650f221a2434187df0f96289452284810c56236c458825100b226a2032c043009e019433e89270365019604185c7008600fc0328695148a1bcc06d408380860f5400580830d121a0c02581cc80b3016485f41cd87c6005c6be802d23bd06f61d48f56829b419419f405986d200b459b404380860164080c3e3002e3b22041c083007e27aa045ceff13ed010e1b4836d00b2010c2c0908707c60f5477f81af13f227dc2c5858313f627d436a86270aa9010e0a6810100b20f8c1ea814d0c42005c4938da716e2010c4938059037a07540e683e307aa053431082ff0116113c2eb86f11a3200441ed8369262a46542ef408b924e0f8c1ea814d0c4200448658d18808701640de814d06da0da402185c10e2212ec14387e31fa2022c4fc89fb133627d41878a88850f279c0f9c41713b5076e06189b0837b05341f183d50c42002c0258dd5020306f44c98101131d06f65b586090c0e28ba0a6c05907c60f541b683db06d205343c88083007e01944f58a4504360c9c31381bd210e155432e86a50f1106f61f183db03a216d475782ac829b01641b481bd16a628ec0a685cd011627e20a6ca3d07c60f54313898f01921bec0bf814d137906f60de805903b62d4c1f183d50c4e032437d8fa102fe0eb477f89fd13f6260c4d8814d85c205320edc05916a606f425d83e307aa0db40e885cd018627f44fd8627130607cc37086e313de26c41708d9911fe0d34184806700da1fac54d890e837b01640de85cd022b030c08a41bd86d23bfc1dc811593fa18244c1405984c20164060c369077a027202cc1db007e0a1c1ab80c10de2163402c892e81834a6c0ed803f050e0d5c13081bd0d1e0da406087e10b1a1bcc02c8041077a27cc2348e1881830a1c0ed803f0f9a4a6c1ab83e107aa002c00883db2022030402985051a0a045429242af8c6a28e2155c17f0bfa1572151c6f114150a4e8658d04850f076c01f81bd0d1e08b2138c04113f109861b48211877a022c4b441bd837a077e1b481af15c506f60ed803f0f220f8c1ea836d001600441b481df02fe09842fe920b0d1a06f4310855b25fe084435e81af077e27e44fd92cb11c6233433d862d0aee27dc31a8633133627fc19e83310f1d09860ef817f019208c61b481af077e27d40c1898283bf0f8c1ea8017001608c40ef819f0336189c37d41df8462076c01f868d03be1bec98541df83be08c60ed803f06da0da474d81f7037a1a1c346857701922b9c51441bd83b600fc0fb83e307aa06f41188627019108c6515858f145108461b68ae8837b0db41b4857b037a089a0fbc3e306da0f6c1b485890b42166c0fb8a7d146615ec2bb81bd0cbe1f1c11541f786da0da4343857715d5077e00590c283b725e41b4804103af0ef44fe41cb8a0e0cb20e0c7c917a506de36a85ca833311dc1c841918da2298a0b0c5a511a9057634384f882b70b6c5c440cb8f46032a00ec0e9003902e61d480b882af0a4c554414f853e1cfa0a4c7d91ed9051e369819882630c9c9b2403f8e5e00fa094c0092415045e074915a81e70fbc7b340f1891a1fda077c3d7177901e60118078819b0fbc79740cb8cca2fb2063cf5f026102e61f490a280030ea4000406b86ce21aa034cf5f2291010e1b683691b1900fe035803f097601a402188c900220f6c04d806b007e0d7c1f1801726fe12ec034804300d6232401f8b6921320a541af80cb060d010e227804281430614518409b843e2e5202cc01107b60a7c8b1404380d2010c035803f07aa002c00883db00b225dc14e8aa5010d01660218069008227ea021c4bb00b21e9c4fc8043008225d2021c06b007e12ec04187a713f2026c14f8b150086246202cc06900d600fc03284bb07c20dac00883db06d2028414e8221157e2a941c3836114861de41928059260e117c50d846f1c31028601f80a10171030e1b4808a8173030c034806b007e019425d8a430ef225ec2d480b91386031c4d5821f03e20d7c14f82bd123e121c82a8994818f019406184bb00d21de44bd80b91386290c2d482910d7e0784035803f0352031c14f80cd06ba0af45518994819b0a44374836b064a0c84108895f0cc227643708fc3141e286c0ed809f20a6239a063c0c712f502e603281e100d600fc1f183e101721b8c39690f504fa00ec06340c380d2019402784bb0186290c20f8a310ef225ec06689c30606031a066c59d06d20614021891f0be6186c50d894708de0b8c47c40c78086247a061c03f0141027601e8041121d01a601f8065009e01a414d809d073a10d420f80a1924e) (ReplayFast.packedGroup 6 0x33e2c087d9038626541938131249649e406784db042211944c342118d8649ac2f08b7f11b6267c12f902b11ad051e3ec84bb0f361b0c02782ff01422bbc0b081471329058623f8160828f2bbc3cd836d06d62dfc47c81ab058e203c4ec86f50e461aea050c7d9097619940bf92c1028e028436d8aef16c206043c24147937e06044c84019810e00fc05287d9009e0bfc25d86650386051c10d801902fe4b0410886db014226fc0c28a2c814305fc96087d909761994148879b01420c9c9258fdb24f2136c121818512ae02145094243929602144da40a181422d82108c17f0cca0db4577855b16c206145b28a30803300fc04381c30cca02943ec804f05fe051c10d84bb0422006210dc36d06d60bdc2ac86f503ba1b6c81c40198cca00fc3ec804f028e0bfc25d83d51d36187c5778a430032077440786332016375a108c66503861694361879b1d36187c57781dd101e06ac01e8b7f02c3247c232929b143502960438665007e163410f82110b4a1b0c052821b0e3e238c408816103ba090c9ba80410356022a121c03f010e05841b6817f25824a240208eff13ea06144d841618832021c10886c3007e163410f80a504361c7c47188cd1022236c84982910b4a070c1b68a2702c2090c130827b143e06ac31981c7055619ea13dc66506d22ab416842618cca0f8c1ed86590b660b42121c66506da0dac1b4922d0bb21aec38a8723152a27344d0831925523f3a0b0c08704221b0c01f86650b1a087c052821b0e3e237441188e3102212ec14881c3084e0db41b487550db61b7c50e85d9136e061455e824302c2245412589a1126e0c8c7e7815f17422a2a10dc79b0f66289a052c6c30b4a19940e1842706d61f0c0988aef0976013c36d86df0c3e1ecc50e89b706de06144f98e9b0bb2033c183819908ca02945084211843e106451141dd86da0da400c8576810f00fc1f183d506da002c00883db06d2021c3c8826103ba08445d1827b0436432c025865f0cba492c84385b50b82463c682834b0ed61474168427b97460a7401f83e3002e2c6a108c791007e04c410882ad04f609e2156c3e3002e4bec52f427b83de2c1a13cc77b134908461f1801716e20842136c251055e28fa128c6370c7a28ca108c03f07c6005c97d8210843f4af401f421184f200fc098829d00220f6c8f68055257a28ec51a8a430c6639220eec08704c2088414e87911606075e52a803e8363249c0f0804f007e00441ed8055043e0d7c62f888d005906be027839d086a25c41b78968810f00fc25d87d9035e021c4b787d7083225d2043c03f09761f5c3ec80870b820b42043c4bb010e00fc3eb87c307c60f5400b800b07b619640d8834903ae42fc684804901ee18c40f441d7869e00fc1ed83e3002e0044029812f269906c625d8087125e0a7401f83e3002e00441ed931525f60d62043c3d5001600441ed8357010d06be01f84bb0fae1f641ea800b00220f6c0d783570362021e10d8086836325d420c896e835f00fc25d87d70fb21f4c3e181af06aa0d240ef836906da00642bb84bb07b6075c1e0821103ba09b451f8a21147628cc515847708ba236c4588251134a42fc0d89195005a33c2136d33d1ef5077613781dc842300fc2fe8cd319021d420ebc03f06da0dac36d85550ab61d14679875104f619b20d7c36906da00fc3eb87c3003215dc3e9836b1df20bdc1e0829d0db61554176855b0e8a1d6462f910104da0d6208aca2d0b2628a202cc04113b5010e1b483bf161500fe108811500b20da40d78043007e075a021c059022a084418b8043035e0da4344867f077e02741b4836d0aee27dc00883db0636014c15681c5063e3c4c8068d7e855b0f540058ef9055a361a18fc36906da15dc4fb85890b2a15944fa86d505da362a18dce451c7a1594724431792f2077c344803e835f0da40d780410d1200fc4bc421180b20da4108804307aa002c2278317005a2c5a18bc3d5001600441ed8e3b013a014c6be82ad1ddd045608a804307c60f5431382719ea200b4723411580b20da41de811504e10c5651d846514290c1e5118a7b13410c160168e48860705947f343019e223b1478b8fb91d250bde32a89731466169451a42ed86da156c806855480330f8c005801107b600541b48a7500321962138c27112e90b8e84382e283db16042c881ec80b30f54005804b008601642fe82eb9a1200b46be405987aa01641f186270016012c0218d8885c70b8c519858514550b8e2cb85830b1628b216ec02d1e6a3d42168c2d1144210544fc42d1882e10644f9427986da0da43294083889e276a032c1b50b8215ea02cc065010601641b683690b76010c4fe82d104f22864238846f08c624745209287141909e61b5801104f10b4604189fd06da0da42dd8a3700b2010c1b5801105a20df450c827984f21162168c9fd06d23e9c2c3859116a6290213cc26904f207720ccc425033211fc23c8a22833324540cc891a83ab0b440ea8a11090a285a168c915123611ac48940ad87c20dac1ed836908ae116c0568500850f0a245238bb0849b0dac1b480ad08bd086652184dd14450756239846d1445020e02c83690776020c3b880590086075413580da83ab016404181d5008608641268369077109361b683690b761dc40e1824d13b60a1c0d881d901b642b40bf829713f630dc4d842878ee2)) (q (ReplayFast.packedGroup 6 0xdb41b58d5318be0b3435d87231399029601f806d0fae16341a6835707aa002c01d804900320f8c1b6801706d6005462f841914121b7435d82b9269901b61f1801716ea01b425d80a5043e02fc3d0879b144502fe5e58a20814b01b402782ff007e029436e8aef0976289c51f87b3257a290a052c06d009e0bfc25d8019007e280c5be8a090f421ecc5078a0b01431b4c577406d809e0bfc1ea800b0076012400c803f06da0dac00a8b7d00da024450789310de60c9c92588af019e02544d980a10696069a050cf371056272428e82c91aa5024601f808f86d60f0a036c771009e0bfc25d83d5001600ec0248019007e0f841b6836b002a02443cd806d05f20bbc1a580e1011e1d3c05086b924a224c4049819281430dac050408f8ee20f54005804907c60f6c37a86f121f6203c3198c8480db00fc036808f0ed5028647a8b5e80db006401f84c500d9023e02782ff003200fc1f183d506da0f6c04784c505464482047c04f05fe0f54005803b0092006401f83e1002a026c505893124a22c9404780e11055026e455803e8123006401f808786d62cb201dc03f00160dac00a82fb0076026c02782ff010e132c0a48091124e047c9328a9711ea024a043c09b009e0bfc25d8087007600fc17d801914061b742668aef0ed6289c493811f06ba0a845118d050f3606c4510409b810e00fc00c836b0fb202845014087807600fc17d8019010e029404d835e814b02940438019007e026e3eb84190135029601f803b124e163407f811f010e029417d80bf06b9047e17d83e307c20f541b683db04ee0c841929121260903fe043803f05f6006408f80ff068e0c9c3b584cd141d047e04380a5017f0a7405f40ff810e00ec01f82fb00320dac1ae87c30142283a043c03f06d6028401f801901fe021c25d40ff8032028c01f40c181ae079a052c03b007e0bec00c8081014a028e3eb80a2814b0f8c00b8a5b152d020604080a4817f0044493803b007e0bec05d87c302620a4c1af40bb923e02d601e897a81370bec51f87c30135029636e805c807700fc0b180190076280c266803f003222ac501403b807600fc00c836b0142028e20c8a0881431b74266843e8137282451f871d158d00ee01f87d70976057c0b182fb003200ec36e86d314062444505879d141e41d401e896a807700fc3eb84bb03c2058c00c8aef007601745018a0f010f1e74036d2bd141501761b584cd088900ee0f0803f15de1f5c1ed801102aa014c0af816305f60064005836b002a042c3b5861d26a20f841ed8501002e002c04492c11406254c507819f09c208847214019810e006401f803b211a030201dc03f003241a421383d500160f6c00a8049011e00ec05d80a31a0900660528427007e0f841ea800b002a026c0248ac5012a017400c80a100da064c9ac8ab480db1f5c1f18017125201b4482829f03e2078a050c0190016109c00a809b012a0f540248d2080ff092c49b40198016026c1ea80490032021c01f801107b6047c029815900fd01760058427002a026c04a80a5158a0f540248019127e017451084ab1a5d026e0528019010e00fc1ea800b016a026c3eb80ff137a012c01f87d7003201b448c814f003201b448c815f00220f6c0298d04813702fc01f82fb00220f6c050809b06bd02861ea800b02aa012c1ed801100a6021c0e1800b003200fc00b80a0823f070c00b800b0143066c0508d06817f0064043870d007e0bec14f815f24b60d7419380be816b00fc0528019010e019c07f80b4817f198405f40ff8f221f5c3e989bd144228ec368847701420a1a05ac00b002a109c049815f053e00fc17d835d04ea02d205fc327064609cc052801906da0da44d28ba3147e28842bf82511e1902d60058015084e446c04940a5884e00fc1f0800b002a1f6405282fb02c6132c0488927023e449407f40a5884e00fc0058015014a41a4067808f04ea00ea052c00b0032021c213803f002a02540eb80a500ff028403f40a5807e1f6414f8165017d01fe0058427002a02541ea804900fe00f4482407f8386005c005819b00fe348a050c1c3002e002c0cd836d01621b6c2ae861d137a06044c74019807e4af400c4091807e0bec0b184cb124e048a00cc0190b02021c01f80a50fb2013c17f8665084e0f841b6800b06d600540508091016a26fc1428161007a246c14f8165152e051c3c1892705f61bcc7ed80e30355051e043803f014a1f6400c8581009e0bfc0508091016a26fc0a38665050a05840e1842707c20db400b800b06d600540b28303152e4d7449382fb033632ac0d5c941012a069e3a78192828f290c0a389a7050a013c17f84bb03ea209c40881c7034e06ac01e880f12361bd414f832e83eb1b4411f8abd057a496c48d4147850a06a418e8637028d05861b6836904e60c2c1918ba3064e269c2bf81a904da051e0fa81c6816b0244043803f014a109c0678275007602d2067d0690fb2002c00a9265175e05940474091807e021c05287d9009e0bfc00c8581014212ec332842705221b0c3cd80cf028e1b7c83492c1052a2bbc0b085e116fe09e40d381ab0646203c9328baf0dea02420a3c7d913860c9c9258fdb24f2136c12140cf807e02943ec84bb0f36021c02782ff00321604050866503860f8c1ea836d06d2051c36d85d9019e18940a48b071fa205844a382df11f1) (ReplayFast.packedGroup 6 0x6425d870b024d033e01f81c306da0da4343868d0d1e1f3c2aa80c18aee03040fb811481831a3c0e180170016067c1188e9a814302240f0803b003200fc0508aef0202259c4b680c08143026c044803b003200fc1b6801700160da436e86db0da61b7c05089e913ba278c4b389af08ee16ec4c081a313ca061c56d88f91d360af4347868b0ed5028601f86d3011200ec0508847018312ec34781de81430f8c00b80891d9200ea04dc01913c2022401d803f018226dc04686bd0dba1b6c3698a1d1446029404d80a112dd026e10e898913420c3c04d40a19446167c8318988811b00644f0828303c200fc1b6836b15de289c189808d0d761c8c4e682bf066e213441280cf014212ec0939079073a25bc50e81851519033e30e89891f8a2872060c08903c200ec00c803f0dbe2bbc060868d0d1612ec8238126818302240f0803f0dbe2bbc00c89e10076005c0058369014212ec0938ab720f2411c4c48a1d12de067c2e78183159a27ca050c1e115de289c189836d06d21e44343868f0f9e15542bb8a23143a038c50f408d93c20db437a86f1012e287c51184bb051e1a34347833f0aaa213450e88df0119026e141836d05a60cdc42688251f8a08fc50e817f0db60832049c9c306da0da454a8777132e18b43198fcf137502261b483bd05a1010e00c803f019e028408f403b8032010c01d89e10832279a01dc01901fe12ec0218eab007e0f8c1b6801706d6108c3a4875100761b7c0a3403b80860dac00c80ff09763aac01f836d08461d244368751007613b404486d3036e1db4049897e81130dac00c84bb1d5600fc1b684230e9221b427687510fd22bbc36d805d0126263c4c5808906222a22049c2d31b1226f430389b8811325fc06b894880bb26fc1698990808703fc25d8d51007600fc1f1836d002e0da43e787bf008602242dd805d0126079a040c08100fe2ec437f86c31365024e00c803f07c20dac1ed80d705ea05bc280886d01023f0c04d82d3137e270c4d9894b012626d202ec019007e1b7c17e908d171601740b7819501ae02b443680c113aa273c4e880e3851e053404640c1858213244c88985051a053447740ad86260c344ec4089807e354401d801907c6005c044908d018205ba044c03f06da005c005819b011202c436d8122811300ec01f80ad0111026e4c88995130a25244c38093851e1d02044c03b01fe026c04480170016066c25d803f0f9e00441ed80930e460aec0ba4093807604846a883e1002a29240718199025e38b2044cd510076002c00a80890125048e30e855c811300441ed815302e90176044805c808700ec01f83e3002e2f6c00c80ff0976048c34480428247048c01f83e3002e051e3b681e6824700644c0803f002e002c36d86df13c626bc0d181871acd03fe00c803f07c6005c07f812282630f8c00b803f0032048e093811f24be078a08fc6b713c227a43d989e681ff00fc00c80970da60db41b584230d761c8c3bf40dd8256036e4b3803d1219033e0e5853913c102fe1268a16815f18b43198fcf13c902b61f18bdc814b066403fc425253601fa051ca2308c2285a03fc477166100ee00c803b02e2354201dc019007e002c00a803b057a01fc36e87550da61b7c25d8095014a02b449689dd13d226bc2558477014502b60058015012a1edc5058941137e12ac0378ea6814b0064093803f13c224dc5018a23136e0a3c3da81911442208c92f884b20de268203fc03b007e01fc05284bb213a00644f0803f024e288c57787b503c22882052c01913c20af401f836d06d61e443ac8c650e922bbc37b86f50de23aac5138a11143e288c189828f0676213446f808d143a15542c085c50e0611bc4f9408d8d82161437e407f807600fc1b6836b011a01fc00c803f0976029409389e915de1ecc0f089e6814b427401f408d807e023425d909d003200fc58f8abb024d025e37886f3024d023601d803f06da0dac03fc75918ca1d24649802d199100ee01d8015007e0f8415c80e1102e00641b6836b253601fc36f8299209e2bbc3b686bb20623aac01f801700161a2430e80db033d01fe01f88ab002a002c04a807f126e24c449984611d4901fe005803f1156005404a83e101ba006455a812f00fe025c04689dd13be118425580a380de3af204bc9b5136611842558db8811b0b54436407f8016005404a89e1136e01fc16a8de68077354401f801902da474c1f0800b07b6005401d882b04724a6c45580950dbe2bbc27d825d011a27344e584dd13b1023600c8097011a278204bc01900da0236161886c80db277c26e89ec807724dc01f929b115624cc49884611b0100661f1801714b6075c03683d5001600ec024803f00321f64057835e803301b41ea800b007601246a8806d003200fc0468a03012e283c05280a306b502961aa82a109761e745054097807602345628019126201b401f80110f86492c1ad910b245604cc067881a811b01b401f86dd011a1f0c577826306b5023600883db017e025c05280bf007e01b401d80cf06b61f4c36e836d00160dac00a808d02d2474411980ad03aa04bc79b92f9005a03fc3a38ceb0d7503fe09a823307b6004402a803f0abe1ab410740cf8016005489440bf80da0f54005803b048102965e4803e80db00fc03687d90b1a0d341ab83d5001600ec0248019014a24dc50189890dba)))) (q (q (q (ReplayFast.packedGroup 6 0x25c54489b8812f16cc0ed408d8dea0234021803f0f220db41b591f511ce413446980970db616cc2c686bb0e46271c0208964812f0234045803b007e1f5400c83d5002e002c0d0804b045a02c46b3408d8116010c3c885c10b6a02348fa88dd082e208c4fa8fc51305023620b89b0811700ec01f87c100861bd436f836d06d608cc35d8723015a0a3c3c8814d007e1bd436f836d06d608cc35d874700860a3c3c8919d0dfa1b0c40e8a050b6616d44f7804112d502260338043051e00ec01f87c10f2228e4189833f109a237c37e86c3011e281a040c06700860a3c01d803f0f821f543c881dd14720c4c03f89bb0dbe05343c8836d233a1bf451486c30aaa281c3ab88aa80ff0a3c037c14d23e901b6826833e80cf00ec01f87c10faa16042d181dd0115010e01d803f0fa21f5400c89e713d2010c2c0858b0b4a2bf2021c0190f2200fc01d87d513ce1f044f680430fa227a4040836d06d6019c35d8723138a01fc47e88df0e8e01b422e81571101019e00c803b007e1f444f487d513ce1e4436e86db0dbe27744f189af1586238c456806713ca26040c38fd680cf1e4400c803b007e1f444f487d513ce1b7c4d786db13c62b0c46e88230dba27740448967030a2af4853890d00ce01bc54d892c811300fc01d87d50f82077400c89e70b8207ca040c233046a26bc4e282890d8a01fc47e88df0e3e1bf42c0858b15f901fe38d831906da0da454a8777015e2662021c019007600fc3e089ed0faa279c1f183db0dea43ec4f2863319ea010c67f8cfd003200fc215806d91562772021c019007600fc3e089ed0faa279c37a89e50c661bdc4ef83db07c643ec3e889e9098a27742328cfc8077006401f807f008612ec04487cf13d2006403f8043097600fc01d87470ea627841f0836d06d60f6c0f087bf0d761bdc86889df00da0302021c01900fe00ec01f836d06d61e4404b804303c21d3c046812713d21c74577925f20ae1b7436f899913c6277405289af0102259c2cf81850bc1020603f80190f22013c01f804303c202340938aef0dba27741b6803b012e0dac3a7871d20ae278c1b789db0dbe26bc4f480a524be266404083690b76174c4f28adb035a49ac46d88b124e618b4348408d80861e4404640438f22013c17f8042811b006403f803f20f20372040c03b003200fc1f183d506da0f6c3ab84bb009e025c17f912080ff00ec00c803f07c20f541b6836b00fe1e4404b80810b1a023426886dd15de1aec0938723237202aa046c3d50016012c1b683e30076006403f809707b60f5401f80810b1a448402182bd0f22005c0088015011a0284051812724be01540f4903f1fb24dec49740a3807600fc00b800b20f210cc0d086a302163542050c36d07c600ec00c807f012e0f6c1ea803f0102163489082bd0f220dac051813109e61b4c56486bb0f7a1c8c169897e811b0db41f1803b003201fc04b83db07aa00fc040858d2242010c15e8791014216fc051808d024e0f6c008803f24be015402783e3002e07a48f886851e2a3462046c36d07c600ec00c807f012e0f6c1ea803f010216348908043057a0dac3698ac90d761ef439182bf0cd20232051d2a1074902861b683e30076006403f809707b60f5401f858d2242010c3c880170016028430f8aef0d9e049a050c07f0b1a04040214081810201fc3c8804f0032025c01d803f07c60f541b6836b07b60bfc3a780432242366443680a11aa6402c77285410b7d028601d803f099a0f8400b800b24de042c05086a320f210cc564896d03421ef423a81851ad102866cc8791009e00ec1f0803f099a49bc00c801700160e94093871d20ae14f429d85411b2e22f46b4408180fe1e4400c803f0102078462e934b023d020601f803b07c20f5426886dd003201fc3c88aef0086049c83c86b104ae02744b6407f807600fc1ea836d00160dac25d875b0ea61d1c05f858d15de1aec03f84cd009231b41f083db21a21bc437b84a70102028c16a89b5137e0284060c46b19f1028e4a08929128e24cc14786c509ba11ac0df40a1938613744da4081936e0b5449b407f80762b1425d80c1017e00fc1f083db0dee09f413b86f10de6434403f8081136e280c5138a1114460a0c5d8874111b6255441c80d702a627340a582bf0349020625d86f30de21bdc06080bf0076129c01f80a1051e020447288e7114a413428c80a314360c4c19f40a389ba137c4af80d7015a0cfa050c3e107b6434437986f104ee1bdc00a8a43142e028426e80d70c623c84659407f8de21bdc03f80a30849030606080cf0dee1bc446c80c107c200ec658926f18ed033e01f803b0e8e1d4c1b6836b0b1a1aea060c0bf007600fc3a9800b06d600542668a78817f00fc01d87470ea61d6c00c836d06d608cc35d86f704d61bc412a80bf03aa030426681711961030637886f703aa2b140858cb0817f0f841ea908d20e500ee1ea800b009600ea01ec03d12cd024e04989bc814326fc4ea828314860afc92c884921264aac84a84db043202fc4ad409b85aa096a01dc03b007e0db41b480890142070c04d86db0da6033c25d86870d1e0302067c1c3003200fc093925f0445026e050809b0112078401d8019007e2bbc06784bb024e038c2e781150f4a03fa08ac04113fd03fe01f808903c2006401d80a1019e12ec577812701c6173c095809c81c7) (ReplayFast.packedGroup 6 0x282a005c44f00860f54005803f007601042658049007a07841b6801706d6004400a86f31fb60704457874f1fb201944a8811b0132271a032c03b007a07040334053889e00f40f0803f0db62bbc06180528083113c02080c313f50106036844f0032010c02784bb0f3e0194020841e80cb0064147806d089e00f40f08043007600fc7ed81c115de495c03285810a46136c03780678086013c1b48cce80cb01940e18067089e010c01e803f0e3a41ec0f08aef0076495c7ed81cd0a4601b400c828f09b62b84037c9ef13e202144a8406580ce00f4021803f0e3a41ec0f08aef089e187c2ee8c0500ca3a6a033c03d007e0db41b486471f7a2aba032c043007a00fc38e907b03c22bbc36f80b080bb01b406189ee80a7006402180530975010601e81e1007e1b6c577804080b327ec1b78a2c808301044ff405393f61e7c4ff4041807a00fc36d80530b8e0784577804112f5006600c803f00b21b744ee8043009e1b6c4f1836f010501661b483bd00ca006401e80430076013c01f89db00b2259c2e3805c80b3006402c405d80ba278a032ceff0032014c4f18043009e00ec01f89db00bb0dbc04789dc80a700f401f836d167900f600c805d13ce00fc01e805300ba28ec0328043009e12ec3cf8a3f05fe2bba032c58106da0da435586db05c6086a02ec053007a1604021804f0976006401f836d06d21d2c17f8aef04361b6c84383c080a700f42c08043009e00fc3698eff0502424457783ad03be07744fc858f13ed00f6021804f0076006401f806f00a6278c02e829b24a22774486836f13b6111c01e405d8032017402989af045e01bc4f180670086013c25d803b007e0f8c1ed874b13d21c747ed86e9051201b44a789dd06de276c4be89df013e23c423284db24d641b43c588db06160cc456c9077105a26642e081a912cd014e037806700ba010c02784bb007600fc3da82ff00fe3f6c577806d0da6282c4df8a2d12b60dbc1178283062227ec4be8a170dde027c0408065146a02244d388f7169e00fc021804f05fe2bbc369808700a502260d686352005021e516803f0e3a010c1ea800b06621e2402589912326181c6bb4053807e00ec7ed83db0022014c713406586da0da4032408180ce010c25d87b5007e00ec02e806f00fe3f6c02782ff15de1b4c51689bf07b60044029801906da0da430f8977030a3a6c2ec8fd10456389a03fc04309761e8c027803b003200fc3a5829b24a2107c48f8447016901be0338043009e12ec01d8019007e1b6c17f8aef0e96494483f80db0f4602ea033c01913ce00fc01d80430976019c51d879f147e3f6c4ac831100ba26f4141806d141225f450a8315013e23c493584db11ce40fc82689d3057e0cda036c0910075019e021804f007600fc14d92511232019c15a89f9088e2f42033c03f0076494448c804320fe2f4202ec043097600ec00c803f04661b7c577805d13ce28fc3cf90f91475017601f86df04662bbc02184bb0076006487c874a808700fc01d87d50fa2019c03686df0102010c02e828f0f2201bc189807f067d02062b0836d0b0219541e081950ab501fe4249093109a237c021831300ba0a3c033803f00761f543c886fd0d361b0c3bb8633010d01be021805d051e1e44037814d00ba019c01d803f0f821f5451f858b00860a3c3c886fd0d86023c507406f807e01b436f8233008600ec3e083d506da002c1b58311015a257c39182f301ae1aec0248947132a0b64636406d80ba019c021803b007e1f043ea879100da28fc4e1858b23ea239c82688d313b201fc188895f01ae026c4a3406d80860c4c0368043062601741478067007600fc3ea879106d201bc19f884d11be07b48fa406f80ba010c189828f00ce1e442c5806e80db010c02e828f00ce00ec01f87c10faa1e444de858b00da024c34d814d0df901b6147806d120101760338043007600fc3e087d10faa1e4451d8a430c660c4c04089bf00ba275438d92ad11a50176021803b007e1f4404087c11486019c3ea8a3b0c660f6c1f185610cb21c8c11a89bf05060c4c3c883e307aa0db41b5805d13220ce44268849104a424c7e28777145a1a6c36d823f0d7605fc66b8ce3253e1572040c03b007e1f043e88a4300ce1f5451d863300860f6c1f185610cb21e4400c836d06d60da411986df0102275439182f30d761bdc1358cd719ee285c95f837d13f645a477f408186261c6c3bb8901209a2644160825a80cf010c01d803f0f821f443ea879106da0da40338a3b148628d418981dd01121c5439189d5082e27ec2e089770516020419f4089807600fc3e88067146a1bd41b6836b011226fc11986df0d75022601d803f0fa2019c51a86f500861f5451d87c114861e441b6836b047602244ea82350e921d4435d86db145a0174550899081130c4c1b6836911a61c6c040c84921264adc3bb8c4f134d019e021803b007e1f043ea879106da0da40338a33147e07741898581010226f48fa88db11ba239c8498823209a0224045823504de274c2bf871b2551022e01f803b0faa26f437a804306da0dac35d86db14563f144c74089808600ec01f87d50f221c8c46989d2810300fc01d87d50f8207742c08043147e0c4c37a828f0f220db41b582330dbe1aec3a3814d0dfa1b0c40e8a0880cf010c01d803f0f821e4403380810112022c04689c30626)) (q (ReplayFast.packedGroup 6 0x41626d8581020a04da0a5c049029635fc34080dd009d052e0248d0e828f4924084405d8752017209bcd171a0e343468a8d1d004a14fc1f483ab25de051208bc15d1a3904263408fcb207e4422082c3570d023332024c04902c9040637c8d1081df10c401180cc8093051c0248d0900ef436c1fc85eb0252053c8db804d0c9a03dc03b404980920dec08040e98bd6103c077808a81c7145433c841a809301248d78049201a0562024c15f02a601240af8f7f1a09012633e81570091017e1f5837510b23fdc0328e051b2a0fec6f740498bd6057c33e858d0296341c0248f25264a007c62a91a700be340c07c815480bf19f479293250bd6052c62a91a7253a344c31680e90406081c1a58581022e123c680810921c230740b38507024a04dc07183811a21012602481050bd6057c33e858d029618b41d18d0701d2344c2f5867d0296342c62a81ff22623f2c1149325001205ec15482b7066a0d5c68e873b02d23404870805e82d308f48d080ed108a0b9a024c10502be16340244105820a057e0af816586f6013a029c0ed00a5057e33e814702bd045e1f58399022d058610988cf21d23f64877415f82ae34220acd1331a1101261bd804882af436c0a7415580c6128c85c4153a52e482a0a7c3f9016203dc02640b187f202c20a6cf5b0293462432b410586f60522024c49901f617bc03183f50d0217ac0ff91c5236e2b4c533854d0a8e05ec15b81050dea01248d8827e8297104c87d91b282931a040ff80af1f963f6488481bb232e3cdc0248224828f17ac874800f21b103d60559085231d017e02f80f523a1028e84280a280ef01dc0454131a5fe04ae35784a50d52156a044c4310111049e1a5817703fa0ac47bc8f6303c6073c1ef919481c734540718dcc82470fac28584b08243456468e411f891e4d9a08dcdbb017234c208ac3e9230d04160ff8fcb014221a2080c68103fe44c47e582290a660d141ab8ffd0cb6103c394878a81ff344490d8dc081d334342c68c71236636a2071c58d18f646cc6e840db8d0a036a06ed31726c207f4007822900aa01441a592f7025e474a046c08d2389036e104806d2365033e71f842b1c81030e2f1808a81830aa411e82e8817f03dc8b64075884e01d205dc5f703fe432205ac3fb264e420a058c5f10252228a057c1ff1f963f6432d40ad80c63b5a055c40f093a17d4045408d8bf20232054c2b3219d02960f586128143103c04880a080cf0fe40338e5281470fe499140a1881e43ec7f7808a8017002c8bc409f801602a204ec00b1989026e00592448133002c6564097801610e2049c00b21e502460059276811f002c8e7408d80163fca045c00b07cd0186215845500c102268668370810f0fdc8058f2d2416013400481050be23e52040c73d03d63b6420c85b080ef1cac0f34065891a142c25a406187d6018202ec42b0a260332029c48d0a162102027c04f1aa234147bf85de809f013c02980651c220fb41d18e15004201741fb90071e5a402c6f08e131c1e08f40f58541031615240e181c51c4645cc70f405d9c2a38441fe83a31c36017403b8e0f25b2214c42f92e50ac20fb4898800900960f4c9178ffd1c3e1a1c948881e80ef44cc708405d9c464de470f85e50cd6386c70883a306ce01dc70792d9271a214c0f5805d1c2501de01083ed22da00a40e8935721d608dc29b82f106ea384c42d873d184901967df804f0bfa01660168eee809f002c02983a318ba013c02c8d511a0a35846af8c5f0bbe1854209912b04121a042f585612082015c90992e50666218442a82051a9e20ec03291a31aa901660278053005e01647088e211c3e40349058e0f001238541f488eb00fd01667df80591df6084c09491b680b33efc02780531dfa01bc77c866f0b563bba027cc5d009e35446828c5f10ca177a027c04f00a601647088e212416002403b807fa262388a03bce11241600241fc804d0d1601dc79681050be2228a03bd20b004e37841fc804d01ca3854646801f0746317470d905b086238942f680771c3a123428580cc80ef0e8c1fe8e152416009c6f08e1b2342214c42f928d0892001c24d837680b3013c00f8053074602047df8c5d195e3bec02c80771ddd016600585eb07f23fc433e8413195a016425e856b0a36469496f8a7280ef002c1fc8ff109163bd403b824f00fd020602780531f7e3bec1d18eef0102020c77b811910da401c747823d07f23bf40bf804b009a002408285f1269a47fc0f386270c521a948cd86890b8a0964042c0730ee62eca041c00b26dd02061fc801f07463bd403b824f1dee123403fc04b009a009c07288411d1d01de9058005004e47f49889352809f013c6828e0f201a3882027c581009e35446a78d610bbe094c2b7404f98ba01bc02780671dd64034785406f9df64034771406d8dea3c72033d0cb000a104c342886500960f6487d405d9c36455c02e406587d6356a02ed21f0971016600585eb08260fd453791ac80a7355c7788fbf1c2d013e7df8570809306d42da90408087002c45f40418d0e196c1b1840b0a6500fe0748076807b3d340168e4280770ea420d4019801647c4656903e802f0a5c0ca9300802b0acc07c930f03d1004697f86891d5d002e01f803b008600f4005843524a241e402e809d035d002e03680190086013c25d844f00a6002c20f879f00b2) (ReplayFast.packedGroup 6 0xee1ff8511009e006c01d8ef280cf013c00d83ad02d5006e20680350ee60ffc288887100ce191443781ef0ac2404c27583948017002c00d815701ba3612037d3251eb9019e20680350ce21444203877310f221c432288cb10de15848a18395079e0452031c3990379007e95991a88037006c03186710a22101c3b9800b0f2200e400f806f07d20eb40b5887310f2215446583750a6e019c60b83bd006a103432280550ac207bc1ca864308920f3c845406f80de055c6be401b803601bc0ab8d6680cf1e3483692b30272019c02b401b80c619c40058791007240340378d7d07d200841d6816b10e621547a783750a6e006c6c183f501121c94836862081131b343388d7d07d205ac43c88cb18ce318c3b98c17077a36041e28035081a10a42c080550bce3daa00dc671080e006a012c02518660cd483682650145018e01c806300df0374005406382ae362a012cc33189a2f7a00dc03f1b01002e0ab801b0016343468a80391a3619c401283e907ea0eb42fd816a80171e442c6800b1a0d006e6868d130f2216340058d0700722e440128d1b0ce2005e01f8d108017403468480170112002c00d810b0ec605dc2f8902703f207ec920934d18aa02b200dc0170112002c3b181770be2409c0fd9241238a4d3400d806f01f643ac0318c55039102262a781d116ae1c2497981308017002c00b80971a3a00ac044834b01950226123907d0072022204bc00b002e025c1a590691612067204bcd1d002e00e4116903d011341b4044400b802e006c2a9817725f2409c0fd87230ed20d2c79f82f500164c22044c11d0a46025a00bcc1f201a347400b80890c4600e42a98707189a343c12983bb0cf20e846098c170f263052044d00d1a12029c01c82292566054200bd00d25ee005c1e2838e802f188c2a592f7002e052c01c808920120d1404f40899a12188c2a592f70072005c1a88345006e0f141c9927d044d005e00b86f10de6051a033c3d3270d005e68486230aa6152c97b814b007208b40e79091002e027c13a8067011240d411440679b36019c1948228829745f46848623007245f42a9834b25ae1e340a5909102a3022468e414b869619420a3c0891911027e0c781cf1f9207240cb809f150d04c6861819d00564162071c3eb01c500ee1f4803a80c3101431f403f87520182011c023007d04261f4810881e7011407940a79ffe029a08fc3f3023d044e1f984b682130ec440f41058cd623a2079c36501e5040e01c91be81eb00a443b40e987da3b3a06cc3f70c21002e005815081974be45868b7881573d242868f4c814f411c5ac819c80ef142c6e940398072403403b8039235e3422051ca6b014630d43da8be281471ebc3d687a717c1026604c8bb51799026604c82d705962ee204ccba5058a2ea204bcbe5189630bc3cf8bde80cf019c053815b17560b1c5dd408b95ba2a6416d8ad081132fa41c28be701961e9c5f74077a26600e2037c553032a41641164067866a2e9c0534049800a482a01cc039012e0124918804e8093025c01c8119012e00e42f592f107f2476424b83f923fd00e604b80490142025c0248e570bfa32041fc91d9007203d4055403980ce00e474d809700920edc03b85fd21b601ba03bc3f923b2122c08985fd1902436c8c98a670132022c29b872f000a42cc072808880cf025c02490db0bfa320403380e88093012401c8077012e38ac2fe8c8100ce3c4a03bc0d9012e17f46408077014503a601c806e8147025c2fe8c810206028c0744103812e00e40818f17012e00e40818e27012e00e40818e9b076e17f478c806f0a1643f4274830082073a6c1db83f923b2122c2fe8c8100ce475c8c98a6701ca14dc098872f113e03dc044ce2f07d63b9c0448e8c8143436c027408b87f217ac207808b0d02299c3af80a10ae6330c52840398bfa320401c8103012e03d41fc85eb081e022c2458e570226436c8eb80e508a6042403380731dea3bbc0828e8e8213386c7128e151bc2041628a80ee81eb0fe42f5840f0116126c33e90fb01e9040e01c809721b6013c04b803923ae040c905800521b6395c1fc85eb0816476404c80ab0262189431486650e9a129421083950ac219248d48e3b11723be2055c40b0bd619f42b693888133102c72b8108807317f46408097009200e406c80ab00ef026403b40ab87f217ac00f8e6f1c7a39c48eb8681091a142c72e80e5075a225a04cc3f90bd6103c04580ab0d0243ec04c40e987f2476420585eb0ada0414539800f1fb2079a051c3f923b21284251840b0bd619f487d80a2813303a404c407780ee025a095c86d047a379206cc0d9012d0416205856d14e60e5439384f681331894830932c807300e404b80d900ef01dc708409181da03ba01cc0970bfa32048eb80e5081617ac34090fb07f2476499680910c4a1b6c3b480e900ce122c00f809901ee489409585cd0071026670a8e1b1c3a0eb410b406587d6019204bc14b012e041499a8d0909b6102c0a340978132041420580971a29026608291dd01323612082c1051a0e04140248d6d23ba359a0a7c125220504160828d13020a052c8ee8d82822b1124272410582964cd4684814b026e041468a8d050d0234341d681c5022a14fc42d87ed1a22160428983c5029e347433c9150829f1df428f835714ba2d1a082c14b1a0a041409bcccb1a2d))) (q (q (ReplayFast.packedGroup 6 0x49c8a24061820e3efc030410780c2000c73091371c2901860ac8060820b44cc6834061800616340308d0c81870f14083408d8d160232030cda11aaa36a40828da50cde045c6d383f50186368c1db8d9f078a043c1e383c9020e367403085650a1e1dc43208dab03de1a3429083571875041e7ae8c9b169609a413391bc8187104424980c3020d045e6d2866f07da17940838da3021f36943378d9f2626454c6ce4107981213646ce877100c104160aa8da91b4e19ac1f68d9f03fa454c9868d9d2626368a070c68b0a4229a41ab8eaa814710ec47040a19b824c4c6e8409998f64c4c63b40939b764c746a24085a2ca3462035c3570a421f9c3f5919b25420262031cd170cde346a005c665001619bc5c7400b8016376201acdcb0cde371a002cdbf0a1a373a001c003006a043c0028d7d00c6013c1c184e91d9a00e47a88f4d0002142c8dd88731126047c874809310d90016087803500060fac6be80631e8e3d4c1b383fd009e13a47668045091e001416e8f510bca01ac0828d5910c2231c2838f4d263e4c3409d844903de4d0427f4005809e13a41fc80a1201a43f44368f111d4608f40ab920b0be204a48c1934d000a18a40f386a50e5248ac97f85c5002209640428f4c806b000c087810700063d2428983b501c200e47a8810f1e9a00048dd887110de12341ff840d006a337c9028125078a028c2b69200820f302477740e18006043c08b8eef1e923d4c2748c091d9a3d34022801d1d46009c08390fd1ea2453443680eb01c1045e0018d7c821f000c71d40f99b16006c6c240f5894e063469240018cca19dc0004015825e0052078c72f266d0386285873d0cd6129c078893d126a250c3ea852281830fac75693211bb100560fe8014815f39b4681406f8d1601ba054c1fd261a3742052c85f0cae3702028c1fd26c2003c02840a387fe142c27340478e5e1cdc08b402f9c1600e470440079c4200e47114003815200bc0ad8fbf008e000c00380a31f5a399a051d00d1ccd000e023800708020fac2f2866b1bfe3934075873d000638a405288c11fee051c0874003912a402c0bb823707b20aa48c180030d4a22ec0bc80f4808f001c9a380f91bfd001e07b91d7243e399c07b80bf1c52393439e81eb014a2304421804d008e0f5c003802701c237a406080a31c9902a60178fbf1cd200bc7df80391cce00bc0ad80a91f7e0574342815f1cc6142c6658e5d02c237fc0b28e4d023e224442f87db015d0596086917482c303dc8ba40f981f237a20afc68502be37fc72f801d1bd2041c8ba415f9cbe00e425380f722b204cc8bd8e6b21ae37a422087370cee001c216914d1845057601c817f094e032429a913122ea07fc0bd810d25fa3934343873d03d61dac5c9415b805e3efc70a40a9815200ba07cc01d1cbd02a67df8e69226638a2017c02f02b603e4686401581520f9400a40f99aaa03e485e8da281f335546b583eb0a16454c6ce8367074605746d2815f10e621c484f81fd01f205546d340f9a2ae02946a08d8f01f2407a0afc3eb0a16100420d86650cd603746d3415d874e4874990415b9b5205667bf8d0c82ab1a2c06e402f805e34348a28d54805f05dc8998d0d1aaa36a48c6902322a63de46d38d411b3a07442f280451b4a0edc3378367005e15946ac8acb042a368a0a9c4011c91054669b8dc1241237420a5cdd31a7248246e141478a26397a09cd10f1ca101de28a807682630ea42158340823b0ffc68a4115879601ea087ce4d023e37fa07dc3ed07fa0e6497192d881cf0ea49b440d9891e37f2065c5e501e502ae0558e0a818b14ec2f28834815737d40118e58812f04cc07c816c81131434225839f0aae0d9c2468d591dd2218444e837f0c66139203ecdc71a96034c69940678a1612340484001800209c202cc091243e3662000c00100b23844000c03d00e60bac00080671e9602ac290810f1c7613a48038ecd1d4601f443680e7012e3cd457b40678196000401683ad018a009c0148e4100fa389c1fb886d03d615240338304800300047a48e3b09d23b3400e8f3d1d450006285848d094e0fb41ff8365005a00841d68e3f019e00047ad808900f6214c4368601263642d2065c3ed077a018c06580d91e923d1c7a580ab2626112c2908f3517f638ec8f5916e81b30fb401680c51c7a009c71f8de50a1a112c59340cb80c60fb40658f491e8e4c4c79a80971c75032e0168e3d005e0e2471f40c5a1aa3902031c063166d0226246873d011102b69048d80814f100c8fd8656814703b46f4409f806e0e4a04bc4e902c243a4049c00522990226215850900f501968dd910500c901f62908111069e1d6c60e81710fd60a9c0624067881601f4049401f824a0e02005c03b00160fd48f9928b0161002e005801f00723c247838f01080219c4010803f1e0900ee005801f1ab9009607291d6803f002c00f8089004a354401c8efd07ea1e44317803a804b025c7df800b0112009404b83e90072019c6b140978112007c1fa851100161e4401c862f1c461dcc7d7403b8a221dcc06c8c32804b02240058791007214a404b401f80161e4401c85270112009404b801f007200ec77e401f8a221e4402793730ee6007c61940978a221e447818d550ee60fe43178c32804b14443c88e230ee60092044c00b007219c40448efd0ce24dca044c6711c45) (ReplayFast.packedGroup 6 0x343c0138d0f26f2345c0e8802b021619ac2f28021075a0fa47b490c31a1614dc1ba8a5910b6140c30683bd0051009e3358d070aea03ec6888d0b0a2e4cfc68e870501461f9200ac10b0cd617942008021075a0fa400a80271a2e14ec7fd866710b6140c306872f078a00a41248d0a80531cbc39c82e51a3a0d5c0454027805600841d683e903a23444861853706ea215c43a80e9002f45ac68e40158216315428e866b0bca0eb41f48d070a823fd42ba885b1a16140c1a5933f0c1a05b405e89030e5e04f401b817b013a0c22003c0151f7e00540018017007200a473d862d000e00e401083ad07d205840178035004e37ca01ac62d005e123c01c93471b3203ac02e8e7480530eb41f4804d0052010470f86750a763fec42d88570a0621d48dd8e1d006a19d439b80e3079a1832020c029009a011c8998f3d02ca00e429a8021075a07fc89891751f96039407b8fd900be01049c240478052013489981650072032429a83ad007202ec9c2876b078a302a014c04d00ae01643428039075a0fa40b080290bfe45b40e8805b244a08b402393850ed6058c85b402982c201640b283ad00b637ac72780291c59016e02d911f1bce00746fe405b8a2600841f880d900b9016679e80579996013a026c3ad07d2386c8ba810d1ca244cc79e8ded1c5e15040f5823d226205cc0c440479dc202d46fb403581763892013cfb90a2a02d200bc01500060eb41f48017004e388c79e8df5006a0d2c841921f1c1500d61f480471d0a3cf46fa80ab1cb202fc71b802981da0202013c3ad006a009c0148de11c3a142c2468fb9012212e490f8e12805300d401383ad07d2015c02680bf0bfe45b402d80e50a1612340778df30052377a026c3ad009a01847408df30a16123402c4061a43e19ac1d680612342215c43a91bb1c6215d46ca40619bce15d46f1404d880201347408e05019637ba026c50b009a37cc7dc8e08809b10042f2866b237601bc43991411bbd009e1d68027268e482c79e8e211c3a384c335873d0aea019490a8e0e806b0eb41f48061006a0fe402680e500ae3784027905b086246842048e2510b21a347fb85f1011d00d60308401004200d4710866b007e386201ac3ad006a19ac03880bf0bfe00a46ef8dfd20b610c48d081131c1a14ec1ab91691c0d00a633585e5080200841d683e9008a123c07980c51bce00a46f8403587d237cc82d8e87016a0d5c28f80351c1101c603880f70266127c8b34071875a10042f2866b00de008401f8e0080df011424780f3106a15046f1406188020eb4013934724163cf47108e130bca19ac2ba8e0f22da03f425c8045091e20d40628537220e387a02dcd951bde008c7024047a3ae436c87e80f7015500d607b9226802f00540018e1b002e163473e80471cf200d473d8057a01a475c86d80f71f5900d601083ad07d200d47fd853b0cce0424717885b10a621642838895017e17fc8b685031fc21fd46f68e031ca203947a1805b05c20b3c09c807101a20d5c0a74047808e39ec8eb90db0d1603dc058404780420eb41f485e50cd600d471788950bfe3944014c1d10052430c87585370aa20dd482c885b22d2140c887860c806b19ac2f28c99075a0fa42a08ff5271a216c42b81eb0a0621d4728860d08364534086834b0e5e141c004804d02e24cbc60e82b107b20a6413f81f903c5005e2008e7c802b00547bf8d05002a000c6898017023a345401a8d0f029a344201ac0391a32142c0848136802f00e468c8d130c5a011c07f80391a3200841d6851308563d6c03d88570796123c43a8d0301d2048200ac0030b1a018400b8015006a358c6e580571ba201dc6e5806f00ae030a037c0571ba201bc03bcdb7029a370201ac035013e022402b8021075a0fa48a981fd01ba4c5c9b085f100a21a34009800f00120494097807700aa03041e9887310e2215442f837306ea468421385370c52497406b8095037201f204fc1550113454c02740359ab605546e3803522a646346d785ab1ae1015e09d8050802b37246b08ddb075a07f49868dcf0a1612340448d4d025e005402b8d9907ba02448d58d34811307f49868dcf22a636d42008045011236fa00bc0610006163468c85a71a26008404f8063002d027e6898d1b015210643388d051a3a0d5c6898c5500420eb41f48d1108563d6c4298859111e3fdc04f8d150a3e02bc6808441016a0de45f98d0308920ef42048f1a813f217c3458d0518aa195c0918d0f0e5e1944992822925ee188c0fd85cd25ce027a057c3570d1645ec28f8d03091e01ec066872f01ca03ac3f38c1d1a161e047e091e68153169c010801680c3000c2c68061015e02a402780f1190a041a078c04f00061634200866b01e2008401f8c77020d03c62c6804f18f2041a057d153000602a601085a71a36344c335801680c3000c1d68061015e013c0788d791b6e02a4052cff5014a214a078c021080219ac0788d71007e35ba078c66b0bca0eb41f48365271a3fd40f5885310ae21d4200841b03fa4c3407891bb217503c66e28d93096600546a340af86ca344c6838d051a36343c9c692d90cd603ec0f588530a16342c8ab80af1a2901868a98003075a0fa41b28d071a0a346c689938d0a823fd42f2866b03d6216c4298d0b0a06455c1a5860d01e2340a001c06100063d2c08791371ddd043e0308d7c820f)) (q (ReplayFast.packedGroup 6 0x26a004c007226e0002003c007000a000c1d683e91a1206cc6c280390012002c039816b10e203e442f8d7f0cae3602005c005000606cc00083f518d235442c687570a42002c6b3800d09aa0f9424b8495220218a2006c0050016359c0038d850002354400181b307ea14843ab92ed1a7a124401083ad07d203940858d250be24bac97c868902060aa429b92f52245002e0028009000e3614001817f001602b4692400b800200146a88521000606cc0038d8518d20eb42c6810b14d236041e280df03b214345a34009800a000c0d980391b1600041fa86650ce201cc3ab92ea800f00040028003000e3844041802c800f000489b8001000a000c6848083036500060028003075a001c0008e111dea013c0168cdf07f2049400484b9028247e41278ef71d1e123401280ee8013034c9068e8e8003001c0028003075a0fa400080091ede390401684e921fa436c806803907f23a9c4368f171eea002c11e8f5910ba17c40ab81291ee247fc344934d03ce1a9439480730c5209643b985c51765002e86d840d0136337a004c001000e00140018e41001600b2000c007000a000c01083ad001200340168271007a00048dd887310aa46847fa8de5112a389a006c3f921b6405c436800d09d2390c0338de4801b21b40068e8900a63b4a006c86d201a0fe41f4802301d63aa42f880b1025247fc332934d00ca18a439d801100e50026003800500060024138802d0042033c71f8f4f0a2621647fb800d001e01cc8ac8dfb003a047c6f281d310d9003e7a7885710ea144c01083ad01d21cdc08a400d805a0c140a9866b007d002600390db07f2405c8068009001701249154009800a21b400183ad07d2389c0958de51c7e03b40144007800a3544002800700e6000c1d68d831b023d6c42b88751d5a34246c580390059001e0028d83000e36146c0848d0a1600146348d09000600841d6858d085601740a6807b01ca35fc3978cdf235204bc09a820b041e0f4407a90c1048a0c22003c00518d234242c684110276147c0a18c091c6600cc860816d1b06000c6c083bd0af204c2002c0151f7e005400380030b1a00140418039001a013c1f48155002e002c00480a11b6d0026041800d009e05541df83e90072055400b80dd001607f48c685f103ca2b3c0f1931700a215f4009800f001205f400c832b00aa006c01083ad07d20d940a5804323d6046c858816b0ee60d444398871173e30445ff822310aa18ec15283730126119460c401b87ba042c3ae8043041a438488940178d1a0372006c083075a003401c83e9002e002c0138d5d1ac635946af801b0289005e1fa80390d1a1d5c8d482010ad2466409f8620801b1034994808c800b005400380030b1a005c8a9800d003e36d469a8dcf00420eb41f48dbf000a00ba00fc00d22a6013c00f802b1efe0102015cdcd1b624de47bf8dd0803f3eac06d801f075a214401083e9005634dc0a88db71b821064017c42f23d100ae1d683e90bca19ac017804300d22314283852103de106c44d814a803f036c015400da2a6013c1f48365001a23446e78db51a9a00c46df80050922007c862403191a2373c6da8d4d1bb601142488dbf0aae029a006d153009e042c1f48035006e00ec0208209219644ac938800d006203540368665008501061f480411bae36dc6e086752625010633580411b5a4de46de404187fe0fa428693130081010e04c8c74807737346d88c7b26f23744865912b24e2003401880d4806f234401083ad07d2193c1ba885310be00dc1ff802f1efe00ea020c1091b6500ee6db865726e100de1f483ad00420dd4429885f10b61fb46b98dcd1b6236ec0e2867507fa4a342d6846b01f500d606d8fab10a223441d6802b005e36dc0528d78805f0eb41f4866b005e35149898d42805f19ac2f283e906ca0114248931d22e2214c2868ff51add00ae6b98dd11b7636c4335857501f6365428b81fd21be374a013d1dd0185005e00a90bd011100560038015010e0054003800307ee402c89b8e2107ee383c796804b1c2600242ba807e802b005400380030b1a341468a80171a3200e40138d1700c6344401c8d1b00420eb41f4850d14ca482443988791a022154450810b06ea14dc52786191a3a1cbc37c87730f75009e01c8d150d1600ec68e80e10eae344408893190a1a01ac68540179a2a047400b8d170212143468840179a2a0eb400b8d1b1a2244cc6658d071a1e05247fa40179a2a344433585e518aa0eb41f48365262648245328d0f1a0221cc438885509663fd468180c71a0d005600a80070006341468c80391a3600841d683e9002e345c8b28d0f074e2184431885510ea0dcc213869d1a3a1ffc68840179a321a2c042851d0072346c24983bd1a22005c0218d1c802f19c40734015802a000c68d80172266345c7fd885b0fda14ec33a83ad1a0e07142d680bb0202347200bcd1b081e04141d68ff510a6217c665922f0fb6343a00acd050006001c2c6851d004e0054680866b0bca00841d683e9002e345c29d8ffb0056216c42c8d0b0a061fd4088834b025a183404b80b30e5e298418485e9047601d2015cd010bca008429d8ffb0cce216c281860d05ca0b846888029885e02dc03c40179a2202e400b40278cd617941d683e91a0e15047fa857510b6342c2818111069604b4306872f0c1e134a00ac51d002a) (ReplayFast.packedGroup 0 0x180050002001c0048e11009e00b42068cdf0232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31247 : (runProg 6 (evenMask 217) (s31247,get4 s31247 0) p31247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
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
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h40 h68 h85 h86 h98 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u40 (R u8 (R u4 Z360 4) 8) 40)
  have u6 := (R u40 (R u8 (R u4 Z366 4) 8) 40)
  have u16 := (R u40 (R u8 (R u4 Z371 4) 8) 40)
  have u24 := (R u40 (R u8 (R u4 Z372 4) 8) 40)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31247 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1180,Z4592,Z1180,Z1180⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5770,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2755,(R (R Z7061 u7 7) u108 108),Z2755,Z2755⟩⟩,⟨⟨Z498,Z3713,Z498,Z498⟩,⟨Z1394,Z5079,Z1394,Z1394⟩,⟨Z2240,(R Z6090 u6 6),Z2240,Z2240⟩,⟨Z2889,(R Z7164 u7 7),Z2889,Z2889⟩⟩,⟨⟨Z704,Z3886,Z704,Z704⟩,⟨(R Z1548 u86 86),Z5180,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2432,(R (R Z6884 u6 6) u7 7),Z2432,Z2432⟩,⟨Z3076,(R (R Z7448 u16 16) u98 98),Z3076,Z3076⟩⟩,⟨⟨Z894,(R Z4328 u86 86),Z894,Z894⟩,⟨Z1787,(R Z5462 u86 86),Z1787,Z1787⟩,⟨Z2647,(R (R (R Z6975 u6 6) u24 24) u108 108),Z2647,Z2647⟩,⟨Z3247,(R Z7687 u24 24),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3563,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1245,Z4660,Z1245,Z1245⟩,⟨(R u121 Z2102 121),Z5805,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2800,(R (R Z7079 u7 7) u16 16),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z544 91),Z3756,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),(R Z5097 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),Z6190,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2929 57),(R Z7227 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z722,Z4124,Z722,Z722⟩,⟨(R u91 Z1580 91),(R Z5220 u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2477,(R (R Z6902 u6 6) u16 16),Z2477,Z2477⟩,⟨(R u121 Z3137 121),Z7518,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z933,Z4396,Z933,Z933⟩,⟨(R u40 Z1824 40),Z5574,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2663,(R (R Z6995 u6 6) u98 98),Z2663,Z2663⟩,⟨Z3272,(R Z7763 u98 98),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3596,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1330,Z4724,Z1330,Z1330⟩,⟨(R (R Z2165 u98 98) u108 108),Z5856,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2829,(R (R Z7112 u7 7) u24 24),Z2829,Z2829⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3814,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1502,Z5129,Z1502,Z1502⟩,⟨Z2365,Z6398,Z2365,Z2365⟩,⟨(R u57 Z2948 57),Z7280,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z765,Z4180,Z765,Z765⟩,⟨(R (R Z1632 u16 16) u24 24),Z5360,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2560,(R (R Z6922 u6 6) u98 98),Z2560,Z2560⟩,⟨Z3181,(R Z7640 u24 24),Z3181,Z3181⟩⟩,⟨⟨Z985,Z4464,Z985,Z985⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5674,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2683,(R (R Z7020 u6 6) u108 108),Z2683,Z2683⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3644,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1377 27),Z5033,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2224,(R Z6046 u6 6),Z2224,Z2224⟩,⟨Z2857,(R (R Z7131 u7 7) u98 98),Z2857,Z2857⟩⟩,⟨⟨(R Z669 u69 69),Z3861,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1518,Z5158,Z1518,Z1518⟩,⟨Z2392,Z6526,Z2392,Z2392⟩,⟨(R u121 Z2980 121),(R Z7382 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z816,(R Z4256 u86 86),Z816,Z816⟩,⟨Z1657,Z5404,Z1657,Z1657⟩,⟨Z2594,(R (R Z6943 u6 6) u16 16),Z2594,Z2594⟩,⟨Z3203,(R Z7658 u24 24),Z3203,Z3203⟩⟩,⟨⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4528,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1898 101),Z5735,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2699,(R (R Z7038 u7 7) u16 16),Z2699,Z2699⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1184,Z4608,Z1184,Z1184⟩,⟨(R u101 Z1995 101),Z5776,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2768,(R Z7065 u7 7),Z2768,Z2768⟩⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,⟨(R u27 Z1398 27),Z5084,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2245,(R Z6100 u6 6),Z2245,Z2245⟩,⟨Z2896,(R Z7176 u24 24),Z2896,Z2896⟩⟩,⟨⟨Z709,Z4072,Z709,Z709⟩,⟨(R Z1552 u86 86),Z5185,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2436,(R (R (R Z6889 u6 6) u7 7) u24 24),Z2436,Z2436⟩,⟨Z3096,(R Z7481 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z908,(R Z4344 u86 86),Z908,Z908⟩,⟨Z1800,(R Z5481 u86 86),Z1800,Z1800⟩,⟨Z2651,(R (R Z6979 u6 6) u24 24),Z2651,Z2651⟩,⟨Z3259,(R Z7693 u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1251 u72 72) u86 86),Z4676,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2119,Z5829,Z2119,Z2119⟩,⟨(R Z2804 u86 86),(R (R Z7085 u7 7) u98 98),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u91 Z554 91),Z3775,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R Z5101 u86 86),Z1447,Z1447⟩,⟨Z2341,(R Z6254 u98 98),Z2341,Z2341⟩,⟨(R u121 Z2933 121),(R Z7233 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4140,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1590 91),Z5282,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6907 u6 6) u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u121 Z3144 121),Z7537,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z941 27),Z4416,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u40 Z1829 40),Z5601,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2667,(R (R Z6999 u6 6) u98 98),Z2667,Z2667⟩,⟨Z3276,(R Z7780 u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3614,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1350,(R Z4956 u86 86),Z1350,Z1350⟩,⟨Z2170,Z5863,Z2170,Z2170⟩,⟨Z2839,(R (R Z7116 u7 7) u24 24),Z2839,Z2839⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3823,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1506,Z5134,Z1506,Z1506⟩,⟨Z2369,(R (R Z6456 u24 24) u98 98),Z2369,Z2369⟩,⟨(R u57 Z2952 57),Z7316,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z772,(R Z4196 u86 86),Z772,Z772⟩,⟨Z1642,Z5376,Z1642,Z1642⟩,⟨Z2571,(R Z6927 u6 6),Z2571,Z2571⟩,⟨Z3188,(R (R (R Z7645 u24 24) u98 98) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z1016,Z4480,Z1016,Z1016⟩,⟨(R u37 Z1876 37),Z5678,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2687,(R Z7024 u6 6),Z2687,Z2687⟩,Z3298⟩⟩,⟨⟨⟨Z471,Z3661,Z471,Z471⟩,⟨(R u91 Z1381 91),(R Z5058 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2228,(R (R Z6056 u6 6) u24 24),Z2228,Z2228⟩,⟨Z2861,(R (R Z7135 u7 7) u98 98),Z2861,Z2861⟩⟩,⟨⟨Z678,Z3866,Z678,Z678⟩,⟨Z1525,Z5163,Z1525,Z1525⟩,⟨Z2406,(R (R Z6542 u98 98) u108 108),Z2406,Z2406⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7407 u16 16),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4276,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5408,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2618,(R Z6948 u6 6),Z2618,Z2618⟩,⟨Z3207,(R (R Z7670 u24 24) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z4544,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u40 (R u37 Z1906 37) 40),Z5748,(R u40 (R u37 Z1906 37) 40),(R u40 (R u37 Z1906 37) 40)⟩,⟨(R u37 Z2714 37),(R (R Z7043 u7 7) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1189 85),Z4624,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1999 101),Z5782,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2776,(R (R (R Z7070 u7 7) u16 16) u24 24),Z2776,Z2776⟩⟩,⟨⟨Z508,Z3742,Z508,Z508⟩,⟨(R u27 Z1403 27),(R Z5088 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),(R (R Z6122 u7 7) u24 24),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2906 u104 104),(R (R Z7192 u16 16) u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z713,Z4088,Z713,Z713⟩,⟨(R u27 Z1559 27),Z5189,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u40 Z2443 40),(R (R (R Z6894 u6 6) u7 7) u108 108),(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨(R Z3102 u108 108),(R (R Z7502 u24 24) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z918,(R Z4360 u86 86),Z918,Z918⟩,⟨Z1813,(R Z5496 u86 86),Z1813,Z1813⟩,⟨Z2655,(R (R Z6985 u6 6) u108 108),Z2655,Z2655⟩,⟨Z3264,(R (R Z7734 u98 98) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4692,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2135,Z5848,Z2135,Z2135⟩,⟨Z2808,(R Z7090 u7 7),Z2808,Z2808⟩⟩,⟨⟨Z560,Z3784,Z560,Z560⟩,⟨(R u85 Z1475 85),Z5112,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2350,(R (R Z6324 u16 16) u108 108),Z2350,Z2350⟩,⟨(R u121 Z2940 121),(R Z7238 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z753,Z4156,Z753,Z753⟩,⟨(R u91 Z1597 91),(R Z5322 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2525 121),(R Z6912 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3160,Z7561,Z3160,Z3160⟩⟩,⟨⟨(R u91 Z967 91),Z4432,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u4 Z1834 4),Z5611,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2675,(R Z7004 u6 6),Z2675,Z2675⟩,⟨Z3280,(R Z7818 u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3620,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1354,Z5013,Z1354,Z1354⟩,⟨Z2195,Z5872,Z2195,Z2195⟩,⟨Z2847,(R Z7122 u7 7),Z2847,Z2847⟩⟩,⟨⟨Z639,Z3833,Z639,Z639⟩,⟨Z1510,Z5138,Z1510,Z1510⟩,⟨Z2377,(R Z6472 u24 24),Z2377,Z2377⟩,⟨(R u57 Z2956 57),(R Z7337 u24 24),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z776,Z4216,Z776,Z776⟩,⟨Z1649,Z5382,Z1649,Z1649⟩,⟨Z2582,(R (R (R Z6934 u6 6) u16 16) u24 24),Z2582,Z2582⟩,⟨Z3195,(R (R Z7649 u24 24) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z1028,Z4496,Z1028,Z1028⟩,⟨(R u37 Z1888 37),Z5695,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2691,(R Z7029 u6 6),Z2691,Z2691⟩,Z3302⟩⟩,⟨⟨⟨Z480,Z3689,Z480,Z480⟩,⟨(R u91 Z1385 91),Z5066,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2232,(R (R Z6064 u6 6) u98 98),Z2232,Z2232⟩,⟨(R u40 Z2867 40),(R Z7140 u7 7),(R u40 Z2867 40),(R u40 Z2867 40)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z3875,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1532,Z5169,Z1532,Z1532⟩,⟨Z2415,(R Z6556 u98 98),Z2415,Z2415⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7425 u16 16) u24 24),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4292,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1733,Z5412,Z1733,Z1733⟩,⟨Z2630,(R Z6953 u6 6),Z2630,Z2630⟩,⟨Z3211,(R Z7674 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z1169 u7 7) u21 21) u24 24),Z4560,(R (R (R Z1169 u7 7) u21 21) u24 24),(R (R (R Z1169 u7 7) u21 21) u24 24)⟩,⟨(R u37 Z1911 37),Z5752,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7049 u7 7),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3538,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1199,Z4644,Z1199,Z1199⟩,⟨(R u40 (R u8 Z2031 8) 40),Z5787,(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩,⟨Z2781,(R (R (R Z7075 u7 7) u16 16) u108 108),Z2781,Z2781⟩⟩,⟨⟨Z512,Z3749,Z512,Z512⟩,⟨(R u91 Z1423 91),(R Z5092 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2311 101),(R Z6148 u7 7),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z2911 u104 104),Z7209,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z717,Z4108,Z717,Z717⟩,⟨(R u27 Z1566 27),Z5199,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2458 u16 16),(R (R Z6898 u6 6) u7 7),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨(R u57 Z3112 57),(R Z7507 u24 24),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z929,Z4380,Z929,Z929⟩,⟨(R u40 Z1819 40),(R Z5503 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2659,(R Z6989 u6 6),Z2659,Z2659⟩,⟨Z3268,(R (R Z7748 u98 98) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4708,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2143,Z5852,Z2143,Z2143⟩,⟨Z2817,(R (R Z7107 u7 7) u24 24),Z2817,Z2817⟩⟩,⟨⟨(R Z588 u16 16),Z3799,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u85 Z1493 85),Z5116,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2355,(R Z6364 u98 98),Z2355,Z2355⟩,⟨(R u121 Z2944 121),(R Z7252 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,Z4168,Z758,Z758⟩,⟨(R Z1628 u24 24),Z5354,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2548,(R Z6916 u6 6),Z2548,Z2548⟩,⟨Z3173,(R (R Z7636 u24 24) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z977 91),Z4448,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u4 Z1838 4),Z5656,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,(R (R Z7016 u6 6) u108 108),Z2679,Z2679⟩,⟨Z3284,Z7835,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3637,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1358,Z5021,Z1358,Z1358⟩,⟨(R Z2219 u108 108),(R Z6038 u6 6),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2853,(R Z7126 u7 7),Z2853,Z2853⟩⟩,⟨⟨Z660,Z3854,Z660,Z660⟩,⟨Z1514,Z5153,Z1514,Z1514⟩,⟨Z2381,(R Z6494 u98 98),Z2381,Z2381⟩,⟨(R u121 Z2976 121),(R Z7342 u24 24),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z809,Z4240,Z809,Z809⟩,⟨Z1653,Z5394,Z1653,Z1653⟩,⟨(R Z2590 u98 98),(R (R (R Z6939 u6 6) u16 16) u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3199,(R Z7654 u24 24),Z3199,Z3199⟩⟩,⟨⟨(R Z1038 u68 68),Z4512,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1892 101),Z5702,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2695,(R Z7033 u6 6),Z2695,Z2695⟩,Z3306⟩⟩,⟨⟨⟨Z485,Z3694,Z485,Z485⟩,⟨(R u91 Z1390 91),Z5072,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2236,(R Z6080 u6 6),Z2236,Z2236⟩,⟨(R u40 Z2876 40),(R Z7159 u7 7),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z700,Z3881,Z700,Z700⟩,⟨Z1539,Z5175,Z1539,Z1539⟩,⟨Z2427,(R Z6636 u108 108),Z2427,Z2427⟩,⟨Z3069,(R (R Z7430 u16 16) u24 24),Z3069,Z3069⟩⟩,⟨⟨(R u65 Z866 65),Z4308,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1737,(R Z5441 u86 86),Z1737,Z1737⟩,⟨Z2642,(R Z6957 u6 6),Z2642,Z2642⟩,⟨Z3234,(R Z7680 u24 24),Z3234,Z3234⟩⟩,⟨⟨(R u85 Z1175 85),Z4576,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1941 101),Z5760,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7053 u7 7) u16 16),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3460,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1181,Z4596,Z1181,Z1181⟩,⟨(R u37 Z1969 37),Z5771,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2758,(R Z7062 u7 7),Z2758,Z2758⟩⟩,⟨⟨Z499,Z3715,Z499,Z499⟩,⟨(R u27 Z1395 27),Z5081,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2241,(R Z6094 u6 6),Z2241,Z2241⟩,⟨Z2890,(R Z7167 u7 7),Z2890,Z2890⟩⟩,⟨⟨Z705,Z3891,Z705,Z705⟩,⟨Z1549,Z5181,Z1549,Z1549⟩,⟨Z2433,(R (R Z6885 u6 6) u7 7),Z2433,Z2433⟩,⟨Z3077,(R (R Z7451 u16 16) u98 98),Z3077,Z3077⟩⟩,⟨⟨Z896,(R Z4332 u86 86),Z896,Z896⟩,⟨Z1788,(R Z5464 u86 86),Z1788,Z1788⟩,⟨Z2648,(R (R Z6976 u6 6) u24 24),Z2648,Z2648⟩,⟨Z3251,(R Z7688 u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1248 u72 72) u86 86),Z4664,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u121 Z2106 121),Z5812,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2801 u86 86),(R (R Z7080 u7 7) u16 16),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u91 Z546 91),Z3760,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),(R Z5098 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2322 101),(R Z6194 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2930 121),(R (R Z7228 u24 24) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z723,Z4128,Z723,Z723⟩,⟨(R u91 Z1584 91),(R Z5221 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6903 u6 6),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u121 Z3138 121),(R Z7525 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z934 u86 86),Z4400,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5587,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨Z2664,(R (R Z6996 u6 6) u98 98),Z2664,Z2664⟩,⟨Z3273,(R Z7766 u98 98),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3602,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1331,Z4728,Z1331,Z1331⟩,⟨(R (R Z2167 u98 98) u108 108),Z5857,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2830,(R (R Z7113 u7 7) u24 24),Z2830,Z2830⟩⟩,⟨⟨(R Z614 u108 108),Z3816,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1503,Z5131,Z1503,Z1503⟩,⟨Z2366,(R Z6450 u24 24),Z2366,Z2366⟩,⟨(R u57 Z2949 57),(R (R Z7295 u16 16) u24 24),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z768,Z4183,Z768,Z768⟩,⟨Z1635,Z5361,Z1635,Z1635⟩,⟨Z2563,(R Z6923 u6 6),Z2563,Z2563⟩,⟨Z3183,(R Z7641 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z989,Z4468,Z989,Z989⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5675,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2684,(R (R Z7021 u6 6) u108 108),Z2684,Z2684⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3645,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),Z5039,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2225,(R (R Z6053 u6 6) u24 24),Z2225,Z2225⟩,⟨Z2858,(R (R Z7132 u7 7) u98 98),Z2858,Z2858⟩⟩,⟨⟨(R Z670 u69 69),Z3862,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1519,Z5159,Z1519,Z1519⟩,⟨Z2401,Z6528,Z2401,Z2401⟩,⟨(R u121 Z2981 121),(R (R Z7399 u16 16) u24 24),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z819,Z4264,Z819,Z819⟩,⟨Z1658,Z5405,Z1658,Z1658⟩,⟨Z2598,(R (R Z6944 u6 6) u16 16),Z2598,Z2598⟩,⟨Z3204,(R Z7659 u24 24),Z3204,Z3204⟩⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z4532,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u101 Z1899 101),Z5736,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2700,(R Z7039 u7 7),Z2700,Z2700⟩,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1186 85),Z4612,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1996 101),Z5777,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2771,(R Z7066 u7 7),Z2771,Z2771⟩⟩,⟨⟨Z505,Z3724,Z505,Z505⟩,⟨(R u27 Z1399 27),Z5085,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2276,(R (R Z6110 u7 7) u16 16),Z2276,Z2276⟩,⟨Z2898,Z7182,Z2898,Z2898⟩⟩,⟨⟨Z710,Z4076,Z710,Z710⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨(R u40 Z2437 40),(R (R Z6890 u6 6) u7 7),(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨(R Z3099 u108 108),(R Z7486 u16 16),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z909,(R Z4348 u86 86),Z909,Z909⟩,⟨Z1801,(R Z5487 u86 86),Z1801,Z1801⟩,⟨Z2652,(R (R Z6980 u6 6) u24 24),Z2652,Z2652⟩,⟨Z3260,(R Z7695 u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1252 u72 72),Z4680,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2128,Z5841,Z2128,Z2128⟩,⟨(R Z2805 u86 86),(R Z7086 u7 7),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u91 Z555 91),Z3776,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1469 u21 21),Z5103,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2342,(R Z6296 u16 16),Z2342,Z2342⟩,⟨(R u121 Z2934 121),(R Z7235 u24 24),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4144,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u91 Z1591 91),Z5296,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6908 u6 6),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u121 Z3150 121),(R Z7550 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4420,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u40 Z1830 40),Z5606,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2670,(R (R Z7000 u6 6) u98 98),Z2670,Z2670⟩,⟨Z3277,Z7785,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z3615,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1351,Z4981,Z1351,Z1351⟩,⟨Z2175,Z5869,Z2175,Z2175⟩,⟨Z2841,(R (R Z7117 u7 7) u24 24),Z2841,Z2841⟩⟩,⟨⟨Z618,Z3824,Z618,Z618⟩,⟨Z1507,Z5135,Z1507,Z1507⟩,⟨Z2371,(R (R Z6466 u24 24) u108 108),Z2371,Z2371⟩,⟨(R u57 Z2953 57),(R Z7332 u24 24),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z773,Z4204,Z773,Z773⟩,⟨Z1646,Z5377,Z1646,Z1646⟩,⟨Z2574,(R Z6928 u6 6),Z2574,Z2574⟩,⟨Z3192,(R (R Z7646 u24 24) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z1019,Z4484,Z1019,Z1019⟩,⟨(R u37 Z1879 37),Z5679,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2688,(R Z7025 u6 6),Z2688,Z2688⟩,Z3299⟩⟩,⟨⟨⟨Z472,Z3663,Z472,Z472⟩,⟨(R u91 Z1382 91),Z5061,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2229,(R Z6058 u6 6),Z2229,Z2229⟩,⟨(R u40 Z2862 40),(R (R Z7136 u7 7) u98 98),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z681,Z3868,Z681,Z681⟩,⟨Z1527,Z5164,Z1527,Z1527⟩,⟨Z2407,(R (R Z6544 u98 98) u108 108),Z2407,Z2407⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7409 u16 16),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z826,Z4280,Z826,Z826⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5409,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2621,(R (R Z6949 u6 6) u98 98),Z2621,Z2621⟩,⟨Z3208,(R (R Z7671 u24 24) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z1113,Z4548,Z1113,Z1113⟩,⟨(R u40 (R u37 Z1907 37) 40),Z5749,(R u40 (R u37 Z1907 37) 40),(R u40 (R u37 Z1907 37) 40)⟩,⟨(R u101 Z2729 101),(R (R Z7046 u7 7) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1190 85),Z4628,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2000 101),Z5783,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2777,(R (R Z7071 u7 7) u16 16),Z2777,Z2777⟩⟩,⟨⟨Z509,Z3743,Z509,Z509⟩,⟨(R u27 Z1404 27),(R Z5089 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2304 101),(R (R Z6124 u7 7) u24 24),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2908 u104 104),(R Z7203 u24 24),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z714,Z4092,Z714,Z714⟩,⟨(R u27 Z1560 27),Z5190,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u40 Z2446 40),(R (R Z6895 u6 6) u7 7),(R u40 Z2446 40),(R u40 Z2446 40)⟩,⟨(R Z3103 u108 108),(R Z7503 u24 24),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z923,(R Z4364 u86 86),Z923,Z923⟩,⟨Z1814,(R Z5497 u86 86),Z1814,Z1814⟩,⟨Z2656,(R Z6986 u6 6),Z2656,Z2656⟩,⟨Z3265,(R Z7735 u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4696,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2138,Z5849,Z2138,Z2138⟩,⟨Z2811,(R Z7091 u7 7),Z2811,Z2811⟩⟩,⟨⟨Z565,Z3786,Z565,Z565⟩,⟨(R u85 Z1481 85),Z5113,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2351,(R Z6332 u16 16),Z2351,Z2351⟩,⟨(R u121 Z2941 121),(R Z7248 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z754,Z4160,Z754,Z754⟩,⟨(R u91 Z1598 91),(R Z5323 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2529 121),(R Z6913 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3169,Z7562,Z3169,Z3169⟩⟩,⟨⟨(R u91 Z970 91),Z4436,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u40 Z1835 40),Z5616,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2676,(R Z7005 u6 6),Z2676,Z2676⟩,⟨Z3281,(R Z7822 u108 108),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3632,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1355,Z5014,Z1355,Z1355⟩,⟨Z2207,(R (R Z6030 u6 6) u7 7),Z2207,Z2207⟩,⟨Z2849,(R Z7123 u7 7),Z2849,Z2849⟩⟩,⟨⟨Z640,Z3835,Z640,Z640⟩,⟨Z1511,Z5150,Z1511,Z1511⟩,⟨Z2378,(R Z6480 u24 24),Z2378,Z2378⟩,⟨(R u121 Z2973 121),(R Z7338 u24 24),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z804,Z4220,Z804,Z804⟩,⟨Z1650,Z5383,Z1650,Z1650⟩,⟨Z2585,(R (R Z6935 u6 6) u16 16),Z2585,Z2585⟩,⟨Z3196,(R (R Z7650 u24 24) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z1030,Z4500,Z1030,Z1030⟩,⟨(R u101 Z1889 101),Z5698,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2692,(R Z7030 u6 6),Z2692,Z2692⟩,Z3303⟩⟩,⟨⟨⟨Z481,Z3690,Z481,Z481⟩,⟨(R u91 Z1387 91),Z5069,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2233,(R Z6066 u6 6),Z2233,Z2233⟩,⟨Z2870,(R (R Z7152 u7 7) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),Z3876,(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1533,Z5171,Z1533,Z1533⟩,⟨Z2417,(R Z6558 u98 98),Z2417,Z2417⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7427 u16 16) u24 24) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z830,Z4296,Z830,Z830⟩,⟨Z1734,(R Z5431 u86 86),Z1734,Z1734⟩,⟨Z2632,(R Z6954 u6 6),Z2632,Z2632⟩,⟨Z3219,(R Z7675 u24 24),Z3219,Z3219⟩⟩,⟨⟨(R (R Z1170 u21 21) u24 24),Z4564,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u37 Z1913 37),Z5754,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2738 101),(R Z7050 u7 7),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨Z35,Z3539,Z35,Z35⟩,⟨Z1232,Z4648,Z1232,Z1232⟩,⟨(R u40 Z2032 40),Z5789,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2784,(R (R Z7076 u7 7) u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z518 27),Z3750,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),(R Z5093 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),(R Z6158 u7 7),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2915 57),Z7211,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z718,Z4112,Z718,Z718⟩,⟨(R u27 Z1570 27),Z5205,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2464,(R (R Z6899 u6 6) u7 7),Z2464,Z2464⟩,⟨(R u57 Z3118 57),(R Z7508 u24 24),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z930 u86 86),Z4384,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1821,(R Z5506 u86 86),Z1821,Z1821⟩,⟨Z2660,(R Z6991 u6 6),Z2660,Z2660⟩,⟨Z3269,(R (R Z7750 u98 98) u108 108),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3591,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1307,Z4712,Z1307,Z1307⟩,⟨Z2150,Z5853,Z2150,Z2150⟩,⟨Z2819,(R (R (R Z7108 u7 7) u24 24) u98 98),Z2819,Z2819⟩⟩,⟨⟨Z592,Z3810,Z592,Z592⟩,⟨Z1496,Z5117,Z1496,Z1496⟩,⟨Z2358,Z6366,Z2358,Z2358⟩,⟨(R u121 Z2945 121),Z7259,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z759,Z4172,Z759,Z759⟩,⟨(R Z1629 u16 16),Z5357,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2553,(R (R Z6917 u6 6) u16 16),Z2553,Z2553⟩,⟨Z3174,(R Z7637 u24 24),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z979 91),Z4452,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5661,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2680,(R (R Z7017 u6 6) u108 108),Z2680,Z2680⟩,⟨Z3285,Z7836,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3639,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1363 27),Z5022,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2220 u108 108),(R Z6040 u6 6),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2854,(R Z7127 u7 7),Z2854,Z2854⟩⟩,⟨⟨(R Z665 u69 69),Z3858,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1515,Z5154,Z1515,Z1515⟩,⟨Z2382,(R Z6495 u98 98),Z2382,Z2382⟩,⟨(R u121 Z2977 121),(R Z7343 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z810,Z4244,Z810,Z810⟩,⟨Z1654,Z5400,Z1654,Z1654⟩,⟨(R Z2591 u98 98),(R (R Z6940 u6 6) u16 16),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3200,(R Z7655 u24 24),Z3200,Z3200⟩⟩,⟨⟨(R Z1039 u68 68),Z4516,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1894 101),Z5708,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2696,(R Z7034 u6 6),Z2696,Z2696⟩,Z3308⟩⟩,⟨⟨⟨Z488,Z3707,Z488,Z488⟩,⟨(R u91 Z1391 91),(R Z5073 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2237,(R Z6084 u6 6),Z2237,Z2237⟩,⟨(R Z2881 u24 24),(R Z7160 u7 7),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z701,Z3882,Z701,Z701⟩,⟨Z1542,Z5176,Z1542,Z1542⟩,⟨Z2429,(R Z6640 u108 108),Z2429,Z2429⟩,⟨Z3073,(R (R Z7431 u16 16) u24 24),Z3073,Z3073⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4312,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1765,(R Z5443 u86 86),Z1765,Z1765⟩,⟨Z2644,(R (R Z6971 u6 6) u24 24),Z2644,Z2644⟩,⟨Z3236,(R Z7682 u24 24),Z3236,Z3236⟩⟩,⟨⟨(R u85 Z1176 85),Z4580,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1958,Z5761,Z1958,Z1958⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7056 u7 7) u24 24),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1182,Z4600,Z1182,Z1182⟩,⟨(R u37 Z1970 37),Z5774,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2764,(R Z7063 u7 7),Z2764,Z2764⟩⟩,⟨⟨Z500,Z3716,Z500,Z500⟩,⟨(R u27 Z1396 27),Z5082,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2242,(R Z6096 u6 6),Z2242,Z2242⟩,⟨Z2892,(R Z7170 u7 7),Z2892,Z2892⟩⟩,⟨⟨Z706,Z4052,Z706,Z706⟩,⟨(R Z1550 u86 86),Z5183,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2434,(R (R (R Z6886 u6 6) u7 7) u16 16),Z2434,Z2434⟩,⟨Z3089,(R (R Z7469 u16 16) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z898,(R Z4336 u86 86),Z898,Z898⟩,⟨Z1798,(R Z5466 u86 86),Z1798,Z1798⟩,⟨Z2649,(R (R Z6977 u6 6) u24 24),Z2649,Z2649⟩,⟨Z3257,(R (R Z7690 u98 98) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1249 u86 86),Z4668,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2112,Z5820,Z2112,Z2112⟩,⟨(R Z2802 u86 86),(R (R Z7081 u7 7) u16 16),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u91 Z548 91),Z3762,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),(R Z5099 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2325,(R Z6196 u98 98),Z2325,Z2325⟩,⟨(R u121 Z2931 121),(R (R Z7231 u24 24) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z724,(R Z4132 u86 86),Z724,Z724⟩,⟨(R u91 Z1585 91),Z5249,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6905 u6 6) u24 24),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u121 Z3142 121),(R Z7527 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z935 u86 86),Z4408,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u4 Z1827 4),Z5591,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,(R (R Z6997 u6 6) u98 98),Z2665,Z2665⟩,⟨Z3274,(R Z7776 u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3604,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1345,Z4732,Z1345,Z1345⟩,⟨(R Z2168 u98 98),Z5860,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2831,(R (R Z7114 u7 7) u24 24),Z2831,Z2831⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3818,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1504,Z5132,Z1504,Z1504⟩,⟨Z2367,(R Z6452 u24 24),Z2367,Z2367⟩,⟨(R u57 Z2950 57),(R Z7308 u24 24),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z770,Z4184,Z770,Z770⟩,⟨Z1640,Z5373,Z1640,Z1640⟩,⟨Z2565,(R (R Z6925 u6 6) u108 108),Z2565,Z2565⟩,⟨Z3186,(R Z7642 u24 24),Z3186,Z3186⟩⟩,⟨⟨(R u4 Z1005 4),Z4472,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5676,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2685,(R Z7022 u6 6),Z2685,Z2685⟩,Z3295⟩⟩,⟨⟨⟨Z455,Z3647,Z455,Z455⟩,⟨(R u91 Z1379 91),Z5044,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2226,(R (R Z6054 u6 6) u24 24),Z2226,Z2226⟩,⟨Z2859,(R (R Z7133 u7 7) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z671,Z3863,Z671,Z671⟩,⟨Z1520,Z5161,Z1520,Z1520⟩,⟨Z2403,(R Z6534 u98 98),Z2403,Z2403⟩,⟨(R u121 Z2982 121),(R Z7400 u16 16),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z822,Z4268,Z822,Z822⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5406,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2600,(R (R Z6945 u6 6) u16 16),Z2600,Z2600⟩,⟨Z3205,(R (R Z7667 u24 24) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4536,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1901 101),Z5737,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2703 37),(R (R Z7041 u7 7) u24 24),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1187 85),Z4616,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1997 101),Z5779,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2774,(R Z7067 u7 7),Z2774,Z2774⟩⟩,⟨⟨Z506,Z3726,Z506,Z506⟩,⟨(R u27 Z1400 27),Z5086,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2278 37),(R (R Z6112 u7 7) u16 16),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2900,(R Z7188 u16 16),Z2900,Z2900⟩⟩,⟨⟨Z711,Z4080,Z711,Z711⟩,⟨(R u27 Z1554 27),Z5187,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u40 Z2440 40),(R (R (R Z6891 u6 6) u7 7) u98 98),(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3100,(R Z7488 u16 16),Z3100,Z3100⟩⟩,⟨⟨Z911,(R Z4352 u86 86),Z911,Z911⟩,⟨Z1808,(R Z5493 u86 86),Z1808,Z1808⟩,⟨Z2653,(R (R Z6981 u6 6) u24 24),Z2653,Z2653⟩,⟨Z3262,(R Z7696 u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨(R (R Z1253 u72 72) u86 86),Z4684,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2130,Z5845,Z2130,Z2130⟩,⟨Z2806,(R (R Z7088 u7 7) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z557 91),Z3780,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1470,Z5106,Z1470,Z1470⟩,⟨Z2345,(R (R Z6302 u16 16) u24 24),Z2345,Z2345⟩,⟨(R u121 Z2935 121),(R Z7236 u24 24),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z751,Z4148,Z751,Z751⟩,⟨(R u91 Z1592 91),Z5310,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),(R (R Z6910 u6 6) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3155,Z7553,Z3155,Z3155⟩⟩,⟨⟨(R u27 Z954 27),Z4424,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u40 (R u4 Z1831 4) 40),Z5608,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨Z2673,(R (R Z7002 u6 6) u108 108),Z2673,Z2673⟩,⟨Z3278,Z7789,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z3616,(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨Z1352,Z5002,Z1352,Z1352⟩,⟨Z2193,Z5870,Z2193,Z2193⟩,⟨Z2842,(R (R Z7118 u7 7) u98 98),Z2842,Z2842⟩⟩,⟨⟨Z621,Z3829,Z621,Z621⟩,⟨Z1508,Z5136,Z1508,Z1508⟩,⟨Z2374,(R (R Z6468 u24 24) u108 108),Z2374,Z2374⟩,⟨(R u57 Z2954 57),(R (R Z7333 u24 24) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z774,Z4208,Z774,Z774⟩,⟨Z1647,Z5378,Z1647,Z1647⟩,⟨Z2578,(R Z6929 u6 6),Z2578,Z2578⟩,⟨Z3193,(R (R Z7647 u24 24) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z1022,Z4488,Z1022,Z1022⟩,⟨(R u37 Z1880 37),Z5691,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2689,(R Z7027 u6 6),Z2689,Z2689⟩,Z3300⟩⟩,⟨⟨⟨Z475,Z3665,Z475,Z475⟩,⟨(R u91 Z1383 91),Z5064,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2230,(R Z6060 u6 6),Z2230,Z2230⟩,⟨Z2864,(R (R Z7138 u7 7) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z690,Z3873,Z690,Z690⟩,⟨Z1529,Z5165,Z1529,Z1529⟩,⟨Z2409,(R Z6552 u98 98),Z2409,Z2409⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7423 u16 16) u24 24),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4284,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5410,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2626,(R Z6950 u6 6),Z2626,Z2626⟩,⟨Z3209,(R (R Z7672 u24 24) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R Z1121 u6 6) u24 24),Z4552,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨(R u40 (R u37 Z1908 37) 40),Z5750,(R u40 (R u37 Z1908 37) 40),(R u40 (R u37 Z1908 37) 40)⟩,⟨(R u101 Z2732 101),(R Z7047 u7 7),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3530,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,Z4636,Z1193,Z1193⟩,⟨(R u40 (R u8 Z2029 8) 40),Z5784,(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,⟨Z2778,(R (R (R Z7072 u7 7) u16 16) u98 98),Z2778,Z2778⟩⟩,⟨⟨Z510,Z3745,Z510,Z510⟩,⟨(R u91 Z1421 91),(R Z5090 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2307 101),(R Z6126 u7 7),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2909 u104 104),(R Z7205 u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z715,Z4096,Z715,Z715⟩,⟨(R u27 Z1564 27),Z5191,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u40 Z2449 40),(R (R Z6896 u6 6) u7 7),(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3105,(R (R Z7505 u24 24) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z924,(R Z4368 u86 86),Z924,Z924⟩,⟨Z1817,(R Z5499 u86 86),Z1817,Z1817⟩,⟨Z2657,(R Z6987 u6 6),Z2657,Z2657⟩,⟨Z3266,(R Z7737 u98 98),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4700,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2139,Z5850,Z2139,Z2139⟩,⟨Z2813,(R Z7092 u7 7),Z2813,Z2813⟩⟩,⟨⟨(R u4 Z574 4),Z3789,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u85 Z1482 85),Z5114,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2353,Z6358,Z2353,Z2353⟩,⟨(R u121 Z2942 121),(R (R Z7250 u98 98) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z755,Z4163,Z755,Z755⟩,⟨Z1606,(R Z5324 u86 86),Z1606,Z1606⟩,⟨Z2537,(R Z6914 u6 6),Z2537,Z2537⟩,⟨Z3170,(R (R Z7633 u24 24) u98 98),Z3170,Z3170⟩⟩,⟨⟨(R u91 Z971 91),Z4440,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u40 (R u4 Z1836 4) 40),Z5636,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨Z2677,(R Z7006 u6 6),Z2677,Z2677⟩,⟨Z3282,(R Z7823 u108 108),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3633,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1356,Z5017,Z1356,Z1356⟩,⟨Z2214,(R (R Z6032 u6 6) u7 7),Z2214,Z2214⟩,⟨Z2850,(R Z7124 u7 7),Z2850,Z2850⟩⟩,⟨⟨Z643,Z3839,Z643,Z643⟩,⟨Z1512,Z5151,Z1512,Z1512⟩,⟨Z2379,(R Z6486 u24 24),Z2379,Z2379⟩,⟨(R u121 Z2974 121),(R Z7340 u24 24),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z806,Z4228,Z806,Z806⟩,⟨Z1651,Z5387,Z1651,Z1651⟩,⟨(R Z2588 u98 98),(R (R (R Z6936 u6 6) u16 16) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3197,(R (R Z7651 u24 24) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z1033,Z4504,Z1033,Z1033⟩,⟨(R u101 Z1890 101),Z5699,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2693,(R Z7031 u6 6),Z2693,Z2693⟩,Z3304⟩⟩,⟨⟨⟨Z483,Z3691,Z483,Z483⟩,⟨(R u91 Z1388 91),Z5070,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2234,(R Z6068 u6 6),Z2234,Z2234⟩,⟨(R u40 Z2871 40),(R (R Z7155 u7 7) u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z698,Z3879,Z698,Z698⟩,⟨Z1536,Z5172,Z1536,Z1536⟩,⟨Z2418,(R Z6564 u98 98),Z2418,Z2418⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7428 u16 16) u24 24),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4300,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1735,(R Z5432 u86 86),Z1735,Z1735⟩,⟨Z2639,(R Z6955 u6 6),Z2639,Z2639⟩,⟨Z3220,(R Z7676 u24 24),Z3220,Z3220⟩⟩,⟨⟨(R (R Z1173 u7 7) u24 24),Z4568,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u101 Z1939 101),Z5757,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2740 101),(R Z7051 u7 7),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3540,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1234,Z4652,Z1234,Z1234⟩,⟨(R u57 Z2067 57),Z5793,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2790,(R (R Z7077 u7 7) u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u27 Z522 27),Z3752,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),(R Z5095 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2316 101),(R Z6162 u7 7),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2917 57),Z7212,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z720,Z4116,Z720,Z720⟩,⟨(R u27 Z1571 27),(R Z5214 u86 86),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2465,(R (R Z6900 u6 6) u7 7),Z2465,Z2465⟩,⟨(R u121 Z3132 121),(R Z7510 u24 24),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z931 u86 86),Z4388,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u4 Z1822 4),Z5529,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,(R (R Z6992 u6 6) u98 98),Z2661,Z2661⟩,⟨Z3270,(R Z7755 u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3593,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1324,Z4716,Z1324,Z1324⟩,⟨Z2162,Z5854,Z2162,Z2162⟩,⟨Z2824,(R (R Z7109 u7 7) u24 24),Z2824,Z2824⟩⟩,⟨⟨Z603,Z3811,Z603,Z603⟩,⟨Z1500,Z5127,Z1500,Z1500⟩,⟨Z2361,Z6378,Z2361,Z2361⟩,⟨Z2946,(R Z7272 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z760,Z4175,Z760,Z760⟩,⟨(R (R Z1630 u16 16) u24 24),Z5358,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2554,(R (R Z6920 u6 6) u24 24),Z2554,Z2554⟩,⟨Z3178,(R Z7638 u24 24),Z3178,Z3178⟩⟩,⟨⟨(R u91 Z980 91),Z4456,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5666,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2681,(R (R Z7018 u6 6) u108 108),Z2681,Z2681⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3641,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1365 27),Z5026,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2221 u108 108),(R (R Z6042 u6 6) u16 16),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2855,(R (R Z7128 u7 7) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R Z666 u69 69),Z3859,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1516,Z5155,Z1516,Z1516⟩,⟨Z2388,Z6510,Z2388,Z2388⟩,⟨(R u121 Z2978 121),Z7347,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z813,Z4248,Z813,Z813⟩,⟨Z1655,Z5401,Z1655,Z1655⟩,⟨(R Z2592 u98 98),(R (R Z6941 u6 6) u16 16),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3201,(R Z7656 u24 24),Z3201,Z3201⟩⟩,⟨⟨(R Z1040 u68 68),Z4520,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1895 101),Z5710,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2697,(R Z7036 u6 6),Z2697,Z2697⟩,Z3309⟩⟩,⟨⟨⟨Z489,Z3708,Z489,Z489⟩,⟨(R u91 Z1392 91),Z5076,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2238,(R Z6086 u6 6),Z2238,Z2238⟩,⟨Z2886,(R Z7161 u7 7),Z2886,Z2886⟩⟩,⟨⟨Z702,Z3883,Z702,Z702⟩,⟨Z1545,Z5177,Z1545,Z1545⟩,⟨Z2430,(R Z6648 u108 108),Z2430,Z2430⟩,⟨Z3074,(R (R Z7432 u16 16) u24 24),Z3074,Z3074⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4320 u86 86),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1773,(R Z5451 u86 86),Z1773,Z1773⟩,⟨Z2645,(R (R (R Z6972 u6 6) u24 24) u98 98),Z2645,Z2645⟩,⟨Z3245,(R Z7683 u24 24),Z3245,Z3245⟩⟩,⟨⟨(R u85 Z1177 85),Z4584,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z5765,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2753,(R Z7057 u7 7),Z2753,Z2753⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1183,Z4604,Z1183,Z1183⟩,⟨(R u37 Z1972 37),Z5775,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2766,(R Z7064 u7 7),Z2766,Z2766⟩⟩,⟨⟨Z501,Z3718,Z501,Z501⟩,⟨(R u27 Z1397 27),Z5083,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2243,(R Z6098 u6 6),Z2243,Z2243⟩,⟨Z2894,(R Z7171 u7 7),Z2894,Z2894⟩⟩,⟨⟨Z708,(R Z4064 u86 86),Z708,Z708⟩,⟨(R Z1551 u86 86),Z5184,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2435,(R (R Z6887 u6 6) u7 7),Z2435,Z2435⟩,⟨Z3093,(R Z7474 u16 16),Z3093,Z3093⟩⟩,⟨⟨Z901,(R Z4340 u86 86),Z901,Z901⟩,⟨Z1799,(R Z5479 u86 86),Z1799,Z1799⟩,⟨Z2650,(R (R Z6978 u6 6) u24 24),Z2650,Z2650⟩,⟨Z3258,(R Z7691 u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1250 u72 72) u86 86),Z4672,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨Z2117,Z5821,Z2117,Z2117⟩,⟨(R Z2803 u86 86),(R (R Z7083 u7 7) u24 24),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u91 Z550 91),Z3763,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),(R Z5100 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2329,Z6226,Z2329,Z2329⟩,⟨(R u121 Z2932 121),(R Z7232 u24 24),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z737,Z4136,Z737,Z737⟩,⟨(R u91 Z1586 91),Z5268,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2485 u104 104),(R Z6906 u6 6),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u121 Z3143 121),(R Z7528 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z936,Z4412,Z936,Z936⟩,⟨(R u4 Z1828 4),Z5596,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,(R (R Z6998 u6 6) u98 98),Z2666,Z2666⟩,⟨Z3275,(R Z7778 u108 108),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),Z3613,(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨Z1347,Z4915,Z1347,Z1347⟩,⟨(R (R Z2169 u98 98) u108 108),Z5861,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2837,(R (R Z7115 u7 7) u24 24),Z2837,Z2837⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3820,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1505,Z5133,Z1505,Z1505⟩,⟨Z2368,(R (R Z6454 u24 24) u98 98),Z2368,Z2368⟩,⟨(R u57 Z2951 57),Z7311,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z771,Z4188,Z771,Z771⟩,⟨Z1641,Z5375,Z1641,Z1641⟩,⟨Z2568,(R Z6926 u6 6),Z2568,Z2568⟩,⟨Z3187,(R (R Z7643 u24 24) u98 98),Z3187,Z3187⟩⟩,⟨⟨(R Z1011 u24 24),Z4476,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1875 37),Z5677,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2686,(R Z7023 u6 6),Z2686,Z2686⟩,Z3297⟩⟩,⟨⟨⟨Z459,Z3649,Z459,Z459⟩,⟨(R u91 Z1380 91),Z5057,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2227,(R (R Z6055 u6 6) u24 24),Z2227,Z2227⟩,⟨Z2860,(R (R Z7134 u7 7) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z677,Z3864,Z677,Z677⟩,⟨Z1523,Z5162,Z1523,Z1523⟩,⟨Z2404,(R Z6536 u98 98),Z2404,Z2404⟩,⟨Z2998,(R (R Z7401 u16 16) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R Z824 u72 72),Z4272,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5407,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2616,(R (R Z6947 u6 6) u24 24),Z2616,Z2616⟩,⟨Z3206,(R (R Z7668 u24 24) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z4540,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5747,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 Z2712 37),(R Z7042 u7 7),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1188 85),Z4620,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1998 101),Z5780,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2775,(R (R Z7068 u7 7) u16 16),Z2775,Z2775⟩⟩,⟨⟨Z507,Z3729,Z507,Z507⟩,⟨(R u27 Z1401 27),Z5087,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2285 37),(R Z6114 u7 7),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2903,(R (R Z7190 u16 16) u24 24),Z2903,Z2903⟩⟩,⟨⟨Z712,Z4084,Z712,Z712⟩,⟨(R u27 Z1558 27),Z5188,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2441,(R (R Z6892 u6 6) u7 7),Z2441,Z2441⟩,⟨(R Z3101 u108 108),(R Z7501 u24 24),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z913,(R Z4356 u86 86),Z913,Z913⟩,⟨Z1812,(R Z5494 u86 86),Z1812,Z1812⟩,⟨Z2654,(R (R Z6982 u6 6) u98 98),Z2654,Z2654⟩,⟨Z3263,(R Z7712 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3574,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4688,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2132,Z5847,Z2132,Z2132⟩,⟨Z2807,(R Z7089 u7 7),Z2807,Z2807⟩⟩,⟨⟨(R u91 Z558 91),Z3783,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1473 u21 21),Z5108,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2348,(R (R Z6304 u16 16) u24 24),Z2348,Z2348⟩,⟨(R u121 Z2939 121),(R Z7237 u24 24),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z752,Z4152,Z752,Z752⟩,⟨(R u91 Z1596 91),(R Z5321 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),(R Z6911 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3158,Z7557,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z964 91),Z4428,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u4 Z1833 4),Z5610,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2674,(R Z7003 u6 6),Z2674,Z2674⟩,⟨Z3279,Z7791,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z3619,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1353,Z5012,Z1353,Z1353⟩,⟨Z2194,Z5871,Z2194,Z2194⟩,⟨Z2845,(R (R Z7121 u7 7) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z622,Z3830,Z622,Z622⟩,⟨Z1509,Z5137,Z1509,Z1509⟩,⟨Z2376,(R Z6470 u24 24),Z2376,Z2376⟩,⟨(R u57 Z2955 57),(R (R Z7336 u24 24) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z775,Z4212,Z775,Z775⟩,⟨Z1648,Z5379,Z1648,Z1648⟩,⟨Z2580,(R (R Z6932 u6 6) u16 16),Z2580,Z2580⟩,⟨Z3194,(R (R Z7648 u24 24) u98 98),Z3194,Z3194⟩⟩,⟨⟨Z1026,Z4492,Z1026,Z1026⟩,⟨(R u37 Z1885 37),Z5693,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2690,(R Z7028 u6 6),Z2690,Z2690⟩,Z3301⟩⟩,⟨⟨⟨Z478,Z3668,Z478,Z478⟩,⟨(R u91 Z1384 91),Z5065,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2231,(R (R Z6062 u6 6) u98 98),Z2231,Z2231⟩,⟨(R u40 Z2865 40),(R Z7139 u7 7),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R Z694 u16 16),Z3874,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1530,Z5168,Z1530,Z1530⟩,⟨Z2414,(R Z6554 u98 98),Z2414,Z2414⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7424 u16 16) u24 24) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4288,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1726,Z5411,Z1726,Z1726⟩,⟨Z2627,(R (R Z6952 u6 6) u108 108),Z2627,Z2627⟩,⟨Z3210,(R Z7673 u24 24),Z3210,Z3210⟩⟩,⟨⟨Z1148,Z4556,Z1148,Z1148⟩,⟨(R u37 Z1910 37),Z5751,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 Z2734 101),(R Z7048 u7 7),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3536,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1194,Z4640,Z1194,Z1194⟩,⟨(R u40 (R u8 Z2030 8) 40),Z5785,(R u40 (R u8 Z2030 8) 40),(R u40 (R u8 Z2030 8) 40)⟩,⟨Z2779,(R (R Z7073 u7 7) u16 16),Z2779,Z2779⟩⟩,⟨⟨Z511,Z3746,Z511,Z511⟩,⟨(R u91 Z1422 91),(R Z5091 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2310 101),(R (R Z6130 u7 7) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z2910 u104 104),(R Z7208 u108 108),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z716,Z4100,Z716,Z716⟩,⟨(R u27 Z1565 27),Z5192,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u40 Z2452 40),(R (R Z6897 u6 6) u7 7),(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨(R u57 Z3106 57),(R Z7506 u24 24),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z925,Z4372,Z925,Z925⟩,⟨Z1818,(R Z5500 u86 86),Z1818,Z1818⟩,⟨Z2658,(R Z6988 u6 6),Z2658,Z2658⟩,⟨Z3267,(R Z7738 u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4704,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2140,Z5851,Z2140,Z2140⟩,⟨Z2815,(R Z7093 u7 7),Z2815,Z2815⟩⟩,⟨⟨(R u4 Z580 4),Z3792,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R u85 Z1487 85),Z5115,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2354,(R Z6362 u98 98),Z2354,Z2354⟩,⟨(R u121 Z2943 121),(R Z7251 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z757,Z4164,Z757,Z757⟩,⟨(R (R Z1627 u16 16) u24 24),Z5334,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2541,(R Z6915 u6 6),Z2541,Z2541⟩,⟨Z3172,(R Z7634 u24 24),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z973 91),Z4444,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5640,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨Z2678,(R Z7007 u6 6),Z2678,Z2678⟩,⟨Z3283,(R Z7826 u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3635,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1357,Z5018,Z1357,Z1357⟩,⟨(R Z2217 u108 108),(R Z6034 u6 6),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2852,(R Z7125 u7 7),Z2852,Z2852⟩⟩,⟨⟨Z647,Z3841,Z647,Z647⟩,⟨Z1513,Z5152,Z1513,Z1513⟩,⟨Z2380,(R Z6488 u24 24),Z2380,Z2380⟩,⟨(R u121 Z2975 121),(R Z7341 u24 24),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z807,Z4232,Z807,Z807⟩,⟨Z1652,Z5390,Z1652,Z1652⟩,⟨Z2589,(R (R Z6937 u6 6) u16 16),Z2589,Z2589⟩,⟨Z3198,(R (R Z7653 u24 24) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z1037,Z4508,Z1037,Z1037⟩,⟨(R u101 Z1891 101),Z5700,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2694,(R Z7032 u6 6),Z2694,Z2694⟩,Z3305⟩⟩,⟨⟨⟨Z484,Z3692,Z484,Z484⟩,⟨(R u91 Z1389 91),Z5071,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2235,(R (R Z6076 u6 6) u108 108),Z2235,Z2235⟩,⟨(R u40 Z2873 40),(R (R Z7157 u7 7) u108 108),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z699,Z3880,Z699,Z699⟩,⟨Z1538,Z5174,Z1538,Z1538⟩,⟨Z2420,Z6596,Z2420,Z2420⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7429 u16 16) u24 24),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4304,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1736,(R Z5437 u86 86),Z1736,Z1736⟩,⟨Z2641,(R Z6956 u6 6),Z2641,Z2641⟩,⟨Z3233,(R Z7679 u24 24),Z3233,Z3233⟩⟩,⟨⟨(R (R Z1174 u7 7) u21 21),Z4572,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u101 Z1940 101),Z5758,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7052 u7 7),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3542,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1236,Z4656,Z1236,Z1236⟩,⟨(R u121 Z2093 121),Z5799,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2796,(R (R Z7078 u7 7) u16 16),Z2796,Z2796⟩⟩,⟨⟨(R u27 Z531 27),Z3754,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),(R Z5096 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2317 101),Z6178,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2926 57),Z7213,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z721,Z4120,Z721,Z721⟩,⟨(R u27 Z1572 27),(R Z5215 u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2471,(R Z6901 u6 6),Z2471,Z2471⟩,⟨(R u121 Z3136 121),(R Z7512 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z932 u86 86),Z4392,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u40 Z1823 40),Z5550,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2662,(R (R (R Z6994 u6 6) u98 98) u108 108),Z2662,Z2662⟩,⟨Z3271,(R Z7756 u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3595,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1329,Z4720,Z1329,Z1329⟩,⟨(R (R Z2164 u98 98) u108 108),Z5855,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2827,(R (R (R Z7111 u7 7) u24 24) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R Z612 u68 68),Z3813,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1501,Z5128,Z1501,Z1501⟩,⟨Z2362,Z6394,Z2362,Z2362⟩,⟨(R u57 Z2947 57),Z7279,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z761,Z4176,Z761,Z761⟩,⟨(R (R Z1631 u16 16) u24 24),Z5359,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2557,(R Z6921 u6 6),Z2557,Z2557⟩,⟨Z3180,(R Z7639 u24 24),Z3180,Z3180⟩⟩,⟨⟨(R u91 Z982 91),Z4460,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5673,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2682,(R (R Z7019 u6 6) u108 108),Z2682,Z2682⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3642,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1374 27),Z5029,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2222,(R (R Z6044 u6 6) u16 16),Z2222,Z2222⟩,⟨Z2856,(R (R (R Z7130 u7 7) u98 98) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R Z668 u69 69),Z3860,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1517,Z5157,Z1517,Z1517⟩,⟨Z2389,Z6512,Z2389,Z2389⟩,⟨(R u121 Z2979 121),(R Z7377 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z815,Z4252,Z815,Z815⟩,⟨Z1656,Z5403,Z1656,Z1656⟩,⟨(R Z2593 u98 98),(R (R Z6942 u6 6) u16 16),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3202,(R Z7657 u24 24),Z3202,Z3202⟩⟩,⟨⟨(R Z1041 u68 68),Z4524,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1896 101),Z5734,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2698,(R Z7037 u7 7),Z2698,Z2698⟩,Z3310⟩⟩,⟨⟨⟨Z497,Z3712,Z497,Z497⟩,⟨(R u91 Z1393 91),Z5078,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2239,(R Z6088 u6 6),Z2239,Z2239⟩,⟨Z2887,(R Z7162 u7 7),Z2887,Z2887⟩⟩,⟨⟨Z703,Z3884,Z703,Z703⟩,⟨(R Z1547 u86 86),Z5178,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2431,Z6668,Z2431,Z2431⟩,⟨Z3075,(R (R Z7433 u16 16) u24 24),Z3075,Z3075⟩⟩,⟨⟨Z883,(R Z4324 u86 86),Z883,Z883⟩,⟨Z1786,(R Z5452 u86 86),Z1786,Z1786⟩,⟨Z2646,(R (R Z6973 u6 6) u24 24),Z2646,Z2646⟩,⟨Z3246,(R Z7685 u24 24),Z3246,Z3246⟩⟩,⟨⟨(R u85 Z1178 85),Z4588,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5767,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2754,(R (R Z7058 u7 7) u98 98),Z2754,Z2754⟩,Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31247 ok31247)
