import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s9449 : Store4 := (node (node (node (node (node (lf 1106053) (lf 139104127590573) (lf 1106053) (lf 1106053)) (node (lf 4093878285) (lf 3162395) (lf 4093878285) (lf 4093878285)) (node (lf 1450033) (lf 17047617662) (lf 1450033) (lf 1450033)) (node (lf 1892553) (lf 1310752) (lf 1892553) (lf 1892553))) (node (node (lf 13221568645) (lf 16443547829) (lf 13221568645) (lf 13221568645)) (node (lf 105014166282395) (lf 3309929) (lf 105014166282395) (lf 105014166282395)) (node (lf 104465954029718) (lf 90169080578056) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241820741) (lf 107763951239216) (lf 6241820741) (lf 6241820741))) (node (node (lf 147336437276676) (lf 9445872513900345000124) (lf 147336437276676) (lf 147336437276676)) (node (lf 125905692598437) (lf 139649252048936) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064504349) (lf 90169349013516) (lf 33539064504349) (lf 33539064504349)) (lf 1135030266232471708)) (node (node (lf 2214797321) (lf 9482770506746634698944) (lf 2214797321) (lf 2214797321)) (node (lf 59926672416781) (lf 109964048269376) (lf 59926672416781) (lf 59926672416781)) (node (lf 17114325179) (lf 103364428267546) (lf 17114325179) (lf 17114325179)) (lf 59930162274341))) (node (node (node (lf 1089541) (lf 138554573168812) (lf 1089541) (lf 1089541)) (node (lf 88521223397517) (lf 3195205) (lf 88521223397517) (lf 88521223397517)) (node (lf 8855301943827497320616) (lf 1117024660526923820) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 4899512329) (lf 140748226822176) (lf 4899512329) (lf 4899512329))) (node (node (lf 73735) (lf 16980598971) (lf 73735) (lf 73735)) (node (lf 53328528793625) (lf 3187075) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711622837) (lf 120955406614536) (lf 16711622837) (lf 16711622837)) (node (lf 1761491) (lf 1540156) (lf 1761491) (lf 1761491))) (node (node (lf 11544002701) (lf 17181958334) (lf 11544002701) (lf 11544002701)) (node (lf 8412526037914533249156) (lf 109962706092076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570810925) (lf 1146892) (lf 68723570810925) (lf 68723570810925)) (lf 8657838173)) (node (node (lf 102815008792731) (lf 3178761) (lf 102815008792731) (lf 102815008792731)) (node (lf 97318390243469) (lf 138551351017536) (lf 97318390243469) (lf 97318390243469)) (node (lf 106115288670369) (lf 129752707727386) (lf 106115288670369) (lf 106115288670369)) (lf 134706081079461))) (node (node (node (lf 4630585349) (lf 2056437) (lf 4630585349) (lf 4630585349)) (node (lf 103914654638221) (lf 3342661) (lf 103914654638221) (lf 103914654638221)) (node (lf 1098981675520925860) (lf 1080987067951611956) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1646729) (lf 120957285662756) (lf 1646729) (lf 1646729))) (node (node (lf 40134926082057) (lf 114852675792889672658419772) (lf 40134926082057) (lf 40134926082057)) (node (lf 123708011454617) (lf 138548666662936) (lf 123708011454617) (lf 123708011454617)) (node (lf 16711622809) (lf 7231970428395444469768) (lf 16711622809) (lf 16711622809)) (node (lf 16711950537) (lf 1605700) (lf 16711950537) (lf 16711950537))) (node (node (lf 221203) (lf 70927023841377) (lf 221203) (lf 221203)) (node (lf 2751766537) (lf 102266661453876) (lf 2751766537) (lf 2751766537)) (node (lf 139100905971885) (lf 8117414146134136815628) (lf 139100905971885) (lf 139100905971885)) (lf 15101304993)) (node (node (lf 1286173) (lf 3195149) (lf 1286173) (lf 1286173)) (node (lf 130304007577741) (lf 139651399532616) (lf 130304007577741) (lf 130304007577741)) (node (lf 1613893) (lf 8117414153830718210074) (lf 1613893) (lf 1613893)) (lf 8121016361))) (node (node (node (lf 565253) (lf 16980582645) (lf 565253) (lf 565253)) (node (lf 846764701413228684) (lf 3293521) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564857) (lf 76974940848136) (lf 1564857) (lf 1564857)) (node (lf 2752584) (lf 8117414159328276348964) (lf 2752584) (lf 2752584))) (node (node (lf 900803497552822404) (lf 141304224653501) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1008911880453079192) (lf 109962437656616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222026805) (lf 84671790792716) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492372788973043740) (lf 129754184122416) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 5704687641) (lf 70927023611969) (lf 5704687641) (lf 5704687641)) (node (lf 828759099802173576) (lf 138550545711156) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12953575611) (lf 140746884644876) (lf 12953575611) (lf 12953575611)) (lf 1876069)) (node (node (lf 33537051025421) (lf 3162383) (lf 33537051025421) (lf 33537051025421)) (node (lf 401455) (lf 16107995236) (lf 401455) (lf 401455)) (node (lf 125358554284229) (lf 8707601881097975398432) (lf 125358554284229) (lf 125358554284229)) (lf 1941613)))) (node (node (node (node (lf 1204357) (lf 138554573168868) (lf 1204357) (lf 1204357)) (node (lf 6241361933) (lf 3522869) (lf 6241361933) (lf 6241361933)) (node (lf 26941189365801) (lf 139654620758136) (lf 26941189365801) (lf 26941189365801)) (node (lf 126458200129670) (lf 120957017227296) (lf 126458200129670) (lf 126458200129670))) (node (node (lf 11074117765) (lf 140754200461496) (lf 11074117765) (lf 11074117765)) (node (lf 104464343359638) (lf 3309933) (lf 104464343359638) (lf 104464343359638)) (node (lf 4362543157) (lf 96766150443016) (lf 4362543157) (lf 4362543157)) (node (lf 14832804051) (lf 120958090969136) (lf 14832804051) (lf 14832804051))) (node (node (lf 147337511018500) (lf 2089087) (lf 147337511018500) (lf 147337511018500)) (node (lf 125906229469349) (lf 98967589650476) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860085) (lf 103363488743436) (lf 68723570860085) (lf 68723570860085)) (lf 138553499295900)) (node (node (lf 10805780617) (lf 3252619) (lf 10805780617) (lf 10805780617)) (node (lf 33538124849165) (lf 123158187999296) (lf 33538124849165) (lf 33538124849165)) (node (lf 17114325151) (lf 107762474844186) (lf 17114325151) (lf 17114325151)) (lf 130307497681093))) (node (node (node (lf 872488965) (lf 138554371768492) (lf 872488965) (lf 872488965)) (node (lf 121506840682651) (lf 3227973) (lf 121506840682651) (lf 121506840682651)) (node (lf 1080969475564863656) (lf 1144046258291195948) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 598025) (lf 96768029491236) (lf 598025) (lf 598025))) (node (node (lf 10134560903) (lf 17114816699) (lf 10134560903) (lf 10134560903)) (node (lf 123708011454623) (lf 3219847) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953526441) (lf 1114120) (lf 12953526441) (lf 12953526441)) (node (lf 14430150809) (lf 129754989428796) (lf 14430150809) (lf 14430150809))) (node (node (lf 94568470126724) (lf 17114808510) (lf 94568470126724) (lf 94568470126724)) (node (lf 8412526040113757855876) (lf 16107536428) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557187741) (lf 129751768203276) (lf 106115557187741) (lf 106115557187741)) (lf 6510321697)) (node (node (lf 86871888846994) (lf 3211529) (lf 86871888846994) (lf 86871888846994)) (node (lf 130304007577765) (lf 139650862661696) (lf 130304007577765) (lf 130304007577765)) (node (lf 141300197630113) (lf 7231916395095520575514) (lf 141300197630113) (lf 141300197630113)) (lf 130307497435301))) (node (node (node (lf 106501) (lf 2056419) (lf 106501) (lf 106501)) (node (lf 121506840682637) (lf 3178833) (lf 121506840682637) (lf 121506840682637)) (node (lf 134153036562613) (lf 1117024661063794740) (lf 134153036562613) (lf 134153036562613)) (node (lf 13490495625) (lf 1343524) (lf 13490495625) (lf 13490495625))) (node (node (lf 9740205143286557491204) (lf 139105067180253) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1008894837821505688) (lf 98966515908636) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 104466222637210) (lf 9445615746041636225032) (lf 104466222637210) (lf 104466222637210)) (node (lf 15101141145) (lf 1802332) (lf 15101141145) (lf 15101141145))) (node (node (lf 14161240211) (lf 70927023841345) (lf 14161240211) (lf 14161240211)) (node (lf 101716705222821) (lf 105565196386356) (lf 101716705222821) (lf 101716705222821)) (node (lf 9298023808194401697964) (lf 107761535320076) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 17248821409)) (node (node (lf 1946378253) (lf 3244301) (lf 1946378253) (lf 1946378253)) (node (lf 130304812884133) (lf 138552693194836) (lf 130304812884133) (lf 130304812884133)) (node (lf 11953868501719538221060) (lf 8707745992987516633114) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8120999977))) (node (node (node (lf 4630814725) (lf 16712114405) (lf 4630814725) (lf 4630814725)) (node (lf 990895282651873420) (lf 3342673) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1515687) (lf 6493884492663606050824) (lf 1515687) (lf 1515687)) (node (lf 2752608) (lf 107763145932836) (lf 2752608) (lf 2752608))) (node (node (lf 900812293645844612) (lf 139104664527069) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1008911880453062808) (lf 16107503656) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738222026797) (lf 9445426597056309575692) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218653) (lf 120959433146436) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 10182981059645553131524) (lf 70926889590849) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 828759099802157192) (lf 105565599039546) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 17114341567) (lf 87971265249306) (lf 17114341567) (lf 17114341567)) (lf 7315693637)) (node (node (lf 51131384569883) (lf 3211535) (lf 51131384569883) (lf 51131384569883)) (node (lf 11812593830) (lf 16108011622) (lf 11812593830) (lf 11812593830)) (node (lf 116561655931012) (lf 96767761055776) (lf 116561655931012) (lf 116561655931012)) (lf 1639370194860933164)))) (node (node (node (node (lf 1335429) (lf 1135039063399366828) (lf 1335429) (lf 1335429)) (node (lf 6241624093) (lf 3350935) (lf 6241624093) (lf 6241624093)) (node (lf 35737416622121) (lf 139654889193596) (lf 35737416622121) (lf 35737416622121)) (node (lf 598085) (lf 9445723845626832846880) (lf 598085) (lf 598085))) (node (node (lf 13221601413) (lf 8523849851) (lf 13221601413) (lf 13221601413)) (node (lf 104464276209814) (lf 3285391) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953526453) (lf 103363220307976) (lf 12953526453) (lf 12953526453)) (node (lf 14832804037) (lf 1441840) (lf 14832804037) (lf 14832804037))) (node (node (lf 10470137988) (lf 17181958394) (lf 10470137988) (lf 10470137988)) (node (lf 125906229502117) (lf 102266124582956) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738221977645) (lf 107761535320076) (lf 35738221977645) (lf 35738221977645)) (lf 138553297895580)) (node (node (lf 12416458905) (lf 3318163) (lf 12416458905) (lf 12416458905)) (node (lf 59926403915789) (lf 16107700288) (lf 59926403915789) (lf 59926403915789)) (node (lf 106115691323553) (lf 120956614574106) (lf 106115691323553) (lf 106115691323553)) (lf 130307497681061))) (node (node (node (lf 73733) (lf 141303419347121) (lf 73733) (lf 73733)) (node (lf 121506572230797) (lf 3260741) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074917) (lf 1080966177230372916) (lf 4094074917) (lf 4094074917)) (node (lf 1646789) (lf 103365099356196) (lf 1646789) (lf 1646789))) (node (node (lf 11208302727) (lf 139654890217658) (lf 11208302727) (lf 11208302727)) (node (lf 106113677893785) (lf 3539325) (lf 106113677893785) (lf 106113677893785)) (node (lf 16711688377) (lf 129751499767816) (lf 16711688377) (lf 16711688377)) (node (lf 16711950549) (lf 140750105870396) (lf 16711950549) (lf 16711950549))) (node (node (lf 18119639046) (lf 2105473) (lf 18119639046) (lf 18119639046)) (node (lf 15503532199) (lf 109962840309806) (lf 15503532199) (lf 15503532199)) (node (lf 139101174472891) (lf 140746884644876) (lf 139101174472891) (lf 139101174472891)) (lf 8657838113)) (node (node (lf 102265185861787) (lf 3227913) (lf 102265185861787) (lf 102265185861787)) (node (lf 103915728511117) (lf 16107765832) (lf 103915728511117) (lf 103915728511117)) (node (lf 9445602264933595545776) (lf 8707655920994969059354) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1099004218327990436))) (node (node (node (lf 2483134469) (lf 137455329886418) (lf 2483134469) (lf 2483134469)) (node (lf 121508719763613) (lf 3211601) (lf 121508719763613) (lf 121508719763613)) (node (lf 134152768102564) (lf 1080969476167958586) (lf 134152768102564) (lf 134152768102564)) (node (lf 22549364808) (lf 129753378816036) (lf 22549364808) (lf 22549364808))) (node (node (lf 9740205152082650513412) (lf 139105067049149) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8265006124671624773784) (lf 16107405340) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 137451705696443) (lf 6936669403027247153164) (lf 137451705696443) (lf 137451705696443)) (node (lf 1117015867253227672) (lf 129757136912476) (lf 1117015867253227672) (lf 1117015867253227672))) (node (node (lf 3557007385) (lf 70927023808609) (lf 3557007385) (lf 3557007385)) (node (lf 97318121808009) (lf 109963242962996) (lf 97318121808009) (lf 97318121808009)) (node (lf 9298023808194401632412) (lf 120955675049996) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 140752589652128)) (node (node (lf 4093878299) (lf 3293453) (lf 4093878299) (lf 4093878299)) (node (lf 130303739076749) (lf 16107962464) (lf 130303739076749) (lf 130303739076749)) (node (lf 11953940559313576148996) (lf 120956614574106) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1621361843262521384))) (node (node (node (lf 9463472261) (lf 16712114357) (lf 9463472261) (lf 9463472261)) (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (node (lf 1515671) (lf 76974940848136) (lf 1515671) (lf 1515671)) (node (lf 117661972979858) (lf 129753378816036) (lf 117661972979858) (lf 117661972979858))) (node (node (lf 900812294652502150) (lf 139104664395965) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (node (lf 68723839311931) (lf 87970325725196) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553499295956) (lf 140750642741316) (lf 138553499295956) (lf 138553499295956))) (node (node (lf 14429708439) (lf 70926620958785) (lf 14429708439) (lf 14429708439)) (node (lf 1417261) (lf 16107651130) (lf 1417261) (lf 1417261)) (node (lf 12819325103) (lf 6936714446720102334490) (lf 12819325103) (lf 12819325103)) (lf 7315693605)) (node (node (lf 2214830093) (lf 3326223) (lf 2214830093) (lf 2214830093)) (node (lf 12752126127) (lf 16644964472) (lf 12752126127) (lf 12752126127)) (node (lf 125357748953220) (lf 107762877497376) (lf 125357748953220) (lf 125357748953220)) (lf 139104396091621)))) (node (node (node (node (lf 1335443) (lf 131957302001836) (lf 1335443) (lf 1335443)) (node (lf 51131384569869) (lf 3178821) (lf 51131384569869) (lf 51131384569869)) (node (lf 864788446912544936) (lf 1080987067414741036) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 4899512329) (lf 129753110380576) (lf 4899512329) (lf 4899512329))) (node (node (lf 13221798021) (lf 17114833147) (lf 13221798021) (lf 13221798021)) (node (lf 18144022470681) (lf 3252619) (lf 18144022470681) (lf 18144022470681)) (node (lf 12416622761) (lf 107761266884616) (lf 12416622761) (lf 12416622761)) (node (lf 16443482325) (lf 140749300564016) (lf 16443482325) (lf 16443482325))) (node (node (lf 11543879812) (lf 140754603163838) (lf 11543879812) (lf 11543879812)) (node (lf 8412526040113757855906) (lf 105564659515436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 68723839311925) (lf 120955675049996) (lf 68723839311925) (lf 68723839311925)) (lf 1843297)) (node (node (lf 10404369013426366930962) (lf 3547567) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 59927477723149) (lf 136352327729216) (lf 59927477723149) (lf 59927477723149)) (node (lf 106115557105825) (lf 1261594) (lf 106115557105825) (lf 106115557105825)) (lf 134706081079493))) (node (node (node (lf 2483101701) (lf 17181843632) (lf 2483101701) (lf 2483101701)) (node (lf 121508719730843) (lf 3293509) (lf 121508719730843) (lf 121508719730843)) (node (lf 11363716799950966136868) (lf 1080969475765305396) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 13490495625) (lf 107763145932836) (lf 13490495625) (lf 13490495625))) (node (node (lf 1122439) (lf 2072701) (lf 1122439) (lf 1122439)) (node (lf 123708011454621) (lf 16107372568) (lf 123708011454621) (lf 123708011454621)) (node (lf 16711622825) (lf 7231916385199915925512) (lf 16711622825) (lf 16711622825)) (node (lf 14295834777) (lf 120959433146436) (lf 14295834777) (lf 14295834777))) (node (node (lf 18119770118) (lf 70927023841401) (lf 18119770118) (lf 18119770118)) (node (lf 1384489) (lf 16107552814) (lf 1384489) (lf 1384489)) (node (lf 139101174472885) (lf 96766418878476) (lf 139101174472885) (lf 139101174472885)) (lf 17248821469)) (node (node (lf 102265051635858) (lf 3326217) (lf 102265051635858) (lf 102265051635858)) (node (lf 130304812916909) (lf 138551887888456) (lf 130304812916909) (lf 130304812916909)) (node (lf 565315) (lf 7231970438291049119770) (lf 565315) (lf 565315)) (lf 15503999142))) (node (node (node (lf 4630618117) (lf 8389566517) (lf 4630618117) (lf 4630618117)) (node (lf 121508719730829) (lf 3244369) (lf 121508719730829) (lf 121508719730829)) (node (lf 134153036538020) (lf 1144046260170244168) (lf 134153036538020) (lf 134153036538020)) (node (lf 22549364808) (lf 8707655926492527198244) (lf 22549364808) (lf 22549364808))) (node (node (lf 756688309476966532) (lf 141304224653533) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1008911880453079196) (lf 138548935098396) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 137451571470490) (lf 8117261023746805940236) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241869851) (lf 2097280) (lf 6241869851) (lf 6241869851))) (node (node (lf 5704491033) (lf 70927023808577) (lf 5704491033) (lf 5704491033)) (node (lf 792726454291169416) (lf 16107601972) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9298023808193998979228) (lf 9445723834631716569100) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15504023779)) (node (node (lf 6241361947) (lf 3326221) (lf 6241361947) (lf 6241361947)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (node (lf 11953940565910645915652) (lf 129752707727386) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 893035))) (node (node (node (lf 11074084997) (lf 16980549813) (lf 11074084997) (lf 11074084997)) (node (lf 2214846491) (lf 3318163) (lf 2214846491) (lf 2214846491)) (node (lf 1564839) (lf 84671522357256) (lf 1564839) (lf 1564839)) (node (lf 1744981) (lf 103365904662576) (lf 1744981) (lf 1744981))) (node (node (lf 900812294652502148) (lf 139104127525053) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 99517413531813) (lf 138549740404776) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064504365) (lf 6493992581253686394892) (lf 33539064504365) (lf 33539064504365)) (node (lf 123160135106716) (lf 140752253354076) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 1253401) (lf 141304224751809) (lf 1253401) (lf 1253401)) (node (lf 33538393350157) (lf 138550948364346) (lf 33538393350157) (lf 33538393350157)) (node (lf 12819325087) (lf 90170288537626) (lf 12819325087) (lf 12819325087)) (lf 6778560549)) (node (node (lf 33537319477261) (lf 3277077) (lf 33537319477261) (lf 33537319477261)) (node (lf 12752117926) (lf 16913399932) (lf 12752117926) (lf 12752117926)) (node (lf 125358554259588) (lf 120957017227296) (lf 125358554259588) (lf 125358554259588)) (lf 132507057823917)))))
set_option maxRecDepth 524288 in
private def p9449 : Prog := (q (q (ReplayFast.packedGroup 6 0xdb205ac01300e603841b9805783da0fb402b80ca8087010c138802c80b701f4039835b002601c40c5816703a200a4065819900be0a4c0d380b480a301440db81a101e20a1c146828104fe0a7402d40e783ee039a0f6c18707dd074e0c28262839700bc0c882a8825b04b4111410f842e051c0874113843a044a0d9c069054d06ae0d983fa83270b6409c82de831f061c06540cd8052064a064c24f0581023618d80d1067d01de03b807306ad01e603c808d010608d2046c0790119029e017806304dd019e00580a6807302fc01c403b8192025a01cc12704790086017818f004200e401d81ab019a0982022c067008905ae0e582a282b305ac0ac40cb8332032c1f04177802e09dc0bb40a183da080a046c35100ee0cd2022c08d03a201140e180a103a50b9e00a826885a7061c0cc827b84f60b9a14cc29907f5050e16982db02860ba2171c00b031609a2156c02504cd09f6013826684b309c414a83fa843f087c08b419b839a066a0b2c01b02c908d6039837082eb005c1448174842b08d410a42218396088201fc03f04b10036014800c84b30ab41d5417582ea07641054197821203fe08d811901fd02a613e80a9032d029e14a8293052e09c413c826d050a09f405383e08487090c171825704b20bda072c0e50725098601781828427071c0cb41d38006084a0d3c09d06a904be0d3812e83670f4c142415983a609820a6c159029a04d20adc15b049103261358289019106be0d981af03790c0e00c81da85f7006c14841f383e60bf20f8c2fd03e20bea0abc16702ad09a61348198854707241c44221839a0efa109c13500dd01061f980408223088408841ed8422084c0f6416583be05920eec14f07f9064e0c3819281cf03940ee403f81ce00fa0b7c16f05450bae18182eb04b60c12201c08b038505960c280b787de05d2050c0a102ca02da066c1d701990f660e8806307b1100604781c48553007c154402d805200b2131c0e104c50bb60c582ec87ff022c0bd41218042048201ac0d10316003c01a43fd8492091c0ad8154847b087c0884129838a07640cf8176822b049c11080c30229044e0948112809702340254215847a08521fdc18b033100d60148199019600d21ecc16707b10fe60f481e50429076e0c283ef03b50fb6008818702e50dd604681be855700a4155403380520fb40194179831a05e2064c01b06e9001e00380c887ef04ec16943f5830a0662024c09300910f5616b82e502720b72156c0e701c60e520c9c0110326061c008803284e7005c02141db83b606140ba41a3802e068a113c19900320f520dcc2270559025e0148034808f061c139401d803a011a033c09701da012202dc06700b6050c0dc43f387a6066a19cc33900d50fc6009808300810f561ea817283f7005c02041dd802a07740fd427384e60fbe145829703310fae11981bc87bf073c1f540db8046036a006c00d07bd0fb606581968537024c1ed427b84f60a6a065c0cb05350aae00582aa87d708dc0de43e387a6010213ac00b03f707ec13a804284d30f4c021424b80de0f8c03540f18032092a023c0f1008d078e0f181e70429027e006802907be09a413c809e84cf069413343e983ee07ea1f3c27105090aae03e82ab07bd0f9604e804c813f027c02643e382be04d21f0c0290065068e0d1804087bf018401940f581ea008c02543db81e201220d1c1a302e906760d4819c80f707ac03d43c183d207940e181bf046604ba0aec15d02690aae15580408547020c0d082a28073008401c429183be05d2125c1a102e508ae07883c482ff009c0f5817e82c30584115824a806f018c01b4277852209dc020437583be06240ba4039831e00bc01c435584f2013219cc0a100de04d41e84193832605d201ec06300790b9e01483c080cf06dc028806681ab007c06a80368057059401542858016010213ec0290099013e014804e84c705bc131417382de05ca0bbc16f02ed05d60b7817484f70a1413e4273831209ca137c1910071064e144826a82f707441ed416980420694090c19302f500ae0b4802a805b09ac13d8033009a017c04e80b2805700ac016812081970a14137403f81ca0e3201ec03d000200fa063c1a5004e05ea002c0cb000a031a155c26b04e30aac138407b804e05f203cc07906aa01ec19c407980f2021c1ba42e385d60b8c12a82e684c7005c0ed826287bb00840c9817c826b08a409a4277850a09da1edc1a5037d0116049804487b3025405d43cf83920eea151c017079d0a7e14f82a2848f058412343d7823a046405243d585120a521e9c277050a0a6a1e8c1d103850a9e0af813284db0a9c136428985560a221e7c04102e6068e13b8285052104be0d18214823f04bc15040d9823e046406c4283825e088a133c18d02f5089e1338282829f089c1224125829e04941e6c21f02250f2e0398354854b08740948222848f08ac12342a18432088a07ec221022903ee07d811f01f909fe152827e826f08a409b426584ca0a821e4c0f50046011a145c2a7051504ae09580d902db047c0b643c7804a05f21e2c025008d036e074804681af035c08d80da83df075c0f7427382de076c008817484c7010c1398263051605d214ec2a505390f0e0b781e1003605d21e0c0f9009d0aa606a803a84f30aa413c428185520a0213ac2a3053e09d2066c0cd03dd) (ReplayFast.packedGroup 6 0x61c016400787ba00840904005802a00141d483b1069201fc00c4005802a001411f83b103360a541388289000e0d2200cc017024d0016002824d03aa00ec17a4015800a0e02003c01704e607ec06e807102520812002c007000a03e407d82ce800f0e94002c00507b6022400e809105360ec41d4832b030e0142002c007049a001400a83530036093400c818503be00d40b4831d051e0a2c1328297032a064401e8317019e09540fa4015800e09340028340800f001c00a824d000a0ec41d4839301c606141734019848a053c0504015847e02541e84007849a0014003818f06a5001e1268005000e0ea400a8017076607240434015879e0eec1cd80830029001e1268006802b00540204007800e053c0b3819302ce03bc0348007800e04fc0ad81b8800f026c0b6812d0436080a002c3c90056007c00c823f00da03ec0a780050402001c1d383ad00aa00bc01c80d9026a0f52003c14f010a08fc0c9811f05420a94003811d023204c40e8808b006d001611f8005016a0b2a002c23b047e00c403b8193024a04ac0024031847e014c0428193023e0a940818139073d0066036801f003203cc10080fb029e00c4021805580fa04ac0a840438326086408f8241005e08a4087839e8033018c036801f00320764103403181f600c200cc0fb029e006403e8125006205ac05780b105ae0ad402a82ae803303ec00c803180b20e9a00cc0fb029e064c08f82a1059e0aec081806500860abc00c80b700620682036c0eb040e007c036823300f201f41fc81e503a204bc1e081a9015a06d203cc01f00da014c11f8079075a03ac08580c3027101e600f807900fa01b40a78178810b01f40bc4079803e01b4075820700a603ac03480850212034c03c4053847e08cc0298136810b03ac034823f02ba03fc03cc23f029e074405383a9079a058c09d814280db0edc00f808502ce01f40a6814f02d602bc055806d00f20ad2042c0eb003e053c0c98069823e065c150405981f20b3a017c2bb05ca0414167401f805e007c04980f4803f007c0f58202803f06ec00f808502b600bc02c802b025601a40a881d903a202940e1819f00e205da052c1bd015e0712034c1d10365007e00f81bb00d200bc01583ad017a069c10480a5018a02fc0a840a583f204f412380a503a2100c09981af028a070a034c13f003f026c01781bb0412007c10182a5017a07e40f4822303a2100c034408581d60822017c3c9005606ec0178059041203ac0958151041203ac01781bb0256046c02c815b03b207ac0f7808503e2032202cc12d03d2080a017c02b00b1007e101801f018200ba02cc20900b20304101405980b2080a04dc249048a0464108822280b308240dd80bd03f207ac0628059031204fc09e81a7048e0aec052818103e1016610480c503d207ac0dd80bd03f2088c098811904920162042c1a7010a068a034c11902620f5c09980b9027a06c40db80a480b3026c02c8069017606c4052814705fd016605c81ad036201640528147836e0b940a382d682ef0ef40bb8358837703cc104417983a205ae17a82fd04aa0c02089c0e302f1043e08983d4813701e404d410b81d6042a052c2ef05aa0bc4170822504a6043a02cc2d9056201641794037814a02e2017c02f006d00ee01d81cd02d501de1528283000901ce03b81c9079601ca03bc07700260cea081c2bb0596040c16741b383660bd20dcc2fd0602093c17f41b38602094417f405186ce0ecc02883b082930b540a482ee82db0b940b682fe83270b9417e8257060106261d6813f85fe0bf412d82e4810b02141d6406980d204f41d44139827e04e20b1c31303120c42064c2bf01920af20a2c0b90366058c0a240b5816a0d320a2c13d075a090c175413f828a04fc1fb414585a2051416d415182a20aea0a1c13f062904ee0a2813b061904f60a18193027a051c16841b7831606141984085810202141ab41a386b2068c1de41a783160614199403b844200ea0d0c185065d05ae0b5838282730b0c1628139058d06760c5818d0571063e0c28199052a0a2417d8340810f021c020405380a6022e0458338812302441ed40df8646037c19240078006001a0c4c25d061d05e6043839082eb07341ac416d84a60c020b4c1850521050615b821f056500ee0b58384801f003c01d412787c6066a088c2dd056a050416b40c3824e030c088415183e60be2087c147021d048e008818e821f085c08781b9046101f610c807c8237046c0b6410f8246043a068c1a1044d014603a801900a100ee0688189007503c60d2817880a7014c1fc409b81360ad2070c003033903560dd824a816b0eb406f83a6814f0c241858255060d01f612f812c8073054401c407380260cda031c1eb040d010e07c83a08057007c0534013808601cc18f80b500fa01cc1ad80e1010201c4078801307b2018c0e880bb0056061406a80b703be0d7205ac17502d2074c03980b506d105a6070807302d105d605a80e100e6004c1b681db02e902d6038808100e601f41ad80b501c105a60b4836282eb05a41b540b5816a0d82078c16907b20dba070c08300e60d92021c0730086020c1b2404381020ea403e807306b6010c038817a8087062c03e807306b601c402180b5847e0f4202dc29501ba05d2021c07d00e60d6c0e8805b00e6004c03e835b00e2010c05a836b03b6)) (q (ReplayFast.packedGroup 5 0x61c0088061001a027c019826b038e0a240b9819f06ea0ddc009835e8017000c0048001003203a400780e901da00440c38093001601140e88173033e0704117801b073a0eac086814100ea0da200dc0e907860e4a00cc0010012000c008804903b60e1a007c047001e0de200ac00f0739004e0c381e107860334143828b04f20a5c054400b8022061c1458289052e084c00a4009800200240c380d0801300040018047076a0f240078390800700041a4818707ea0a5413881fb0022015a000c0010646000c00083a08007000c15680088007002413e80090002004c00580190006006c1bd4019806a0e5a009c001011a035c0ce400b80260d3a004c01907460006000832700020064004802504ce0ca2004c00100320ca4005831904ce0694078800901c20cb401681e3038e08cc0e280710081002e000801906520c64073827d0641000600080190762009413383b2800300041a2800b06fa006e0c582aa8017006400083af068a074412c828500e2062c014800b0332032c149805f04f20f940594001803200041d98349002703c40ec818d018e07dc07282748007069413380f103a203840164001803e006c1da8021034a099c0c680f100060004070834b004e004c0e381bf00e206aa013c08f080201ac037815f0146017410a81d70305008600d83b5012a05ea00dc01b047e0694133818d01e205fc00480e1005a07140e381cf00e201040c5802102b6052c11681e2804308fc07780270042091c0a9402185c20bbc178825306b1006e1a3800b0316066414a8293052e09c413c826d050a01c4014804f012e013407b80cf013a006c033837e803706341a380ef02ce008400d802f005604240fe817d000601aa015c167031a01ec07781570416009e08a80fd01fe041a010c16103ba08e40aa401b8472006a00fc01f076a0d2c1338027007e0b8a00fc02b003e069413380f102fe038401681c70041007e015818d00f6002c00f818b033209a414a811307cd00ae1a3802b034a099c078817f01c2079c08b802d03a202640e2813703fa04441d4402d834a0fac0f1402b868e00c40d28267031a03c40bf83df0006079c08b802b005a035401b81ff05d900de0c582c902920d0a016c02d05e900c61ff8346805f004c03981aa8027002c0098040805b07f40de402b82ea0cf2010c00b00820204010401f806a0e6200cc0190749007601a838a803708340ac40198656006400d801f0039008601a838c803f0f1406e818d078e07641f4829f053100761e2822b01d2007200dc01b0691007601a839480330c9c00c80db006a0e3a00cc0190689006e12c83f08033020c0d58326802b) (q (ReplayFast.packedGroup 3 0xb32003c3a5000b001400181650725000e00183b0800b072c0004003800e00061958003000209ec1fd40038606000c196800500060f240b28320800b002c0048005047e061400b800e80130024005c003063100260c28003001100160c2800500060c64080801701be09a2001c2d3000500260b78328800b0cac001c00100060014008800c800b002c0018009000205c41a78005046e00440c3800f8332016c1344005800a0e9a006c1db0771002e00183c90039001610780048007000c0048001001600340308122801b0a6c1c0400b80060024000800b001a03a40238014801b061c00680230096027c0238376801b) (ReplayFast.packedGroup 0 0xc0c2800701f2001400080fb0322))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9449 : (runProg 5 (evenMask 217) (s9449,get4 s9449 0) p9449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h56 h72 h74 h85 h99 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u99 Z1985 99) 101) 103)
  have u111 := (R u103 (R u101 (R u99 Z1995 99) 101) 103)
  have u119 := (R u103 (R u101 (R u99 Z1996 99) 101) 103)
  have u71 := (R u103 (R u101 (R u99 Z1997 99) 101) 103)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6429 u21 21) u47 47) u85 85) u111 111)
  have u89 := (R (R (R (R Z6430 u21 21) u47 47) u85 85) u111 111)
  have u123 := (R (R (R (R Z6432 u21 21) u47 47) u85 85) u111 111)
  have u7 := (R (R (R (R (R Z7102 u21 21) u47 47) u71 71) u85 85) u111 111)
  have u10 := (R (R (R (R (R Z7222 u21 21) u47 47) u74 74) u85 85) u111 111)
  have u40 := (R (R (R (R (R Z7607 u21 21) u47 47) u85 85) u104 104) u111 111)
  have u55 := (R (R (R (R (R Z7625 u21 21) u47 47) u85 85) u111 111) u119 119)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s9449 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2797,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u10 Z688 10),Z3441,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1201,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1201,Z1201⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R (R (R Z7418 u21 21) u47 47) u85 85) u111 111),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z2981 121),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z753,Z3799,Z753,Z753⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6793 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u10 Z2135 10),(R (R Z7568 u21 21) u85 85),(R u10 Z2135 10),(R u10 Z2135 10)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3207,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z922,(R (R Z4798 u8 8) u72 72),Z922,Z922⟩,⟨Z1506,(R (R Z6954 u47 47) u111 111),Z1506,Z1506⟩,(R Z2378 u109 109)⟩,⟨⟨(R u10 Z576 10),Z3314,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1111,(R (R Z4849 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u91 Z1592 91),(R (R Z7321 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2560⟩⟩,⟨⟨⟨Z35,(R (R Z2803 u102 102) u117 117),Z35,Z35⟩,⟨Z699,Z3633,Z699,Z699⟩,⟨Z1249,(R Z5503 u56 56),Z1249,Z1249⟩,⟨(R u52 Z1834 52),(R (R Z7482 u47 47) u111 111),(R u52 Z1834 52),(R u52 Z1834 52)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z3138 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z784,Z3866,Z784,Z784⟩,⟨(R u91 Z1424 91),(R (R Z6812 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R (R (R (R Z7583 u21 21) u47 47) u85 85) u111 111),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z3262 u111 111) u119 119) u123 123),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z933,(R (R Z4803 u8 8) u72 72),Z933,Z933⟩,⟨Z1518,(R (R (R (R Z6966 u21 21) u47 47) u85 85) u111 111),Z1518,Z1518⟩,(R u40 Z2449 40)⟩,⟨⟨Z647,Z3351,Z647,Z647⟩,⟨Z1133,(R (R Z4857 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1649,(R (R Z7329 u21 21) u85 85),Z1649,Z1649⟩,Z2585⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z2931 121),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z711,Z3641,Z711,Z711⟩,⟨(R Z1355 u89 89),(R Z5634 u56 56),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R Z7495 u21 21) u85 85),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩⟩,⟨⟨Z161,Z3180,Z161,Z161⟩,⟨Z822,(R (R Z4749 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1430 91),Z6829,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2266 108),(R (R (R (R Z7592 u21 21) u47 47) u85 85) u111 111),(R u108 Z2266 108),(R u108 Z2266 108)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3267,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u52 Z1005 52),(R (R Z4826 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1544,Z6986,Z1544,Z1544⟩,(R u108 Z2474 108)⟩,⟨⟨Z671,Z3373,Z671,Z671⟩,⟨Z1137,(R (R Z4867 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1712,Z7347,Z1712,Z1712⟩,(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u121 Z2973 121),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z718 u74 74),Z3694,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1379 91),(R (R Z6718 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),Z7516,(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56)⟩⟩,⟨⟨(R Z189 u72 72),Z3199,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z828 u72 72),(R (R Z4789 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1501,(R (R Z6927 u47 47) u111 111),Z1501,Z1501⟩,⟨(R Z2354 u38 38),(R (R Z7679 u47 47) u111 111),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R u10 Z475 10),Z3274,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1040 u116 116),(R (R Z4836 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u91 Z1580 91),(R (R Z7030 u47 47) u111 111),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2541⟩,⟨⟨Z679,Z3382,Z679,Z679⟩,⟨(R u55 (R u7 Z1158 7) 55),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u55 (R u7 Z1158 7) 55),(R u55 (R u7 Z1158 7) 55)⟩,⟨(R (R Z1759 u97 97) u102 102),Z7408,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2800 u102 102) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u10 Z689 10),Z3570,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1202,(R (R Z4902 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z7474 u47 47) u111 111),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z3100 u116 116) u123 123),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z775 u71 71) u111 111),Z3816,(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨(R u27 Z1395 27),(R (R Z6806 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2144 108),(R (R Z7572 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3211,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z924,(R (R Z4800 u8 8) u72 72),Z924,Z924⟩,⟨Z1507,(R (R Z6960 u21 21) u85 85),Z1507,Z1507⟩,(R (R Z2379 u102 102) u109 109)⟩,⟨⟨(R u108 Z609 108),Z3322,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1112,(R (R Z4852 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u91 Z1598 91),(R (R Z7322 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2573⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z2804 u102 102) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z701,Z3635,Z701,Z701⟩,⟨(R Z1253 u72 72),(R Z5505 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u52 (R u40 Z1837 40) 52),(R (R Z7489 u21 21) u85 85),(R u52 (R u40 Z1837 40) 52),(R u52 (R u40 Z1837 40) 52)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z3144 121),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z813,Z3868,Z813,Z813⟩,⟨(R u91 Z1425 91),(R (R (R (R Z6813 u21 21) u47 47) u85 85) u111 111),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2253 108),(R (R Z7585 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R (R Z3263 u111 111) u119 119) u123 123),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z935,(R (R (R Z4809 u8 8) u56 56) u72 72),Z935,Z935⟩,⟨Z1529,(R (R Z6968 u21 21) u85 85),Z1529,Z1529⟩,(R u40 Z2450 40)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3352,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1134,(R (R Z4858 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1652,Z7333,Z1652,Z1652⟩,Z2586⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R u121 Z2939 121),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z712,Z3689,Z712,Z712⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5647 u56 56),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u108 Z1859 108),(R (R (R (R Z7496 u21 21) u47 47) u85 85) u111 111),(R u108 Z1859 108),(R u108 Z1859 108)⟩⟩,⟨⟨(R Z163 u8 8),Z3192,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z825 u72 72),(R (R Z4755 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R Z1494 u85 85) u89 89),Z6847,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u108 Z2267 108),(R (R (R (R Z7618 u21 21) u47 47) u85 85) u111 111),(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩,⟨⟨(R u65 Z450 65),Z3268,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1026,(R (R Z4827 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1548,(R (R Z6996 u47 47) u111 111),Z1548,Z1548⟩,(R u108 Z2480 108)⟩,⟨⟨(R u10 Z676 10),Z3375,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1139,(R (R Z4874 u8 8) u72 72),Z1139,Z1139⟩,⟨(R Z1734 u38 38),Z7359,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z2974 121),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z722 u74 74),Z3696,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1380 91),Z6719,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),(R (R Z7526 u47 47) u111 111),(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3201,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z829 u72 72),(R (R (R Z4795 u8 8) u56 56) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1502,Z6931,Z1502,Z1502⟩,⟨Z2371,(R (R Z7754 u47 47) u111 111),Z2371,Z2371⟩⟩,⟨⟨(R u10 Z484 10),Z3277,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1041 u116 116),(R (R Z4838 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u91 Z1586 91),(R (R Z7294 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2553 52)⟩,⟨⟨Z681,Z3384,Z681,Z681⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7411 u21 21) u85 85),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R (R Z2776 u38 38) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2801 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u10 Z690 10),Z3613,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1206,(R (R Z4903 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u52 (R u40 Z1830 40) 52),Z7478,(R u52 (R u40 Z1830 40) 52),(R u52 (R u40 Z1830 40) 52)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z3106 57),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z776 u71 71) u111 111),Z3823,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R u91 Z1421 91),(R (R Z6807 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2154 108),(R (R (R (R Z7573 u21 21) u47 47) u85 85) u111 111),(R u108 Z2154 108),(R u108 Z2154 108)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z3258 u111 111) u119 119) u123 123),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z927,(R (R Z4801 u8 8) u72 72),Z927,Z927⟩,⟨Z1511,(R (R Z6961 u21 21) u85 85),Z1511,Z1511⟩,(R (R Z2380 u102 102) u109 109)⟩,⟨⟨(R u108 Z610 108),Z3326,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1114,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1114,Z1114⟩,⟨Z1640,(R (R Z7326 u21 21) u85 85),Z1640,Z1640⟩,Z2574⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z2900,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z706,Z3637,Z706,Z706⟩,⟨(R u10 Z1324 10),(R Z5594 u56 56),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R Z7490 u21 21) u85 85),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z3155 u109 109) u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z815,Z3879,Z815,Z815⟩,⟨(R u91 Z1427 91),(R (R Z6815 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2261 108),(R (R Z7587 u21 21) u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩⟩,⟨⟨(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),Z3264,(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39)⟩,⟨(R u91 Z971 91),(R (R Z4816 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1530,(R (R Z6970 u21 21) u85 85),Z1530,Z1530⟩,(R u40 Z2455 40)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3353,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1135,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1135,Z1135⟩,⟨Z1654,Z7340,Z1654,Z1654⟩,(R Z2591 u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z713,Z3690,Z713,Z713⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z5659 u56 56),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),(R (R Z7498 u21 21) u85 85),(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56)⟩⟩,⟨⟨(R Z164 u8 8),Z3194,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z826,(R (R (R Z4764 u8 8) u56 56) u72 72),Z826,Z826⟩,⟨(R (R Z1495 u85 85) u89 89),Z6921,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2272 108),(R (R Z7620 u21 21) u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R u10 Z471 10),Z3270,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1027,(R (R Z4828 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1550,(R (R Z7022 u47 47) u111 111),Z1550,Z1550⟩,(R (R Z2485 u104 104) u111 111)⟩,⟨⟨(R u10 Z677 10),Z3378,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1140,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1140,Z1140⟩,⟨(R Z1735 u38 38),(R (R Z7383 u47 47) u111 111),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z2976 121),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z724,Z3746,Z724,Z724⟩,⟨(R u91 Z1381 91),(R (R Z6726 u47 47) u111 111),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7558 u47 47) u111 111),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3203,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z883,(R (R Z4796 u8 8) u72 72),Z883,Z883⟩,⟨Z1504,(R (R Z6941 u47 47) u111 111),Z1504,Z1504⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7762 u47 47) u111 111),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩⟩,⟨⟨(R u91 Z557 91),Z3283,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1095,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1095,Z1095⟩,⟨(R u91 Z1590 91),Z7309,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2554 52)⟩,⟨⟨(R u10 Z682 10),Z3390,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z4898 u8 8) u56 56) u72 72),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7413 u21 21) u85 85),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2802 u102 102) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z691,Z3632,Z691,Z691⟩,⟨(R Z1248 u72 72),(R Z5490 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u40 Z1831 40),(R (R Z7480 u47 47) u111 111),(R u40 Z1831 40),(R u40 Z1831 40)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z3132 121),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z778,Z3854,Z778,Z778⟩,⟨(R u91 Z1422 91),(R (R Z6808 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2155 108),(R (R Z7577 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z3260 u111 111) u123 123),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z931,(R (R Z4802 u8 8) u72 72),Z931,Z931⟩,⟨Z1513,(R (R Z6965 u21 21) u85 85),Z1513,Z1513⟩,Z2435⟩,⟨⟨(R Z643 u5 5),Z3339,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1115,(R (R Z4856 u8 8) u72 72),Z1115,Z1115⟩,⟨Z1646,(R (R (R (R Z7327 u21 21) u47 47) u85 85) u111 111),Z1646,Z1646⟩,Z2584⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z2910 u104 104) u116 116) u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z707,Z3639,Z707,Z707⟩,⟨(R Z1329 u25 25),(R Z5604 u56 56),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u99 Z1848 99),(R (R Z7491 u21 21) u85 85),(R u99 Z1848 99),(R u99 Z1848 99)⟩⟩,⟨⟨(R u99 (R u65 Z118 65) 99),Z3158,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z819,(R (R (R Z4747 u8 8) u56 56) u72 72),Z819,Z819⟩,⟨(R u91 Z1429 91),Z6819,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2264 108),(R (R Z7591 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩,⟨⟨(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),Z3265,(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39)⟩,⟨Z989,(R (R (R Z4822 u8 8) u56 56) u72 72),Z989,Z989⟩,⟨Z1539,(R (R Z6977 u47 47) u111 111),Z1539,Z1539⟩,(R u108 Z2473 108)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3359,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1136,(R (R Z4866 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7343,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R (R Z2642 u116 116) u119 119) u123 123)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 Z2953 57),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z717,Z3691,Z717,Z717⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z5785 u56 56),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),Z7509,(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40)⟩⟩,⟨⟨(R Z188 u72 72),Z3198,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z827 u72 72),(R (R Z4766 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1498 u85 85) u89 89),Z6926,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u37 Z2285 37),(R (R (R (R Z7626 u21 21) u47 47) u85 85) u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R u10 Z472 10),Z3271,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1038 u116 116),(R (R (R Z4834 u8 8) u56 56) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1552,Z7026,Z1552,Z1552⟩,(R u121 Z2516 121)⟩,⟨⟨(R u10 Z678 10),Z3380,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1148,(R (R Z4886 u8 8) u72 72),Z1148,Z1148⟩,⟨(R Z1737 u38 38),(R (R Z7389 u47 47) u111 111),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u55 (R u37 Z2703 37) 55)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z2979 121),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z726 7),Z3756,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u91 Z1387 91),(R (R Z6774 u47 47) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2117,(R (R Z7567 u21 21) u85 85),Z2117,Z2117⟩⟩,⟨⟨(R Z193 u72 72),Z3204,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z920,(R (R Z4797 u8 8) u72 72),Z920,Z920⟩,⟨Z1505,Z6947,Z1505,Z1505⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7836 u47 47) u111 111),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩⟩,⟨⟨Z565,Z3303,Z565,Z565⟩,⟨Z1109,(R (R Z4847 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u91 Z1591 91),(R (R Z7315 u47 47) u111 111),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2557 52)⟩,⟨⟨Z685,Z3417,Z685,Z685⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z4899 u8 8) u56 56) u72 72),(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7417 u21 21) u85 85),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z2792⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9449 ok9449)
