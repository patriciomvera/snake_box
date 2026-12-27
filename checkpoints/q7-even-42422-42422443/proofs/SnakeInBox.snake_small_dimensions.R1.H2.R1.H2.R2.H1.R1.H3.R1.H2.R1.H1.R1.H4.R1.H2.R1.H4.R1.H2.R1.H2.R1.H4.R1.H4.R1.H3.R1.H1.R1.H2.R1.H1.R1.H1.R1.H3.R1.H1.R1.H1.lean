import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926621089857) (lf 1062971565098647564) (lf 57349)) (node (lf 15235063971) (lf 810734803673841694) (lf 1062968266563747928) (lf 15235063971)) (node (lf 1581121) (lf 126457259802696) (lf 1581121) (lf 1581121)) (node (lf 130307766132901) (lf 1135009369001164858) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 900812293645844612) (lf 3195179) (lf 118757188632596) (lf 900812293645844612)) (node (lf 128105521160329) (lf 107214464221236) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874766045320) (lf 9297870667660967264284) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16846266603) (lf 135805658841100) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429708439) (lf 3457381) (lf 108862389141536) (lf 14429708439)) (node (lf 62125695688745) (lf 1135024763170685014) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882133) (lf 1144000075715706908) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007267) (lf 693629111150673928) (lf 2007267) (lf 2007267))) (node (node (lf 10805813397) (lf 14362894422) (lf 11811913776) (lf 10805813397)) (node (lf 4362543129) (lf 10603560990) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 9298275998224501112872) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615675) (lf 765696601867108364) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1204363) (lf 9482770506747171569856) (lf 738668410388643854) (lf 1204363)) (node (lf 125905424130181) (lf 878300894658461736) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953526433) (lf 138552827412566) (lf 12953526433) (lf 12953526433)) (node (lf 131407277777095) (lf 1144024264971518024) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 86871016292486) (lf 3522869) (lf 6051252716781923729434) (lf 86871016292486)) (node (lf 1053944579064422538) (lf 1144021520219095098) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 15034097864) (lf 837755296490553372) (lf 15034097864) (lf 15034097864)) (node (lf 15906717924) (lf 1062947929088426016) (lf 15906717924) (lf 15906717924))) (node (node (lf 119307817394327) (lf 3359091) (lf 6494019616045590200356) (lf 119307817394327)) (node (lf 105564995961000) (lf 1135032459752079460) (lf 105564995961000) (lf 105564995961000)) (node (lf 119311441764553) (lf 783713204097630238) (lf 119311441764553) (lf 119311441764553)) (node (lf 8121131109) (lf 8191020976244990836744) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282383) (lf 878287699444989976) (lf 8707863098672456384560) (lf 105014166282383)) (node (lf 67623924883483) (lf 109962437656616) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332690018337) (lf 963886874261880876) (lf 53332690018337) (lf 53332690018337)) (node (lf 14020102025499227553884) (lf 1044923081459761164) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 8707863079980758712334) (lf 11074183301)) (node (lf 11745419427) (lf 116557561364524) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 17046683760) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 1144031961552912470) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801155093) (lf 3211591) (lf 96767358402586) (lf 46732801155093)) (node (lf 61026184060971) (lf 1135012668542779456) (lf 61026184060971) (lf 61026184060971)) (node (lf 51133264076821) (lf 7822257242551085383708) (lf 51133264076821) (lf 51133264076821)) (node (lf 140203773452463) (lf 14496981080) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7969822190145161576584) (lf 3473789) (lf 972867685640241188) (lf 7969822190145161576584)) (node (lf 134702591025317) (lf 1144050654123114616) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622395033) (lf 1144006672784916520) (lf 123709622395033) (lf 123709622395033)) (node (lf 16443547829) (lf 96766150443016) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022470681) (lf 107212585173016) (lf 129756331606096) (lf 18144022470681)) (node (lf 12550840477) (lf 15033172012) (lf 12550840477) (lf 12550840477)) (node (lf 141302345490649) (lf 1135033558256893996) (lf 141302345490649) (lf 141302345490649)) (node (lf 115457138711701987074490430) (lf 1153014971685486604) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1122313) (lf 3195163) (lf 8707583860102396117012) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 95666840666158) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 48933703852041) (lf 1143997876691894296) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835916005) (lf 666607519627640840) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822122132367603810436) (lf 3195229) (lf 1062934181703286810) (lf 7822122132367603810436)) (node (lf 131403384971431) (lf 1035944471856726100) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 9298113862040845713436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695729) (lf 135803645427792) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8043618171440365453450) (lf 13087604776) (lf 122057199960106) (lf 8043618171440365453450)) (node (lf 1564851) (lf 10469343260) (lf 1564851) (lf 1564851)) (node (lf 68725987057693) (lf 9150539916047970631720) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950812216) (lf 9529573388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 106113677910173) (lf 954848892238331932) (lf 129757942218856) (lf 106113677910173)) (node (lf 4362592287) (lf 116560715481146) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 1116988373153480750) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841393) (lf 17180917772) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 286727) (lf 141304359002361) (lf 1153051255569743884) (lf 286727)) (node (lf 8338730055520019054755) (lf 954849991749959710) (lf 8707908156658962727000) (lf 8338730055520019054755)) (node (lf 11806208975238511067168) (lf 123159530176596) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9003074085041039229092) (lf 9372080998813587701818) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171595) (lf 3326251) (lf 129752305074196) (lf 1171595)) (node (lf 8560118005452542083208) (lf 1135014320561684532) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1794187) (lf 6862945485923151052828) (lf 1794187) (lf 1794187)) (node (lf 16040943787) (lf 1112485875318915098) (lf 16040943787) (lf 16040943787))) (node (node (lf 18143619751945) (lf 3424615) (lf 127554087092256) (lf 18143619751945)) (node (lf 62126769446957) (lf 123158389456992) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882121) (lf 756691601769955358) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023651) (lf 9126903816) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165851) (lf 15302418532) (lf 130853695766576) (lf 52229017165851)) (node (lf 12953526453) (lf 117658348077086) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479638) (lf 1116988373152940076) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980599003) (lf 936833390257324044) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597587) (lf 3318163) (lf 96766553096206) (lf 1597587)) (node (lf 1026913085091496068) (lf 954855489308098600) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115288670369) (lf 15033303136) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 1026937270790029396) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 3522871) (lf 7969714100451206758426) (lf 1204243)) (node (lf 26941055131661) (lf 963875882702389312) (lf 26941055131661) (lf 26941055131661)) (node (lf 15034097864) (lf 1026906483658686492) (lf 15034097864) (lf 15034097864)) (node (lf 1957999) (lf 891811143516471332) (lf 1957999) (lf 1957999))) (node (node (lf 119307817394325) (lf 3408249) (lf 8707628904894762926116) (lf 119307817394325)) (node (lf 1482931) (lf 126453166243942) (lf 1482931) (lf 1482931)) (node (lf 136904298930391) (lf 9150539910550412492830) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566549) (lf 693629115579973640) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 837753102903230488) (lf 114362497499206) (lf 105014032031887)) (node (lf 11585104749883086422042) (lf 126455112319016) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555800657) (lf 1117009263874179116) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050875) (lf 765702099425329164) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 84672327663636) (lf 4764803079)) (node (lf 15503515783) (lf 9329049644) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575462789314) (lf 5829873772398985314328) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 57731273269289) (lf 1035953266137808996) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83418980840616371656237074) (lf 3342663) (lf 108861986488346) (lf 83418980840616371656237074)) (node (lf 91277957943850287122169894) (lf 954873081494143048) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308436063486623764) (lf 9150422815860589019164) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139654017630382) (lf 16577708126) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 32437673615379) (lf 3408255) (lf 1062939679261425700) (lf 32437673615379)) (node (lf 9002839869819446395028) (lf 85772107743256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8265118743802991411352) (lf 7822257249148155150376) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1040503) (lf 114358336749576) (lf 1040503) (lf 1040503))) (node (node (lf 53328528793625) (lf 1143997877564981272) (lf 127557845188696) (lf 53328528793625)) (node (lf 16980123829) (lf 16643981356) (lf 16980123829) (lf 16980123829)) (node (lf 141302345490593) (lf 1144050653250650156) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358887647) (lf 96763197653004) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9740205152082650513412) (lf 3408159) (lf 738671708923527188) (lf 9740205152082650513412)) (node (lf 97318121824393) (lf 1144021519413788718) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 9150593950447406153752) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 135801497583628) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822230220957885309060) (lf 3244383) (lf 7969732118148251156512) (lf 7822230220957885309060)) (node (lf 131403384938639) (lf 1117009265149542484) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 9371909845535072895004) (lf 122610110881991) (lf 122610110881991)) (node (lf 70926084153393) (lf 135804584968284) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 18143888236557) (lf 13087653934) (lf 891806190882308138) (lf 18143888236557)) (node (lf 1564823) (lf 105563585773596) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 8486466136592473571368) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238745) (lf 720657306387382284) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123708011454623) (lf 1008913529384468508) (lf 140753327095916) (lf 123708011454623)) (node (lf 8523341883) (lf 136351925076026) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 7822320309438543102010) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808609) (lf 972891874627551244) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1138821) (lf 141304358969537) (lf 666610816350584846) (lf 1138821)) (node (lf 55528894308389) (lf 86870747643934) (lf 1153051255569743964) (lf 55528894308389)) (node (lf 96718788228421268019740704) (lf 136353669906516) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1099008067021611172) (lf 954873079682203720) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1206988891270258692) (lf 3178801) (lf 972858889547218964) (lf 1206988891270258692)) (node (lf 32438747504683) (lf 900822189384204346) (lf 32438747504683) (lf 32438747504683)) (node (lf 893009) (lf 8264898035527627112476) (lf 893009) (lf 893009)) (node (lf 1941613) (lf 1112511164086730778) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107210772) (lf 3260783) (lf 972865486616985632) (lf 84628054252200188107210772)) (node (lf 11216124835161333678124) (lf 1135030264486920288) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526426865737) (lf 9297915704756752678942) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056403) (lf 1152996279987568648) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915351) (lf 1597552) (lf 8781587024572645507120) (lf 52228882915351)) (node (lf 12953526441) (lf 136350046027806) (lf 12953526441) (lf 12953526441)) (node (lf 1144036915530088606) (lf 954865381221548076) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114816699) (lf 1062934181702746124) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 872488965) (lf 3383707) (lf 122055320911886) (lf 872488965)) (node (lf 1368103) (lf 92368305782824) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 15301738596) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 1117009263874408532) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3522875) (lf 7969732114849716273178) (lf 14161191059)) (node (lf 59926403964941) (lf 1026926277485690944) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698586323) (lf 1134992876326191132) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 12013928496) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715631349897) (lf 3506553) (lf 114360215797796) (lf 101715631349897)) (node (lf 1482805) (lf 1144040758518464614) (lf 1482805) (lf 1482805)) (node (lf 136903762043033) (lf 1116979577060458526) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980582645) (lf 6272631650169745866760) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365592719) (lf 954846693215076376) (lf 127556637229126) (lf 122608365592719)) (node (lf 12550758555) (lf 139649252048936) (lf 12550758555) (lf 12550758555)) (node (lf 70925010313249) (lf 117655261069356) (lf 70925010313249) (lf 70925010313249)) (node (lf 17249050861) (lf 90166127788044) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 10134560903) (lf 3326223) (lf 8191048004439824875540) (lf 10134560903)) (node (lf 57727649128485) (lf 138547794247724) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575395639430) (lf 864774695634173976) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738633) (lf 1135033558256975974) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117108257235091) (lf 3490133) (lf 127553684439066) (lf 117108257235091)) (node (lf 97318524510351) (lf 1035937874786959432) (lf 97318524510351) (lf 97318524510351)) (node (lf 134154915848402) (lf 864776897878818844) (lf 134154915848402) (lf 134154915848402)) (node (lf 62129856946225) (lf 16577822828) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 87421711769747) (lf 3342721) (lf 792726999079977002) (lf 87421711769747)) (node (lf 417815) (lf 105563317338136) (lf 417815) (lf 417815)) (node (lf 14967070931) (lf 8486403086197690269736) (lf 14967070931) (lf 14967070931)) (node (lf 2089207) (lf 127552476479496) (lf 2089207) (lf 2089207))) (node (node (lf 53330676293657) (lf 85771235459100) (lf 14898937948) (lf 53330676293657)) (node (lf 138551351525556) (lf 123156980039726) (lf 138551351525556) (lf 138551351525556)) (node (lf 141302345375905) (lf 900815590502498350) (lf 141302345375905) (lf 141302345375905)) (node (lf 140203773386943) (lf 13288128524) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 92919001325703) (lf 3277089) (lf 8560054943508725055508) (lf 92919001325703)) (node (lf 97318121808009) (lf 954862086377865268) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668971721) (lf 9150611964845915668504) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 2023436) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5838725143) (lf 3342687) (lf 7969759139746015428640) (lf 5838725143)) (node (lf 8781442908838841073806) (lf 1144030866671910996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976533143) (lf 9371954881531346681884) (lf 122609976533143) (lf 122609976533143)) (node (lf 111225898279995991730552880) (lf 1112516666208354398) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 51129237069837) (lf 13087752250) (lf 8707836073776157229098) (lf 51129237069837)) (node (lf 2023575) (lf 123155772080156) (lf 2023575) (lf 2023575)) (node (lf 1576329145255452758) (lf 8486529186987256873000) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 136904835801273) (lf 972858889278226444) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 864779649745649816) (lf 1116978478823964700) (lf 8191327260602071187536) (lf 864779649745649816)) (node (lf 12953575583) (lf 126456722931776) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520101) (lf 9150539925943575281722) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023611969) (lf 1062968266563715084) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1138823) (lf 141304224555201) (lf 84671925010446) (lf 1138823)) (node (lf 125905424130211) (lf 92368305225768) (lf 125905424130211) (lf 125905424130211)) (node (lf 17248559295) (lf 125358687682646) (lf 17248559295) (lf 17248559295)) (node (lf 108203214782563847118569510) (lf 9150611991234194735176) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 148437157003279) (lf 3375413) (lf 1071938082557362196) (lf 148437157003279)) (node (lf 102816082649251) (lf 102263910432826) (lf 102816082649251) (lf 102816082649251)) (node (lf 892941) (lf 9150341751067296202780) (lf 892941) (lf 892941)) (node (lf 68726792429613) (lf 936847139521822752) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88520954929301) (lf 3441009) (lf 1044923081460252704) (lf 88520954929301)) (node (lf 105564995961000) (lf 125353654616164) (lf 105564995961000) (lf 105564995961000)) (node (lf 103971162662587912732344344) (lf 86868935147550) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1728691) (lf 5903624711100845686792) (lf 1728691) (lf 1728691))) (node (node (lf 88521357615247) (lf 16913031292) (lf 1044931877553274928) (lf 88521357615247)) (node (lf 16711622825) (lf 95668786282536) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329693) (lf 1135009369000722476) (lf 70925010329693) (lf 70925010329693)) (node (lf 2072701) (lf 10737680396) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 8560181040999756775438) (lf 2483134469)) (node (lf 11342766243) (lf 95666840125484) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 136354877866086) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 9372062998708729348180) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7748434236364146507923) (lf 3440961) (lf 93468823470106) (lf 7748434236364146507923)) (node (lf 59926403915789) (lf 105562445316160) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569875) (lf 9150368772665060474908) (lf 14698569875) (lf 14698569875)) (node (lf 13503584177088541540398) (lf 13289021510) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 127554355527716) (lf 6789122479188201341064)) (node (lf 93091568007182266614972436) (lf 138551552344176) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136903762026697) (lf 837761893560320040) (lf 136903762026697) (lf 136903762026697)) (node (lf 16980549861) (lf 8560027915313891016712) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140627843104910) (lf 1026904287253135384) (lf 118761215164496) (lf 8191210140627843104910)) (node (lf 9224227823600260169882) (lf 12885426220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010214945) (lf 1135030259721961516) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023726687) (lf 972870983906312204) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 87970862596116) (lf 11208351879)) (node (lf 89464347826477860678582308) (lf 954858787842981934) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 44535120453641) (lf 1026904284635430936) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642281) (lf 1135043453861691504) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117108525703317) (lf 3539287) (lf 7969930273233320935450) (lf 117108525703317)) (node (lf 105015240155279) (lf 1144024265844047944) (lf 105015240155279) (lf 105015240155279)) (node (lf 134154915848340) (lf 9298059818845317169180) (lf 134154915848340) (lf 134154915848340)) (node (lf 70926084202577) (lf 17181892736) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 120409073901723) (lf 13087506460) (lf 108863060230186) (lf 120409073901723)) (node (lf 1564857) (lf 136349643374616) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 7896161319033439420456) (lf 16846119067) (lf 16846119067)) (node (lf 66528306077785) (lf 8560181037701221892104) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10625756967207516225564) (lf 878300893853155356) (lf 17180917852) (lf 10625756967207516225564)) (node (lf 138551351476380) (lf 109963242962996) (lf 138551351476380) (lf 138551351476380)) (node (lf 1153045214162190496) (lf 9371900848231422787630) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 9445881518900173848766) (lf 14898937868) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110512261111941) (lf 3408169) (lf 792714904452071444) (lf 110512261111941)) (node (lf 128104447385737) (lf 1026927929504596020) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874766045382) (lf 7084261378811794538524) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117020816129196200) (lf 12013240332) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14429659287) (lf 3309923) (lf 792721501521838112) (lf 14429659287)) (node (lf 1450033) (lf 1035945575126450262) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 9150620974244193681436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007699) (lf 1071984266676387944) (lf 1007699) (lf 1007699))) (node (node (lf 51129237020685) (lf 13423370312) (lf 8707863095373921501226) (lf 51129237020685)) (node (lf 3825639465) (lf 136349911810076) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 9150620980841263448104) (lf 140202833862875) (lf 140202833862875)) (node (lf 9187586568371679461560) (lf 1071938082556772364) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2885984291) (lf 1144000076588236828) (lf 1153035862406824016) (lf 2885984291)) (node (lf 17114325179) (lf 139650862661696) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132963) (lf 1035930176393625658) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889525345) (lf 127550328897548) (lf 70926889525345) (lf 70926889525345)))))) (node (node (node (node (node (lf 155653) (lf 70926620958785) (lf 1153043558988234764) (lf 155653)) (node (lf 11476983971) (lf 837756401438113822) (lf 1071975465952706648) (lf 11476983971)) (node (lf 70922862583841) (lf 13422690376) (lf 70922862583841) (lf 70922862583841)) (node (lf 134705812644005) (lf 1144016568390123578) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7379454317793297612932) (lf 3244331) (lf 9932865556) (lf 7379454317793297612932)) (node (lf 6789194545579406164104) (lf 1116991672963498036) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794243) (lf 9371657643955939688476) (lf 1794243) (lf 1794243)) (node (lf 15906726059) (lf 140754065293324) (lf 15906726059) (lf 15906726059))) (node (node (lf 14429642887) (lf 3539301) (lf 114359947362336) (lf 14429642887)) (node (lf 62126769446959) (lf 1144031962425442390) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106603545) (lf 9298275991627431346204) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007251) (lf 720650709317550088) (lf 2007251) (lf 2007251))) (node (node (lf 87971467575444) (lf 15033524320) (lf 122057602613296) (lf 87971467575444)) (node (lf 8120705081) (lf 98966650126366) (lf 8120705081) (lf 8120705081)) (node (lf 122610245099679) (lf 9372062974519473537064) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523833403) (lf 792718200033984524) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335435) (lf 1157564758855778496) (lf 93468018163726) (lf 1335435)) (node (lf 125906229436549) (lf 864783496760524840) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953460897) (lf 139652339056726) (lf 12953460897) (lf 12953460897)) (node (lf 131407277777063) (lf 9298276015816687157320) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95667109314694) (lf 3359031) (lf 6272613645666841002010) (lf 95667109314694)) (node (lf 1053944578863022218) (lf 900825487919087680) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15034097864) (lf 900805692213264412) (lf 15034097864) (lf 15034097864)) (node (lf 16913375466) (lf 1112518861070893088) (lf 16913375466) (lf 16913375466))) (node (node (lf 119307280507017) (lf 3424627) (lf 93469494558756) (lf 119307280507017)) (node (lf 12886352040) (lf 1135032463510175844) (lf 12886352040) (lf 12886352040)) (node (lf 136903762043093) (lf 9297942726354516951070) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121131093) (lf 8559955857719852957704) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326799) (lf 756688309610414104) (lf 8781650074967428808752) (lf 122606352326799)) (node (lf 11584834533905444192282) (lf 116559507521576) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 70925010329681) (lf 1008922871206674476) (lf 70925010329681) (lf 70925010329681)) (node (lf 14020088513050675347548) (lf 1062937480237678604) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 90169886703749) (lf 3260685) (lf 5903651739295679725588) (lf 90169886703749)) (node (lf 15503515811) (lf 123154631229484) (lf 15503515811) (lf 15503515811)) (node (lf 118210990497927) (lf 138555109113976) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129454243881) (lf 9372081014206750490710) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46732801187861) (lf 3227975) (lf 792718202986954778) (lf 46732801187861)) (node (lf 61026184060943) (lf 1135014321366990912) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262711230546) (lf 8264979100320919928860) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139654017663206) (lf 16577658968) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7969822190145161560200) (lf 3539325) (lf 8707836070477622345764) (lf 7969822190145161560200)) (node (lf 12148056213) (lf 1144050657881211000) (lf 12148056213) (lf 12148056213)) (node (lf 136904298930329) (lf 7822203205952626606120) (lf 136904298930329) (lf 136904298930329)) (node (lf 16443416757) (lf 7969786148149640167432) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342749213) (lf 1116976279800709144) (lf 130855843250256) (lf 35736342749213)) (node (lf 16980074677) (lf 15301640236) (lf 16980074677) (lf 16980074677)) (node (lf 123710025179297) (lf 138546787516460) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304358985967) (lf 11811553292) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 8781370836397368541204) (lf 40134926082057)) (node (lf 97318121824421) (lf 107214061568046) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 8265006119719660945432) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608659657) (lf 98416625664012) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7822230220957885309074) (lf 3244381) (lf 1153006175592874010) (lf 7822230220957885309074)) (node (lf 105015105904783) (lf 1035944475614822484) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511405016791359471638) (lf 8265105201110486532124) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 70926084186193) (lf 1062963873282097232) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 8043618172539877081226) (lf 1138732) (lf 127554758180906) (lf 8043618172539877081226)) (node (lf 1466535) (lf 95667980976156) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 9298113868637915480104) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643491687329514818043960) (lf 972855590743293964) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123705863954589) (lf 954870333855924252) (lf 130857453863016) (lf 123705863954589)) (node (lf 8523358271) (lf 117660227125306) (lf 8523358271) (lf 8523358271)) (node (lf 15772459235) (lf 1135002771931398190) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841377) (lf 972886377069330444) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 286739) (lf 141304359002337) (lf 5682263785514463297550) (lf 286739)) (node (lf 1351717) (lf 963857191004717086) (lf 1062971565098647644) (lf 1351717)) (node (lf 11806492703664705568816) (lf 125358553464916) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1062977070778040484) (lf 963875880890449984) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1269899) (lf 3457325) (lf 130851816718356) (lf 1269899)) (node (lf 8560118009301034123400) (lf 1144013270727770164) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925259) (lf 7379454319987958022172) (lf 1925259) (lf 1925259)) (node (lf 15772442795) (lf 16577151002) (lf 15772442795) (lf 15772442795))) (node (node (lf 48930482233365) (lf 3309929) (lf 129753110380576) (lf 48930482233365)) (node (lf 62126769446953) (lf 1117015862219309152) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106505241) (lf 7379454321087469649950) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023635) (lf 972852292208394248) (lf 2023635) (lf 2023635))) (node (node (lf 18144022421519) (lf 15436177510) (lf 140749300564016) (lf 18144022421519)) (node (lf 12416622761) (lf 123155906297886) (lf 12416622761) (lf 12416622761)) (node (lf 1008928926708973726) (lf 1135002771930857516) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16980598971) (lf 972862187813158924) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597603) (lf 3416479) (lf 7969786151448175050766) (lf 1597603)) (node (lf 8412526037914533249156) (lf 963862688562855976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197695665) (lf 136354475212896) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394310) (lf 1035944470044786772) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812111379) (lf 3359035) (lf 720660608948895770) (lf 1812111379)) (node (lf 59926672416811) (lf 963877535526600768) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 1035913683047645212) (lf 1728595) (lf 1728595)) (node (lf 69826572574823) (lf 135800692637732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101715094446217) (lf 3424633) (lf 792723700545093668) (lf 101715094446217)) (node (lf 1532083) (lf 126456924340326) (lf 1532083) (lf 1532083)) (node (lf 123709622509721) (lf 9298113863140357341214) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566517) (lf 87970057289736) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218076303) (lf 864774700667502616) (lf 118760544075846) (lf 122606218076303)) (node (lf 94905178124557991190806554) (lf 11275206696) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 70925010313305) (lf 1135023662652096556) (lf 70925010313305) (lf 70925010313305)) (node (lf 16980599021) (lf 792723697592205324) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4764852231) (lf 3244303) (lf 7674539170375017906196) (lf 4764852231)) (node (lf 1384489) (lf 13087146028) (lf 1384489) (lf 1384489)) (node (lf 963880284776317062) (lf 7084252369413516525592) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642341) (lf 9150621013826612281444) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83418980840614172431630340) (lf 3375445) (lf 114359544709146) (lf 83418980840614172431630340)) (node (lf 91277957943850287122137102) (lf 963880280748900424) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308438262711230484) (lf 9297996768450533867548) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1144045712696983726) (lf 15570722920) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1270031589472165906) (lf 3441023) (lf 1153011673151012900) (lf 1270031589472165906)) (node (lf 516153) (lf 92369177608216) (lf 516153) (lf 516153)) (node (lf 9150593986187843240088) (lf 837761897184313384) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 974951) (lf 118756383326216) (lf 974951) (lf 974951))) (node (node (lf 53330676293663) (lf 711654512359882780) (lf 129756868477016) (lf 53330676293663)) (node (lf 16980123805) (lf 16912449580) (lf 16980123805) (lf 16980123805)) (node (lf 141302345441489) (lf 1144052852273938476) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358887615) (lf 999895880608120844) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 79791760605869319544422404) (lf 3440927) (lf 8560027921910960783380) (lf 79791760605869319544422404)) (node (lf 128104984289447) (lf 864790093830291508) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614601) (lf 9371954879332323426328) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 417804) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 3277151) (lf 738678305993293856) (lf 1237015)) (node (lf 131404458745999) (lf 1135023663659057236) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311441649815) (lf 1008892085954936860) (lf 119311441649815) (lf 119311441649815)) (node (lf 111225898279995991999184976) (lf 135805256138844) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 51129505521691) (lf 12080734260) (lf 7969930282029413957674) (lf 51129505521691)) (node (lf 2023615) (lf 109961632350236) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 9150548923247225389096) (lf 53332690001951) (lf 53332690001951)) (node (lf 136905641107641) (lf 738671705165299724) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 123705863938201) (lf 1026927927893983260) (lf 1062958370959097926) (lf 123705863938201)) (node (lf 8523341871) (lf 138550948364346) (lf 8523341871) (lf 8523341871)) (node (lf 15772442787) (lf 9298059835337991585850) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808577) (lf 118753430536204) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1204357) (lf 141304358772929) (lf 8559955861018387841038) (lf 1204357)) (node (lf 55528894341157) (lf 1116979578335592478) (lf 8707908159957497610334) (lf 55528894341157)) (node (lf 11806492703664302850080) (lf 138552693194836) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1892455) (lf 9298113886230101524552) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3211569) (lf 8707836061681529323540) (lf 1171471)) (node (lf 32438747488291) (lf 954865384912748602) (lf 32438747488291) (lf 32438747488291)) (node (lf 663565) (lf 8412471988117571960860) (lf 663565) (lf 663565)) (node (lf 68727060930661) (lf 1112485875721568288) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 84628054252196339615170568) (lf 3285391) (lf 8707836068278599090208) (lf 84628054252196339615170568)) (node (lf 11216124835161333678120) (lf 1144037459983581280) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 66526426865689) (lf 954849988058644510) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056371) (lf 5460875831733246869512) (lf 2056371) (lf 2056371))) (node (node (lf 52228882915343) (lf 16644137080) (lf 972874282710007856) (lf 52228882915343)) (node (lf 12953526425) (lf 138549069316126) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 963872580610506796) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 738678302235164684) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 127552879132686) (lf 1409359877)) (node (lf 3154452519) (lf 107213658914856) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 136354743648356) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 1135023662652325972) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3350935) (lf 738675007458410522) (lf 10403111059)) (node (lf 26941055082509) (lf 1026927930309902400) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1144000075715149852) (lf 14295916691) (lf 14295916691)) (node (lf 1648386740367253606) (lf 1112507867028193328) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 119307817394313) (lf 3539321) (lf 118758262374436) (lf 119307817394313)) (node (lf 31339638464533) (lf 136348770959472) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622493385) (lf 1134993975838375966) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712114405) (lf 90169080578056) (lf 16712114405) (lf 16712114405))) (node (node (lf 7010483411371519295630) (lf 954870333587488792) (lf 129755660517446) (lf 7010483411371519295630)) (node (lf 16845856939) (lf 11677319212) (lf 16845856939) (lf 16845856939)) (node (lf 70925010280529) (lf 1117010363385823276) (lf 70925010280529) (lf 70925010280529)) (node (lf 16980549869) (lf 1062939679260966924) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11208302727) (lf 3178773) (lf 8559982885914686996500) (lf 11208302727)) (node (lf 57727112224777) (lf 138551552344108) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 900803493190008856) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 1144040757645934694) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117108525670547) (lf 3359063) (lf 129752707727386) (lf 117108525670547)) (node (lf 131403519221931) (lf 109960491827272) (lf 131403519221931) (lf 131403519221931)) (node (lf 118761551708308) (lf 8486403079600620503068) (lf 118761551708308) (lf 118761551708308)) (node (lf 70926084202601) (lf 15973376110) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 102815008792731) (lf 10201686040) (lf 8191147095726255112234) (lf 102815008792731)) (node (lf 516135) (lf 109961363914776) (lf 516135) (lf 516135)) (node (lf 16846151899) (lf 9150485872852442087464) (lf 16846151899) (lf 16846151899)) (node (lf 2023655) (lf 129751499767816) (lf 2023655) (lf 2023655))) (node (node (lf 10625612834976808796184) (lf 107212853051420) (lf 15570108508) (lf 10625612834976808796184)) (node (lf 1135012671697354908) (lf 126455514972206) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1153045214564909216) (lf 8265096203806836424750) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445881521099734106334) (lf 13959299084) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110511187370119) (lf 3326241) (lf 96766955749396) (lf 110511187370119)) (node (lf 128104984289445) (lf 963869285632622644) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311039013001) (lf 1035911484695953432) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835670185) (lf 108863664209932) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893331) (lf 3375457) (lf 765699903757565984) (lf 10268893331)) (node (lf 8781505959783715651726) (lf 1008923973604081750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798002144061571270) (lf 1026906484464451612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 111225898279994892218925104) (lf 1112519964743286878) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 18143888187405) (lf 12886040640) (lf 1044928579018391594) (lf 18143888187405)) (node (lf 9076653869361316282518) (lf 125354795368476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1576312652513853470) (lf 1026913081534218280) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 9445854497302812360920) (lf 81370034634764) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1008911880453079196) (lf 1116999920441557020) (lf 9445705857616602398800) (lf 1008911880453079196)) (node (lf 17114341567) (lf 12885819456) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971941) (lf 9298113878533520130106) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889590897) (lf 1071975465952673804) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1204359) (lf 141303956119745) (lf 693632414114856974) (lf 1204359)) (node (lf 125906229436579) (lf 107213658357800) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691323553) (lf 126458199326806) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777123) (lf 9150620998433449492552) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1215997190170861574) (lf 3391797) (lf 1153002877057990676) (lf 1215997190170861574)) (node (lf 129204361715875) (lf 1116994971498381370) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712209) (lf 9297915703657241051164) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 1112507865954451488) (lf 7315693613) (lf 7315693613))) (node (node (lf 84122774184073) (lf 3457393) (lf 1062937480238170144) (lf 84122774184073)) (node (lf 105564995961000) (lf 125357412712548) (lf 105564995961000) (lf 105564995961000)) (node (lf 103972048137830297584074776) (lf 1116979577059901470) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9224480056518695862450) (lf 6051198663690790535176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282395) (lf 17046790270) (lf 1062946276331192368) (lf 105014166282395)) (node (lf 16711622809) (lf 98967321215016) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051105) (lf 1144016568389681196) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889492573) (lf 891800691847462924) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 936826793993306126) (lf 2483200005)) (node (lf 11745435815) (lf 107214463729708) (lf 11745435815) (lf 11745435815)) (node (lf 1468229559387750471) (lf 138553901154406) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 57731273498697) (lf 9372081013107238862932) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 3522881) (lf 7969759136447480545306) (lf 1220629)) (node (lf 11068532859376786243596) (lf 107215269527616) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8043744303020015894674) (lf 9297942725255005323292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1648386740300070958) (lf 16577511494) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 7969714099905612644488) (lf 3391869) (lf 129753378816036) (lf 7969714099905612644488)) (node (lf 12416622757) (lf 139647305891952) (lf 12416622757) (lf 12416622757)) (node (lf 119311307448473) (lf 954855485616783400) (lf 119311307448473) (lf 119311307448473)) (node (lf 16980549845) (lf 8707601867903835865096) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843072142) (lf 1035911486507892760) (lf 13959397456) (lf 8191210140627843072142)) (node (lf 12953542837) (lf 13422362668) (lf 12953542837) (lf 12953542837)) (node (lf 106390194929471084095537232) (lf 1144037459110920236) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 69827243663455) (lf 93464662720524) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 720657310414012436) (lf 13355835527)) (node (lf 89464347790445215167578120) (lf 963865987097739310) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 57730333745223) (lf 83570400264216) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129453998121) (lf 1144050653250650224) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 99516071190661) (lf 3227993) (lf 972862188082102298) (lf 99516071190661)) (node (lf 131404458762415) (lf 963886877818667092) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 8265096193911231774748) (lf 1761367) (lf 1761367)) (node (lf 70926084202545) (lf 1112507868504588358) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6862900449933387776138) (lf 10604339230) (lf 114360618450986) (lf 6862900449933387776138)) (node (lf 1515687) (lf 138548666662936) (lf 1515687) (lf 1515687)) (node (lf 1126021967331868826) (lf 8265096200508301541416) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926621024345) (lf 8707836055084459556872) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10625756967207516225560) (lf 864776899690758172) (lf 127558247841886) (lf 10625756967207516225560)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 963865985285799982) (lf 1859683) (lf 1859683)) (node (lf 9408965512754617893054) (lf 15570108428) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 8191147083631627206676) (lf 110512261243017)) (node (lf 101716705222793) (lf 1035926879670681652) (lf 101716705222793) (lf 101716705222793)) (node (lf 972891882211819656) (lf 7895918118056491204636) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1117020815994978472) (lf 16576643084) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10671546515) (lf 3375461) (lf 8191147090228696973344) (lf 10671546515)) (node (lf 26941189365801) (lf 117657073221718) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 9298194926834138529820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 1112519965414375528) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397525) (lf 14228217940) (lf 8707908131370195288106) (lf 88521223397525)) (node (lf 3825639449) (lf 138548935098396) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195679) (lf 1116985074618597416) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445854497302006923448) (lf 1153002877057400844) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6644129827) (lf 756691608145297438) (lf 9445732879214366670928) (lf 6644129827)) (node (lf 12819226783) (lf 117661166649416) (lf 12819226783) (lf 12819226783)) (node (lf 128108474425509) (lf 9150620990736868098106) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889525313) (lf 129749620588556) (lf 70926889525313) (lf 70926889525313)))))) (node (node (node (node (node (lf 286725) (lf 70926084087873) (lf 1062977062656868364) (lf 286725)) (node (lf 15235080355) (lf 864777999202385950) (lf 1153040260453335128) (lf 15235080355)) (node (lf 35737953509409) (lf 136352864600136) (lf 35737953509409) (lf 35737953509409)) (node (lf 134706081079461) (lf 9298276008120105762874) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900812294652502150) (lf 3260715) (lf 122055723565076) (lf 900812294652502150)) (node (lf 8560118009301034123428) (lf 1116999922052169780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925315) (lf 756690502258327580) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 1112477078420455438) (lf 16040943843) (lf 16040943843))) (node (node (lf 7895918115861830975622) (lf 3359079) (lf 10738171936) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 1026943869671735392) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769431) (lf 9372062967922403770396) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007219) (lf 738665108095467528) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 15033983072) (lf 127555160834096) (lf 1302559)) (node (lf 8120639529) (lf 102265185058846) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612319) (lf 9372080988917983051816) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114833147) (lf 10334978060) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597579) (lf 1157563659344150720) (lf 7969759129850410778638) (lf 1597579)) (node (lf 810740302977712260) (lf 878307491728326696) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 17248559281) (lf 125359358771296) (lf 17248559281) (lf 17248559281)) (node (lf 128108608413863) (lf 9372081006510169096264) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95668115988618) (lf 3408183) (lf 6493974574551758274586) (lf 95668115988618)) (node (lf 8633913991695749628042) (lf 954868683447631936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712328) (lf 954848888547016732) (lf 1712328) (lf 1712328)) (node (lf 138554371817700) (lf 1112519960582537248) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 88520954912905) (lf 3252619) (lf 7969759141945038684196) (lf 88520954912905)) (node (lf 434227) (lf 1144039659006836836) (lf 434227) (lf 434227)) (node (lf 119311441764505) (lf 8265006123018195828766) (lf 119311441764505) (lf 119311441764505)) (node (lf 8121131061) (lf 8707529810309797806088) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365609119) (lf 83572212203544) (lf 8781695110963702595632) (lf 122608365609119)) (node (lf 11585104751532957909034) (lf 117659019165736) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332689952801) (lf 1035944469373550636) (lf 53332689952801) (lf 53332689952801)) (node (lf 14020102025498824900700) (lf 1071944679626637324) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 1105927) (lf 3293453) (lf 6051225691885624573972) (lf 1105927)) (node (lf 11745419399) (lf 123158389325868) (lf 11745419399) (lf 11745419399)) (node (lf 127007083520135) (lf 139654620758136) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500755017) (lf 1035951067114553440) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83417800140907063963435012) (lf 3260743) (lf 8191147086930162090010) (lf 83417800140907063963435012)) (node (lf 61026049810447) (lf 1144019867797536832) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544200349672429731860) (lf 8486340029205837201436) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 131407344877742) (lf 1466460) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269787) (lf 3359103) (lf 999889283538714660) (lf 1269787)) (node (lf 16443154597) (lf 1144052853146370172) (lf 16443154597) (lf 16443154597)) (node (lf 136903761928345) (lf 9297942731852075089960) (lf 136903761928345) (lf 136903761928345)) (node (lf 9298276040562678857908) (lf 792708307382304776) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53328528793629) (lf 1134990678310223896) (lf 14496268376) (lf 53328528793629)) (node (lf 16980074653) (lf 15435874348) (lf 16980074653) (lf 16980074653)) (node (lf 141302345490641) (lf 139646433361964) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358985951) (lf 891809487940616204) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9740061028098481635332) (lf 3277083) (lf 9445453623052120358932) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 1116988374428614702) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 963853890657894424) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608659625) (lf 135800021008396) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822230218758660702340) (lf 3162463) (lf 8707863086577828479002) (lf 7822230218758660702340)) (node (lf 131404458746027) (lf 116557561593940) (lf 131404458746027) (lf 131404458746027)) (node (lf 122610110882003) (lf 963856089681149980) (lf 122610110882003) (lf 122610110882003)) (node (lf 70926084186161) (lf 1071971072536854608) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1286173) (lf 1597484) (lf 129753781469226) (lf 1286173)) (node (lf 1466519) (lf 98966515908636) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441811996) (lf 9371900844932887904296) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 113643749955258445145505848) (lf 78071499702284) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 106113677910169) (lf 963856091493089308) (lf 140753058660456) (lf 106113677910169)) (node (lf 4228341807) (lf 123157785346106) (lf 4228341807) (lf 4228341807)) (node (lf 15369789603) (lf 9298276001523035996206) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841345) (lf 108857825738764) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1161947396767268868) (lf 141304359002305) (lf 5903624714399380570126) (lf 1161947396767268868)) (node (lf 29140078370853) (lf 1008893187278503966) (lf 1153043558988234844) (lf 29140078370853)) (node (lf 11806492703664705568800) (lf 126458065109076) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1099005867797004452) (lf 1116998268758130752) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1400971) (lf 3359023) (lf 891794096254402580) (lf 1400971)) (node (lf 8560118009301034107016) (lf 1144021519816441908) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128657491771530) (lf 7822176177757792567324) (lf 128657491771530) (lf 128657491771530)) (node (lf 16846250155) (lf 98416626204698) (lf 16846250155) (lf 16846250155))) (node (node (lf 48929945329673) (lf 3162479) (lf 130852622024736) (lf 48929945329673)) (node (lf 11215908654132681343016) (lf 1117015865977405536) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 66526426882073) (lf 756691606333358110) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023603) (lf 74772964802568) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165847) (lf 15436636262) (lf 8191246178216592326704) (lf 52229017165847)) (node (lf 12416622745) (lf 125354929586206) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621479582) (lf 954862082686615596) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17114816747) (lf 84668569567244) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 8191147080333092323342) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 1008898684836642856) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197630113) (lf 138553498501216) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394278) (lf 9150621005030519259220) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 3391803) (lf 8560009910810986151962) (lf 10134659219)) (node (lf 24741897609229) (lf 1008911878976176192) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 85769423519772) (lf 5839167571) (lf 5839167571)) (node (lf 62129856897071) (lf 16577282090) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 119307280490633) (lf 3449251) (lf 8707655926492527198244) (lf 119307280490633)) (node (lf 1466531) (lf 1117019160754192486) (lf 1466531) (lf 1466531)) (node (lf 136903762043081) (lf 1035914783230836766) (lf 136903762043081) (lf 136903762043081)) (node (lf 7852564565) (lf 8707583853505326350344) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365592731) (lf 878307490654584856) (lf 13288308806) (lf 122608365592731)) (node (lf 12819325099) (lf 136350717116456) (lf 12819325099) (lf 12819325099)) (node (lf 53332555800609) (lf 1144030862041055276) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304224719085) (lf 11006148620) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3260687) (lf 7969687075554907602964) (lf 4765048839)) (node (lf 57727112241161) (lf 136348770959404) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 8264843990133075312664) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454227529) (lf 1117018059967430756) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 83418980840616371656237060) (lf 3391829) (lf 10335518746) (lf 83418980840616371656237060)) (node (lf 97318524510375) (lf 1008916277022687304) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311307530389) (lf 9371783744745506291740) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946281) (lf 16577790056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1270046982769180699) (lf 3473791) (lf 96768432144426) (lf 1270046982769180699)) (node (lf 466983) (lf 10200907800) (lf 466983) (lf 466983)) (node (lf 9150562459341049888920) (lf 9150422822457658785832) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 974935) (lf 9127559176) (lf 974935) (lf 974935))) (node (node (lf 35736342732825) (lf 756690508633669660) (lf 130856380121176) (lf 35736342732825)) (node (lf 16980025501) (lf 17046683692) (lf 16980025501) (lf 16980025501)) (node (lf 123709622460577) (lf 837765195719196718) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304358756543) (lf 1044931877552914444) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 9740205152083657170950) (lf 3178785) (lf 93468420816916) (lf 9740205152083657170950)) (node (lf 128104447402121) (lf 878307492533633076) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 8486529178191163850776) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835899593) (lf 1466380) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2080579607) (lf 3293535) (lf 6494019613846566944800) (lf 2080579607)) (node (lf 7010555477762724118670) (lf 1135023667417153620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609976631495) (lf 9150593952646429409308) (lf 122609976631495) (lf 122609976631495)) (node (lf 111225898279995991999184944) (lf 135805524607068) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 15944730714125) (lf 13087703092) (lf 936842187156095018) (lf 15944730714125)) (node (lf 1368215) (lf 116558702215196) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 9150593959243499175976) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956185305) (lf 792714901499052044) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 123708011454621) (lf 85771236016156) (lf 8707908146763358076998) (lf 123708011454621)) (node (lf 8523341855) (lf 117660629778496) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 7896161328929044070458) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023743073) (lf 999917870841004044) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1335429) (lf 141304224751841) (lf 8781316789903305113614) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1134993976845107230) (lf 9445795937305731367006) (lf 88255274378863047984037892)) (node (lf 12953575601) (lf 139652204838996) (lf 12953575601) (lf 12953575601)) (node (lf 61029942616135) (lf 8486529204579442917448) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 148436083138566) (lf 3244337) (lf 1044916484390486036) (lf 148436083138566)) (node (lf 1342097980676988962) (lf 963872584167505978) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 893021) (lf 8486258964412544385052) (lf 893021) (lf 893021)) (node (lf 62129722662957) (lf 16577200160) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 84628054252200188107210760) (lf 3309935) (lf 9445705831228323332128) (lf 84628054252200188107210760)) (node (lf 11216124835161333661736) (lf 1144037463741677664) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 66526963769369) (lf 963857187447603230) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859795) (lf 78074452492296) (lf 1859795) (lf 1859795))) (node (node (lf 86441664369572614550798358) (lf 16644595832) (lf 8781623053369664536624) (lf 86441664369572614550798358)) (node (lf 16711688377) (lf 139648580960286) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051161) (lf 102262098051116) (lf 53332690051161) (lf 53332690051161)) (node (lf 16846119099) (lf 765699900402040844) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 130851414065166) (lf 2483101701)) (node (lf 6912548903) (lf 1116999921246863400) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 138553766936676) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 1144030862041284692) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3375425) (lf 8707601877799440515098) (lf 14161207443)) (node (lf 59926672416805) (lf 1035933476740448320) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698602707) (lf 8264925057125391384604) (lf 14698602707) (lf 14698602707)) (node (lf 1648379043718676526) (lf 135801497944112) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 119309428072601) (lf 3187075) (lf 11006607396) (lf 119309428072601)) (node (lf 11363716797751741530148) (lf 136352529055856) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 136904298930389) (lf 1144001175227334686) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712114389) (lf 7674584199774221926408) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191075032088930599054) (lf 963853892469833752) (lf 130855172161606) (lf 8191075032088930599054)) (node (lf 16845856923) (lf 12080021548) (lf 16845856923) (lf 16845856923)) (node (lf 53332287299617) (lf 1135024762163740716) (lf 53332287299617) (lf 53332287299617)) (node (lf 1153060609606975724) (lf 792726996127137804) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13355786375) (lf 3195157) (lf 8781343814799604269076) (lf 13355786375)) (node (lf 57727649128457) (lf 139651063988268) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852103) (lf 954846689523761176) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731139051561) (lf 9298276032309361573990) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117110136283283) (lf 3408215) (lf 140747824168986) (lf 117110136283283)) (node (lf 97318524477583) (lf 1117002668079775816) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098997070630109332) (lf 900805694897848348) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129856913489) (lf 16577839214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120407194837147) (lf 13087473688) (lf 8707655929791062081578) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 116558433779736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 9298059825442386935848) (lf 14967070875) (lf 14967070875)) (node (lf 2023639) (lf 130851011411976) (lf 2023639) (lf 2023639))) (node (node (lf 10625756950164884652056) (lf 783712106397941788) (lf 15838576732) (lf 10625756950164884652056)) (node (lf 138551351525532) (lf 11677859886) (lf 138551351525532) (lf 138551351525532)) (node (lf 1153045214564843680) (lf 954858786031042606) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445881521099734106302) (lf 14496235532) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 92919001325701) (lf 3227941) (lf 7674638249566820237332) (lf 92919001325701)) (node (lf 101716168319113) (lf 1008905281906409524) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 9150620972045170425880) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 135802974158860) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10671562903) (lf 3490145) (lf 96767761055776) (lf 10671562903)) (node (lf 8781505959783715618958) (lf 1026938372113596502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571222) (lf 9150611967044938924060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007733) (lf 1153057309192093790) (lf 1007733) (lf 1007733))) (node (node (lf 51129505521685) (lf 13087801408) (lf 1062942977796309034) (lf 51129505521685)) (node (lf 1515577) (lf 126454307012636) (lf 1515577) (lf 1515577)) (node (lf 1576329145255452702) (lf 9150611973642008690728) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 9445854497302812360888) (lf 999880487445102604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1008911880453079192) (lf 1134992877333479452) (lf 999913472794525776) (lf 1008911880453079192)) (node (lf 12819325103) (lf 136352327729216) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418583777378) (lf 9371900854828492554298) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70926889590881) (lf 1153040260453302284) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1335431) (lf 1157564759124410592) (lf 87970459942926) (lf 1335431)) (node (lf 99517145063557) (lf 783718703467708456) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197744817) (lf 14362214486) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643271) (lf 1117002666804641864) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 96217938911367) (lf 3473717) (lf 8560289130689348747284) (lf 96217938911367)) (node (lf 837765199679471754) (lf 1135009370007896122) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7584096337) (lf 9371702679952213475356) (lf 7584096337) (lf 7584096337)) (node (lf 139104127639781) (lf 135800424202272) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 119307280507029) (lf 3482023) (lf 1153009474127757344) (lf 119307280507029)) (node (lf 11879694504) (lf 1117018061242564708) (lf 11879694504) (lf 11879694504)) (node (lf 103972048137830297449857048) (lf 1134993975837818910) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007157) (lf 81372987424776) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326811) (lf 17047249022) (lf 1071953475720151088) (lf 122606352326811)) (node (lf 1531963) (lf 102265856147496) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 109958679560236) (lf 53332690018385) (lf 53332690018385)) (node (lf 14020102025499227619436) (lf 972865486348091404) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 1044913185855602702) (lf 10000343173)) (node (lf 11342766215) (lf 105562444922924) (lf 11342766215) (lf 11342766215)) (node (lf 1468220762355195910) (lf 16643981424) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 57731273498665) (lf 1035945569556414550) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 29139004497941) (lf 3547567) (lf 765696605222682650) (lf 29139004497941)) (node (lf 1433647) (lf 1116998270033264704) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 9371729701549977747484) (lf 1744981) (lf 1744981)) (node (lf 131407411994799) (lf 13960110160) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 891802892347424804) (lf 7969822190145161576596)) (node (lf 12416622741) (lf 139651063988336) (lf 12416622741) (lf 12416622741)) (node (lf 136903762026649) (lf 1116985074618040360) (lf 136903762026649) (lf 136903762026649)) (node (lf 16980549813) (lf 93467615510536) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140077751713934) (lf 1035935126880305176) (lf 122059750096976) (lf 8191210140077751713934)) (node (lf 12953542813) (lf 14227767340) (lf 12953542813) (lf 12953542813)) (node (lf 106390194929471084095537184) (lf 125351842578476) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138711704186634747966) (lf 1044928579017981964) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355901063) (lf 3490073) (lf 8191075026037589147668) (lf 13355901063)) (node (lf 89464347826474012186542088) (lf 1035923581135798318) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 48933166964745) (lf 1116976278525018136) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500509225) (lf 1144052852273938544) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136316053) (lf 3277145) (lf 999883785980575770) (lf 117110136316053)) (node (lf 131403519221903) (lf 1008922874092453972) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232775721031) (lf 954848890426392604) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856716849) (lf 135802974339142) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043492070650799079562) (lf 13087522846) (lf 118758665027626) (lf 8043492070650799079562)) (node (lf 1515671) (lf 86871887822876) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 8486457129393218813992) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955258445950943320) (lf 1044909887320719368) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10625756967207516209176) (lf 900805696709787676) (lf 129757271130206) (lf 10625756967207516209176)) (node (lf 4362592315) (lf 12080513076) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 1008901981559586862) (lf 6913040483) (lf 6913040483)) (node (lf 2105473) (lf 15838576652) (lf 2105473) (lf 2105473)))) (node (node (node (lf 756688309476966532) (lf 3457321) (lf 108861583835156) (lf 756688309476966532)) (node (lf 128105521225897) (lf 1035935128759353396) (lf 128105521225897) (lf 128105521225897)) (node (lf 1044949476249747592) (lf 8264852999531353325596) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 135805256138764) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642899) (lf 3391845) (lf 8560081971703559094304) (lf 14429642899)) (node (lf 62125695688749) (lf 117660831318102) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777753) (lf 1116978477548830748) (lf 1777753) (lf 1777753)) (node (lf 2023669) (lf 1112519965682810988) (lf 2023669) (lf 2023669))) (node (node (lf 10805813403) (lf 14228676692) (lf 108863462883376) (lf 10805813403)) (node (lf 8120639541) (lf 139648446742556) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 1134999473396514856) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 720660604922314764) (lf 2056315) (lf 2056315))) (node (node (lf 11208532131) (lf 86870747086878) (lf 999917870841036888) (lf 11208532131)) (node (lf 17114325167) (lf 123158724870216) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 9298194943326812946490) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889394241) (lf 130849266434060) (lf 70926889394241) (lf 70926889394241)))))) (node (node (node (node (node (lf 155655) (lf 116061638501487749844697152) (lf 1153049056546455564) (lf 155655)) (node (lf 15235113123) (lf 900806796221415454) (lf 9445732883612413182040) (lf 15235113123)) (node (lf 70922862469153) (lf 138551887888456) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008067021611234) (lf 9372062984415078187066) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 900812294652502148) (lf 3309867) (lf 127553281785876) (lf 900812294652502148)) (node (lf 8560081976655523119240) (lf 1135006071473012788) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925339) (lf 6420223628153316507676) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 1112485874916261908) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253401) (lf 3408231) (lf 122056528871456) (lf 1253401)) (node (lf 62125695672361) (lf 123154631360608) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348761) (lf 9372080982320913285148) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056439) (lf 792708304429219848) (lf 2056439) (lf 2056439))) (node (node (lf 18144022454287) (lf 15301959780) (lf 129754184122416) (lf 18144022454287)) (node (lf 8120639513) (lf 109961766567966) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 954858784151683116) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599019) (lf 891797393312530444) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335443) (lf 3195139) (lf 765690008152915982) (lf 1335443)) (node (lf 1026919682362613922) (lf 900812293779554344) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 17248559265) (lf 126458870415456) (lf 17248559265) (lf 17248559265)) (node (lf 131407143526599) (lf 963886876006727764) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 783713206178758790) (lf 3424567) (lf 87971265249306) (lf 783713206178758790)) (node (lf 26941055131685) (lf 954870336271843392) (lf 26941055131685) (lf 26941055131685)) (node (lf 1835217) (lf 1008892084880769052) (lf 1835217) (lf 1835217)) (node (lf 16913375460) (lf 16577232932) (lf 16913375460) (lf 16913375460))) (node (node (lf 101715631349909) (lf 3375481) (lf 765702102780821540) (lf 101715631349909)) (node (lf 483379) (lf 1144039662764933220) (lf 483379) (lf 483379)) (node (lf 123709622509769) (lf 954849989938020382) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566565) (lf 84671522357256) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421577519247) (lf 810731505138958360) (lf 9445795912016963928112) (lf 87421577519247)) (node (lf 11585104751532957909018) (lf 123156577386536) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010329633) (lf 116555749425196) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768237) (lf 1153009474127265804) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 6493947549655459119124) (lf 1006706695)) (node (lf 15503581351) (lf 125357412614188) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 139654889193596) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500754985) (lf 1144037459111051360) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980732527781374738436) (lf 3293511) (lf 8707655920994969059354) (lf 83418980732527781374738436)) (node (lf 91276186993368266130636814) (lf 1144021520621748288) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400632852) (lf 837755300114546716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139654017663150) (lf 2023516) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 32437673631771) (lf 3383707) (lf 1044925280483508260) (lf 32437673631771)) (node (lf 16443154581) (lf 1144052856904466556) (lf 16443154581) (lf 16443154581)) (node (lf 9150593986187843240136) (lf 7379535391378320605224) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 991351) (lf 108860778528776) (lf 991351) (lf 991351))) (node (node (lf 35736342749209) (lf 1135014318682636312) (lf 122060286967896) (lf 35736342749209)) (node (lf 12953493661) (lf 917548) (lf 12953493661) (lf 12953493661)) (node (lf 123710025113761) (lf 1135043453861691436) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358985919) (lf 972874282441244684) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9740205143286557491204) (lf 3293467) (lf 90169885884436) (lf 9740205143286557491204)) (node (lf 128104447402149) (lf 1144009972192886830) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311039013063) (lf 1008889886931681304) (lf 119311039013063) (lf 119311039013063)) (node (lf 136904835915977) (lf 135800423710732) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7822230220957683957892) (lf 3211615) (lf 90170691190816) (lf 7822230220957683957892)) (node (lf 131403384971407) (lf 116561319690324) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 9298122869240100470812) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926084153425) (lf 135804182298712) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 18143888236565) (lf 11678081070) (lf 130853293113386) (lf 18143888236565)) (node (lf 1564839) (lf 102265050841116) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 8265105207707556298792) (lf 1826911) (lf 1826911)) (node (lf 141303956283577) (lf 693635708220506124) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 123705863954585) (lf 1008892087766876188) (lf 130857722298476) (lf 123705863954585)) (node (lf 4228341791) (lf 125356808634426) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 9372080992216517935150) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808625) (lf 1062958370958917644) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1106053) (lf 141304358969569) (lf 81373390077966) (lf 1106053)) (node (lf 55528357437477) (lf 1035914785042776094) (lf 1153049056546455644) (lf 55528357437477)) (node (lf 11806492703664705503264) (lf 14227996756) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1099008066820260004) (lf 9298276011418640646208) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3020136461) (lf 3440943) (lf 8191291198819703324692) (lf 3020136461)) (node (lf 1400875) (lf 864793392365174842) (lf 1400875) (lf 1400875)) (node (lf 761937) (lf 7895963154052764991516) (lf 761937) (lf 761937)) (node (lf 9224444023324234498218) (lf 135800021549082) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 48930482233353) (lf 3211631) (lf 8560181050895361425440) (lf 48930482233353)) (node (lf 11216124826914795126824) (lf 1135030260728823904) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526963769429) (lf 9150341752166807830558) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056419) (lf 1044909887320064008) (lf 2056419) (lf 2056419))) (node (node (lf 52229017165839) (lf 1138800) (lf 936845485690978352) (lf 52229017165839)) (node (lf 16711622837) (lf 10604118046) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621446814) (lf 1135006070465789996) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114816731) (lf 1044919782924828684) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1089541) (lf 3547567) (lf 9530212366) (lf 1089541)) (node (lf 1026919682362613892) (lf 1026927928699289640) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9445602264933327044768) (lf 139653010145376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076843046387410583718) (lf 9298194957620464107604) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403094675) (lf 3440955) (lf 6493992588950267789338) (lf 10403094675)) (node (lf 59926403964965) (lf 1008913531800387648) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430150867) (lf 1116978477548273692) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 891811143919124522) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119309428007061) (lf 3473785) (lf 108862657576996) (lf 119309428007061)) (node (lf 1466515) (lf 1117019164512288870) (lf 1466515) (lf 1466515)) (node (lf 119311441666201) (lf 9298194927933650157598) (lf 119311441666201) (lf 119311441666201)) (node (lf 7852433461) (lf 9445453616455050592264) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218043535) (lf 900803497686532120) (lf 122059079008326) (lf 122606218043535)) (node (lf 12819325083) (lf 138549740404776) (lf 12819325083) (lf 12819325083)) (node (lf 70925010313297) (lf 1008923970718318636) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249050869) (lf 972867685371379724) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 693635712649740308) (lf 9597689991)) (node (lf 26940786647049) (lf 136352529055788) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 8264852997332330070040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 1117019159479058534) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 99516071190675) (lf 3424597) (lf 122056126218266) (lf 99516071190675)) (node (lf 105015240155307) (lf 1026930675532202056) (lf 105015240155307) (lf 105015240155307)) (node (lf 134704738771093) (lf 8265006121918684200988) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084202605) (lf 15839158380) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1270046982769172498) (lf 3539327) (lf 7969786166841337839658) (lf 1270046982769172498)) (node (lf 466967) (lf 98966247473176) (lf 466967) (lf 466967)) (node (lf 9150593986187708924056) (lf 9297996775047603634216) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2040055) (lf 122054918258696) (lf 2040055) (lf 2040055))) (node (node (lf 53330676293661) (lf 878294296783290396) (lf 140751984918616) (lf 53330676293661)) (node (lf 105565599989916) (lf 116559910174766) (lf 105565599989916) (lf 105565599989916)) (node (lf 141302345441441) (lf 9297996778346138517550) (lf 141302345441441) (lf 141302345441441)) (node (lf 140204578824415) (lf 1062946276330831884) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9740205152083657170948) (lf 3211553) (lf 765693306687799316) (lf 9740205152083657170948)) (node (lf 101716705222821) (lf 900818890849321012) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147913) (lf 1026904285441196056) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 974860) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5838675991) (lf 3318163) (lf 93469226123296) (lf 5838675991)) (node (lf 8781505959783715651750) (lf 1144030862913814612) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118211661586583) (lf 9298167905236374257692) (lf 118211661586583) (lf 118211661586583)) (node (lf 111225344864161882050265136) (lf 140754065293404) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 51129237069845) (lf 12483387450) (lf 972870984175124522) (lf 51129237069845)) (node (lf 2023591) (lf 117658213859356) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 9298167911833444024360) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956185273) (lf 9932275724) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123708011454617) (lf 107212853608476) (lf 972891874896052304) (lf 123708011454617)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 954865383100809274) (lf 1876069) (lf 1876069)) (node (lf 70927023743041) (lf 1044953867785797644) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1597573) (lf 141304224751809) (lf 6493947546356924235790) (lf 1597573)) (node (lf 99517145063587) (lf 1144001176099864606) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575585) (lf 123159664394326) (lf 12953575585) (lf 12953575585)) (node (lf 108203214782563847118798886) (lf 1026930673720262728) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 148437156880390) (lf 3309873) (lf 1062930883168403476) (lf 148437156880390)) (node (lf 1342104577880973346) (lf 1008908580441292858) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 761869) (lf 756690506821730332) (lf 761869) (lf 761869)) (node (lf 68727060930605) (lf 1112497970349654048) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84628054252200188107194376) (lf 3342703) (lf 999887084515459104) (lf 84628054252200188107194376)) (node (lf 106114751783081) (lf 1035953271707844708) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426767385) (lf 1008893184392396830) (lf 66526426767385) (lf 66526426767385)) (node (lf 1859763) (lf 5682263782215928414216) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615255) (lf 16912572540) (lf 999895880608481328) (lf 88521357615255)) (node (lf 12416524441) (lf 11274649640) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051153) (lf 1116994970222805036) (lf 53332690051153) (lf 53332690051153)) (node (lf 9372081034554964132026) (lf 792721498568917004) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 891790797719519246) (lf 1409392645)) (node (lf 6912598055) (lf 1144006673658003496) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 15435956326) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 9298276022413756923988) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161240211) (lf 3408193) (lf 6494019610548032061466) (lf 14161240211)) (node (lf 59926672416781) (lf 1035935129564659776) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 783712104586002460) (lf 14430134419) (lf 14430134419)) (node (lf 1648386740367253550) (lf 1112518862144634928) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 119309428007049) (lf 3219847) (lf 122056797306916) (lf 119309428007049)) (node (lf 11363716797751741530132) (lf 138547794247792) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709622493337) (lf 9372080983420424912926) (lf 123709622493337) (lf 123709622493337)) (node (lf 16712114357) (lf 738665111853760520) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140627843104918) (lf 1008889888743620632) (lf 140750776959046) (lf 8191210140627843104918)) (node (lf 105015911211163) (lf 12482723884) (lf 105015911211163) (lf 105015911211163)) (node (lf 70925010280481) (lf 1144031961552699436) (lf 70925010280481) (lf 70925010280481)) (node (lf 2089087) (lf 11408850956) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3227925) (lf 6493974571253223391252) (lf 10134610055)) (node (lf 89462576903014139050622984) (lf 864786795295408174) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729796874311) (lf 963853888912719896) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 9372081023002843512934) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516339658901) (lf 3424599) (lf 8560181047596826542106) (lf 99516339658901)) (node (lf 131403519221927) (lf 1135017066589290568) (lf 131403519221927) (lf 131403519221927)) (node (lf 134154714497172) (lf 9150485866255372320796) (lf 134154714497172) (lf 134154714497172)) (node (lf 62129856913457) (lf 17181335680) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102815008776339) (lf 10470121500) (lf 8781442906086034505770) (lf 102815008776339)) (node (lf 1515699) (lf 10201464856) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 9371846801737359360040) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 140746616209416) (lf 2039929) (lf 2039929))) (node (node (lf 87046201075363972919820312) (lf 810733704162213916) (lf 15972810844) (lf 87046201075363972919820312)) (node (lf 138550948823196) (lf 138550143057966) (lf 138550948823196) (lf 138550948823196)) (node (lf 9445746397715736690848) (lf 9150539919346505515054) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9445881521099733975230) (lf 753676) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110511187370117) (lf 3375401) (lf 7969786154746709934100) (lf 110511187370117)) (node (lf 128105521160357) (lf 1026919680415924276) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 1116976278525575192) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425576) (lf 135804182265868) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10268893319) (lf 3514795) (lf 7969786161343779700768) (lf 10268893319)) (node (lf 8781505959233624260750) (lf 1035945571368353878) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 1035913683719208988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958547) (lf 1112518865902731368) (lf 958547) (lf 958547))) (node (node (lf 51129505521677) (lf 13422911560) (lf 1153014971685896234) (lf 51129505521677)) (node (lf 4362543157) (lf 10469900316) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195735) (lf 1035920280788975656) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445854497302812229816) (lf 1044916484389896204) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1008911880453062808) (lf 1135014318951071772) (lf 1062963868517236816) (lf 1008911880453062808)) (node (lf 12819325087) (lf 138551351017536) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280612) (lf 9298122885732774887482) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889590849) (lf 122052099670028) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1597575) (lf 1157564759124410560) (lf 7969732108252646506510) (lf 1597575)) (node (lf 125906229469349) (lf 810740301231980584) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953526449) (lf 136353804124246) (lf 12953526449) (lf 12953526449)) (node (lf 128108608643239) (lf 1135017065582559304) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 783713206178758790) (lf 3506485) (lf 8781650059574266019860) (lf 783713206178758790)) (node (lf 1053937981793255562) (lf 1135014320964337722) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192777) (lf 783712100156801052) (lf 62128917192777) (lf 62128917192777)) (node (lf 138554371817700) (lf 1112511164489383968) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 88520954929289) (lf 3539313) (lf 8707863089876363362336) (lf 88520954929289)) (node (lf 12886352046) (lf 1117018065000661092) (lf 12886352046) (lf 12886352046)) (node (lf 123709622509781) (lf 1144001175226777630) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389599349) (lf 666607517815701512) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357582479) (lf 702645114081869848) (lf 1153018270220779568) (lf 88521357582479)) (node (lf 34638576050203) (lf 105564391079976) (lf 34638576050203) (lf 34638576050203)) (node (lf 70925010329689) (lf 1135017065582231596) (lf 70925010329689) (lf 70925010329689)) (node (lf 14020102025499227619420) (lf 87967104499724) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 1062927584633520142) (lf 11074084997)) (node (lf 15503532199) (lf 107215269134380) (lf 15503532199) (lf 15503532199)) (node (lf 1468229558448218118) (lf 16912449648) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 66528037642343) (lf 9150621006130030886998) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46731190542357) (lf 3162439) (lf 8191120065332397817882) (lf 46731190542357)) (node (lf 26941189349391) (lf 1116999922857476160) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972369429) (lf 7379535384781250838556) (lf 48933972369429) (lf 48933972369429)) (node (lf 140203773485231) (lf 16577593424) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7969822186296669536392) (lf 3441021) (lf 8707800041680603316260) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 1135043458626453624) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930377) (lf 1134999473395957800) (lf 136904298930377) (lf 136904298930377)) (node (lf 16443547861) (lf 8707628889501600137224) (lf 16443547861) (lf 16443547861))) (node (node (lf 1318945) (lf 83572212760600) (lf 127557308317776) (lf 1318945)) (node (lf 16980123835) (lf 14362001452) (lf 16980123835) (lf 16980123835)) (node (lf 123710025179345) (lf 1117019159478976556) (lf 123710025179345) (lf 123710025179345)) (node (lf 115457138711704186634616894) (lf 1062942977795899404) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13356032135) (lf 3162395) (lf 8560009907512451268628) (lf 13356032135)) (node (lf 89464347826477860678582280) (lf 1035935128356700206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259986953) (lf 1134990677302935576) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 9372081032898448162936) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 6641530511650192507012) (lf 3178845) (lf 1044919782925369370) (lf 6641530511650192507012)) (node (lf 96218744414351) (lf 1026937272601968724) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 9150539909450900865052) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084186217) (lf 1112516664597741638) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 8043618172539944263818) (lf 11275427880) (lf 11409260586) (lf 8043618172539944263818)) (node (lf 2023609) (lf 92369446043676) (lf 2023609) (lf 2023609)) (node (lf 53332555767837) (lf 954855487496159272) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445950943288) (lf 666610811518697484) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357631641) (lf 900827138327379996) (lf 140752387571806) (lf 88521357631641)) (node (lf 4362592303) (lf 109963645616186) (lf 4362592303) (lf 4362592303)) (node (lf 1594330349893869602) (lf 1035923579323858990) (lf 1594330349893869602) (lf 1594330349893869602)) (node (lf 70927023841401) (lf 15972810764) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 900803497552822404) (lf 3162411) (lf 114359142055956) (lf 900803497552822404)) (node (lf 128104984289417) (lf 98965375549492) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044953874296258696) (lf 711654510547943452) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726115) (lf 129754385448972) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671546503) (lf 3424613) (lf 8707655924293503942688) (lf 10671546503)) (node (lf 35737416622121) (lf 1117010364661170262) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348821) (lf 1134992876326748188) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056437) (lf 666607512983797768) (lf 2056437) (lf 2056437))) (node (node (lf 10537361557) (lf 14362435670) (lf 118759067680816) (lf 10537361557)) (node (lf 4362543145) (lf 92369580261406) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 1144006672785473576) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523849851) (lf 738675003700232204) (lf 8523849851) (lf 8523849851))) (node (node (lf 11476967587) (lf 783713205909569566) (lf 1044953867785830488) (lf 11476967587)) (node (lf 17114325151) (lf 125357748158536) (lf 17114325151) (lf 17114325151)) (node (lf 134706081112293) (lf 1116994970223247418) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926621089889) (lf 140746079043596) (lf 70926621089889) (lf 70926621089889)))))))
set_option maxRecDepth 524288 in
private def p31209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc4d48af70182283c296808324fe3982507c32506ea0d741ac808b01122aa419b889b1056216c08881bf038e06cc50549a9872a0d6c1ac895f1e2e023404489a9141e2aa454a92ad0466296c17b86c115f61fbc5814a0f9e2e257c57b80c1004200441c7839b01ca0e5400c852d0106283c55180631e46196c55c4a0f802200641cd852d010614a478b895f13522bdc060872f00420e3c072837506ba0d6c1ac874f0116022401284fd25621c3c317888f037a4ad45668f13141926a64d4802100220e3c1cd80e506ba0d640458089152206f450752b18a522bdc060872f06ea13f495892b5256f2c4c3f78b06a56b0c940e881112567217419b882d113d4ac61ac8357011a022c1dc801100320e6c29680830a520e3c3b5874f12be008c3ea87d70d82139438d85e104560bcc4028a9914c208cc9564af787360e544d589b50a522b464db8805137d26a60108011071e0e6c072839506b20d5c046808b046a4ac495689a9152b0d641ab808d01162a541dc87910f162c0c3f28b00941f006400889bb15ee283c060852d01062b44789c0631e252a460108011071e0e6c0728019152226ec57b80c10a5a020c56892af80c63c72548c02100220e3c1cd80e5072a0d641ab808d011608d495892ad255e26a62948a9113524a243c583b89523030454852af86ba0d641ab8489011a022c0448a9507721e442c485910b8606ca548c39b06b20d5c046808b00320044296852901064abc5668a910fe20ee43c88ad8a5630e6c1ca801900222aa44d5852d0182020c55192af80c6192479152ad8e5e0c941cd837507ba0d54451883111320cdc19a80c1041a2692955c7310ee93c5e78b895e9237247448d52a987e61e1494fd2870fad3cfe0bb90429e2f263c78b89931e7e4a7a953c8050fda2b1294fc9730fde266a79fcf3f0a86266c3f689829e7f3cfc4a9899b0fda1f844c189970a6a14fc4bb806307963cd64bd8953004200444ab80e1253e02fc2e181e91e26256a78bc98f09163c5c79a899313061da433687f9132e4a963c292818d421ed2389c71306e53cd69528f1725024a5c4c789830ff23cfc95380230022254c4cb89770792018c4b5822512c6083479a52a7893e25da79fc01900223cfa952d2811e2e0fcc3a8898f132614c494387d70f0a260c3fc8996a50f12240458089004a008c00c80110b1635ac0f281b29e2f4a1c78b4f218e820d2278bc01900223cfc94089931e2e008400885350a7e3c84070895324fe25ec94f89569e43022c0108011078e03940c14f178b8607a40f689930042004429a853f01c2254c4bb897b12b6255c03180bf1e27022c0448f131e42064c78b52a38ea20ff43eb87d90e260b5c1b952878a86264a179c9b7160a29d4566821105e54a064c792a3131e0c8c4c98543250214fc4b9897706164a1c7a052a392e620144c152a1957a2014585529f817e3bfa94ed04302ee3d9a94dcf191ed205ac7b94f1982e205a482d4eff81163c5c77f8f18a5331d3435684390c313bfe0b48efea52f11c42525295905a2172949c58703794a4619587510f221c6a947c08d1fa64704158915aa51b023422c8fd123660ac48ac528b86c21c6a1a4c32906914a0600c801125014a264db89c50ffa26aa943c06312a54a16941915505723ed2941c2ad055e3f3a890c3e505221e041d2c32707493eae8968fab05624482940c477010149fe03189769e7f11dc0414f3b8fe22ae2799c94711a53cc63c287d49e0b3c240468f0505720ab479f4f05811a3c1479882b11e750bce0318f3285e30bc41b382f2a4fb1a0c93dc08d03fe0a7a93cc0f3027d49de3aa80f9095e13d26b6c74f0e6635b2922c74f24ed359e1aa9245116918463a78d668c171d4c12185e90c59050e30587010c2104ee0a1835d027549de1cc87350ef149d61cb814106da0a22939c35906ce0a22706ce0d1cb21f9472d52718e7e181a485c81307e61f5a215c397051506960a081a506e51076215841d06e5223e274844a905320a4485477b872a1dea165c2cb06aa223c49688a6889b10c4226526f8e9e49b61cc877a89b32d0458587f11579134e269870309b149ae37f871109a10a3611f8630850f0a1c1ad828c9adb0e643bc4d6b81ea03cc2c584890059359e1cd87789ab335646b58d6d09fe35826accd591ace14046ad4d598a0a143c6ac52698112028a933c2470bc218b2932c7330ee5498e04480a10146020403f810107f60e5c917524f88be493a930cbc91786192c5e348879052221a92fc67d091949762a8871aa4b719f43504881926e220292cc047012d495e02592558586025a929c09711ef23dc44052518aaa1232927c04900d149361608294a4971cc43bb524984fe020245fc935117d491e1aa8899248b251c451524387de0bda920c271010148fe08481d4a47b012c04b523b84f20202918c3ff0f0a48c291cc935108d48de08f8372a46b218447bc937109121d6492887491eb23dc47a5233895a1382918c7510b02202c3eb522f8ea608fc1b9522d84320884016522b8ea21b0470ec2470c6518f631e8e4f0c9e35e231ec6370c7a35ea31dc6370c763872914c23f0c59489e297921ea44b13cc27d80f90a9d488e31b85dd0bed48861bb832504260cd290fc0f909e9487613e826b06e5486e02e8450a4330ddc20552178bba185a3aec7470eb9) (ReplayFast.packedGroup 6 0x228e46c84090ed720bc45d4539811614e232ac08b0abe2c2c2a089c3017e152694d929c8a734a6c827440381163e7c82d816d21550e7e86f8ff902d24462179c9931e2e0e7c179895f08060e8453a874f0a721dd41ca8a0f14d514e63988a870ff229fa201c3a109b6009400c80110a8614fc041844b134e29bc0318f1314f614e42018a768a731d3c3998b2906b61dd2201c6551ea10e863a78737071e1dd21cfc74f12be3c5c011802100320044198839f0eea1ccc39a822b0742150c29f80e5010626c420189b915ea2b3a201c2110a92100c4d743a180460cc40088f170e9e0e7c3ba873304561cd4398895f0a720e8457587f915c90e8678b895f05e61d3c1cf87750e3a1ccc398873500460cc4008822b0a720e8437f876b16421fe458c476b89b61d3c27e82110a921dac2a28ad70fc62b641f9929e8ed708441bc833100420044072876b138a1fe44df476b864a1d3407780c1067241a444c85991062296a29cc0110662008456e8b0504221524566854501ca26dc201c0c120cd0e86008837906620c943a6802109fa0e8429c8add160a084419a889b1056216c2a48acd0a8a039494480ef018241ac08881130806093229cc3a106f213f43fe8a951642084429c92890a8a2b5c2a4c655227114e619280ef0182074419c8f1b02210e865528aad15622b04108855d22690e7e4af837906620bcc3a684db0e9e3c5c244808b0112008400884fd06ae0d641ae83950ed60e6c2a4853f0a72039445183a1154a2ab44d5872f018203bc4d48a8f15222b141cf87850fae159c2c592330366234c0df883110b204421cfcaa50e5e2ab4046808b1582157484a904f20de0e7c1264a918e9a136c24487b70ad20fa42c4824d213926a6046808b07721e2c3c88ac10fc62b121d0c4db004a008424484bb00220cc4072835d06b20d5c3a68ad101de26a456e84ad0e5e03041d0870f15222a5c3c59291161e1f945894a918e5e0de4192874d011602241ee824d066e404c82988991062234c9198567032606f450643a186f20c94046808b07721c6c54b85db07ba093419b907120a622641d089219062248437d49a986f2201457280ef1351296e469923291470bcc26d80250a9214e429f839b072a257c1bc874f1e2e006427e8b0108a23984568835b06b20d5c1bc83250e9a023404580ef1e462b7452d8a91152a1fc408a8aef10b21e1441883b911462a4c1ee83549e4703bc192872f01824acc0894f1f91360cda730c74d154a2ab44d584ad0e5e0304077811310b2216c418882b11a623349198599098d2c062a485390a7e0e6c3b5839512be0de4198832505e63c5c011801109fa2c041158e61154a26ac558872f018203bc108811306723c6e504885a9cc30084008833101ca2b440778e6115ba2c1c58280c10c9e08448354e6186f20c940e88805022a2b9458c885b0e5e0304108882b11360ce2580c02300221784112860c93531cbc06092b48a930e6c1ca82f309b61d3c4af8f17004a006400880830896152429a89a91cc2018c789806300320094225835b16012ca62f0862e96032c0432d8f5096030cc40118011165218bc2f0822b163208445804f138c9210e47ac4e6195462b344028ad293532b444d5454985e6136c00c80110736020c1ca895f06621d3c78b802101ca15244d4895295ef22dc504c93d113526a601284db0032112c1ad835906f20c943a684fd01de26a45648aa500c6296c548811510b220c4451835507c60f741f08aef152628242c08adf8f221f5a548c35d06b2022c04481bf038e06cc5044a5b846a08cc5708a590c621b0457287ef15dd26a606092af12ed09361bc832504a6093492383388a4720c4451835485e71d3c4af8f170042006400882f30eea0e6c1c785230a6a14a429f80e515b629cc4da8acb01062bd2291cf170e9e0bcc3ba83950a4614b452d45239e2e1d3c179877513520e6c1ca895f003200440418a910a46296a43dc92d10f52a463a78775071e0e6c010801101ca2a4453a8add136e2bd45664a918e9e1dd41cd8549071e0e541ae8359011602245488adf14d6269c3f880ed15164a4c5004adf802200843a78775071e0e6c072839515be2a944d58aa315eb03049574adf802200843a78775071e0e6c072835d06b2022c04488050fe22bdc0768adf14124a4c5774905928e241256fc0ed01822b7c9578ad895bf1e143eb858714212a46010801101ca022c044928901da2a4454a80c115be2b0450a87f1037a161c5a24adf8ffa157457a8aa2952b2bac3fe8aa495232a1c3fe8a6a85e7257c78b801900221ccc39887350e6e0bcc5388a7314ee2a1c29685290a62020c5378a75134e018c32a855d1eb90bce011873700221ccc11587350e62257c78b802100322a4429685290a62020c07282f3152a26c64d88adf159208440318b018caa3ce254aca95042226e45908acf0182157457ac0631e3d2a5654a89b9138a26bc2ae8655228d2a5606090691e3615740318ad695231cc44af8b0115222bcc3fc8afa95231ccc57a82110e6a2b6c0118737002208ac01080190a8614fc07289b501062b2c06080631e3526a61ca89a90a4614d452dcaa915e6201457d49a994b60e544d48adb154a14a456e880515c9296e1c7839514d629cc2948a75141f201453f49a9804200441c7839b01ca0e544af801909fa)) (q (ReplayFast.packedGroup 6 0x283c53f48598e8e1c8c91987631ed6234a05ec2f3105e200c3f487ff15ea044405e8ab914622cec569852f136120be08889828a7303c4919434f952a2a1a0dcca8b01862bba076c0ed0a71044605e82f3011604440f581b903050cde1fc8f128373022c0f58089037206d429585410a6e13f405d80d7025a0cdc391872514e10cde1a7874701160cdc5148a271456287c4fd84ad01e220bc41588d5125248cc271876308be3c9c0c48f2a905f0c9478f4337869e25ac3a38325066e226c415892915a61d8a0dcc1eb0a56150429b8747011613f40c180bb01ae04741a781b914522b24538865d05ff0c94392876313720cda0dcc34f0e8e1c8c417885905fe19743b189271062234c0dc824d14e521664178723069e1d1c44c889b106220ac469892903721d8c32e8aca905f1c8c1a78a2b143e06e419288d9066e0d4641788a0869f0e141be8a1e85ff289c5378385049b0c9419b41b98ace1d1c045808924660d3c1a880f1049a281c2c081b315b20fc40dc424d8e461d1c045808912b606cc1f8824d0cba1d8c494882b11360cdc4b5411585fe25ca088c111017a14ac2a08537022a0bca201c7510f0a1f4a08ac4fd12fe04544af42cb838625ca08ac977022a25ea126c9fb144616043f58a3683731fac5514115870a12b439187470cba045208bc08b1f02045c7ba816920a1045e0458089031e062480541158ec624a441588cd0991044e49e88cc822302f44ab80ed004a15042958019089617340998111022604540b68fd6822b022c8664113811605bc0bc8f871f1211644bb411181160444786816f1e0104460bc816d1e5103b605d808b0806022c50040bd859602f44cd40eb9582044a05ec2f3017a1f7c4cb40bd92a626dc54c83cb05960bcc3a384fd070e03ac1e48115037e07a44b5872512be255c4cd895b017a0fb4076824d02222b043b1411595320f2c4ab81150792045c59089be822f2a6408a83c901d626dc1e5853315f6018c5378b2113b9045654c83cb0042004406f83c9153103ae54c802100220f2c07583c901bd03ae4db8a9909fa0bcc1c38859022e0f2c04580890792045408980eb01da14e40dc89ca822b26dc54c84fd05e60e1c42c81170796022c044885b07e206cc07589a3022a275c500c17302ce05d47c649d789fa275c4e880c1166e283a42dc38709fa255c05e8a0101da070408a4117837e07b40f48117022a03b41e489cb017a280242cc2f3153226dc00c801110b620ac44d8859097a28440f6807d1e692846391838707960f2425e80210022038425e89bf10bb0c94060833690b32a6450888590796008400c801101c227841e48a71017a01f477f485994222bec42e882d12620bcc1c38a99059626dc3a384fd10b21f9c32c8ad70ec5216659d83cb079214cc42e882d12620e1c3a384fd10b2275c4ee87250cba1d8a42cc51f0a662174416893110b220c446983870e8e022c0448021002213f41e480df164229cc53780ef0cba1d8c37b8f7d09c2159c0da4afb93462a62508c95f136e2a640f482cb05e6284457787e715c9284642e882d1262216441888d3070e1d1c27e85330a3e2c6456987630dee404c59d8afb1e362842809c7e713352b4e32c865d15a53df627e851f07922c645008a731e3715bc2704ad787921c945454ad1817e03048094a9992e60b2c17989a58fd6266a4cfc021002203841e680e485970bcc4db8af509fa0b2c2e182ff133e288c4d1c9a3004200441e583c9139a287c06f8b20933f0bcc4db8af509fa0b2c2e1858105fe263c32c899f201a26ac4d28a578116060c4ed81c1080614e24d2c9ab011a022c4d28a6b079a0f0c1a189db151e28f40e0814721463df415690a0934b283c51e499f89fa295c011802100220f2c1e480df133e269c4d2822515a1295e32c8021002213f41e483cb01be25ac5908a0f13a126fe5388f1b13ad0bfe400898e85971e143a8890b0fae1f4c1ed83f907fe0ff4354900d05fe0b2c4d58801137d0bfe511880114610b2e07683870e8e0234045831b14ae200454c8a6114920c9c11982ff05220b2c85b819322a5295e5478a57157228f432c8ad7141e404e4ed83cd14d54036502880114213e060458089201a41740c990429ed7251c4934a93870a1d1c5494f59932e1fdc4b94f399522097a43ec91d10f92bd657a82f29e4710bc1ad82ec9e3702fc29c4f17811602242c081b49e270234045832b0f220ee2730cf951f7605ac7c04b378cba278429989dc964302f429c4b1981de03b45054af5932e1fcc4c749b7936e258a543cac510062c4a4dbc2f3136e2bd45434b01917224ae496892a95eb29dc1794a2d87fe13942c549b785e628b44db4ad7811a022c17d829122a242dc0b88fb4936f26dc3f987ff161d28b627e82f3004600441e583c9044a28b4008802101be29fc5078ad10cb227b253fca750ffe29fa568c20d141e196456880bd137d2b460459069208a05c47b54a2d85e628b43ff8a30959f260c3f4899a95834a544984a958fd21fac5564a9384be1d8c548c87d123a24ba543caad10022c1a53bc7ff14b7200c55c4a0f870a1d1c1928725041a27163b183351373282449449b7966e1fd458341b987e206ca0dac1b506d206e2201c40302f215260b78f7c8a73022c2a4853893631d4495446558116060c4f880c30caa14e24d4c70f0f69) (ReplayFast.packedGroup 6 0x5c480845f580420044070808b01122d0457489f1138620bc2fa80bf20aa40540c9909e8a7300441e5808b011200843348ae913e214e407089c3105e02fc84290490326403a29ccb41030a1224045852b03de2bfc2c8856f219e3f640b4910689b3022c04484d90cd2284c0f483f1036a06cc07a882e89b300441e5848b011a022401086c305fe153407083c90a72299c4e48a8b15de2cc435684d88a730f2c2a685f50a72114c33a85290956008400880e1136a279456d80bf211517d635786ab14b915362a185410ce914e61e5808b01120f2429c853f142620bc0f481b48a73008400880e1011629bc56489dd140e26bc06081e920c63de40b490548957009400c84db08a200441e5802108a619d42a180e1079212ac52e8a7b15c226ec35784d98182422a17fc31705e10bce26c8111017a122c012801905fe0bcc5029231158a1f9c55e86730cd214a4551844b156a1b0c55484ab88721aac8da42f385fe136408880bd091612240128019030a12ac55e86730cd214a43378aa308962ad455482f308722b142c884c98ade46ba255c2ff09b2044405e848b0fce2b143a8878509561cec3da84c90b8620b433286a08993147c5548019004a14cc2258aa30a6e26ac39d87b50916295c26686a10cca18042fc8ab5147a1c6c21c872c89571e143a8863509161224012802109fa2a942558aa9097603c4264856710b20df4535873d0f6a1a8419484e38bf21c6a264caa509562aa425680250042122425d87230eae1d1c31a808b09fa20b42fa866b0e7a1534535837d0ec624a441588cd099202ec06189db03d6060a255c7230f0a1d443a3863509fa14ac2be89ab0fae100c416838706d218843b184fb125212ac41588cd15a2132217fc4d9022202f4010801109fa186c55e87470fce2b143a887852462281417f87010e3a1cec39e8739154a29ac558837d0c961d8c493883111a614e43eb882d06ce18bc21b84e3155214ac4d580e50182421a271c0f1095a138a29cc5670afa14e455442ffa462281419b8a8f0f0a1d4430d8abd09161954551865705fe1f5c416836106ce228217fc747011613f42e1889913b6060c1e680bb14d60df417f489b9372093244cc08b028e42b47c7817721bd19562998541135619542e1899f14ad195629980250042122429384bb1131186e3a7889a89b3044405e8489004a008427e880109b21d443c283370caa226c54d83dd0c3614cc2a0852715d2270c57f84bb070203bc3a684ad105e1f5c416836707fe0ff45098a65038e226418187010c5e10dc45184e2905f022c2e1899f105d22663a8878509161f5c41683610e361784952461b8ea2195444d87850916226411f861b0b861f5c1b083ff1426227c450c7b50d42009400c85e116521c6c273844a913f2b5404580890e722c7432690d12066064c8ed461b91321e143a88025004200640088f171426186c447844b0fae100c28f852b09ce0d843138ae913861c6c0e3873d150603940608f808c3718bc59487010c35226641685c30afa160444c489b87324aaa44cc019089a022c0448ad5165a2bfc50986410872443c86b8187207119563c287510912022c01280210032195439c866f0cca19c456a8b2d089a20b42e1857d0f6a2bfc30085f908722934396871b09761334417c0ed11411cb60468ea91ce60ab475746558f0a022c396853f0a6615043358ae9138620b42e1861b133e060c39e8655137d20b63c2875109162262396c48b004a006417986690e5a223c31084028e5b0cdc54d83dd163a1e1439687010e061c7439d873d24562a0c5328303105a1d442be87d706d213ea416c37715d2022c27e8aff095a20bc44d889f105620b445b88d10812130c26481bf02ea02ec450c18313e120be9108a4c8e5b1e1430dc48b250117d63c287510fae100c1b0861b0e350bce3c286750e620bcc3da44d98fde200408880bd0916006427e8b410e9e0e6439887750ce619a42a185350a5225dc31a8ad9089a1b0c59889c915de2c0c592874b0bba1cb4256843901de138c8da88d30d9e20c447d85f4822304444178019017a044426c83990e9e1cc43ba86730cd21134012848b004625dc2f68a01011a022445086c507fa08ec176827304fe1a844c789b11346290c4028a3c93632a8c4028acc93473c14946928e822302f41c883cb02221ce44bb89a3166627b44d88ace934702f41c881110e7225dc1e589a313622b3c4e249b187920f2c1c8848b011a02240128021003200443a8878507e61f5c79889fb0d8a08fc3328b29111e13a423689b10516037c21180ec93f708ec18b82ec9347279c3ff89f092ef1d3c33787748223263c05e81110c6a0f241df84fd12ee27ec4c987ff152e29d458283270e4a268a500c471094127ee52687ff148525de05e811109161a841e4867309420044011822d12d6261c4b1897704261a544c1849f227d04461c8898f0222275e3a792aa822304444c949c596821fb458549b788e6128a4d1c21311b31d1c1be89c491431e143ea928b0f0a12242018a2d0fa922663eb840310b70ff436244d989b22c1c52d8b3289b34a8426c87ff155913664008803160d0d3e1a784d8905f20bc95b8aac905f4a9c79d8b3a85e71d441cc87750cde1a82088c7ff130502f617980bd14ee20ba05ec0bd05e620bc3ff8af5022213f451883c91492))) (q (q (ReplayFast.packedGroup 6 0x51c85b8f8302f2411c06f8343215e25ae1568962928b022c008808d00420cac19b83b90776266c38886ff01be1f7c26a8535132523464ab808b002200847e490c302da051c468907891f7265c415918b13061fe44c748d192de0eec06f42f385e627fa416c74f0a7e20b245dc069106f249441b482b884e170a2fac2ed048e1b0a2e1c0bd21e90d3e008801907260e4403e42f393fa0a4450140bd936a02f42e183cb132d0456244858d11f6162205ec5c3132e0bcc0df811507c2122c05e86c7105502f64b9834f09fa04540df82f3135617d405e918b0116022424481b50b1204040d983f707b6159c31a876d133625bc4c987490f060e0c3df876511333dac4a2482b811606fc04482f3036a122408a85f50b120d3c274810103660d9c3aa8631037e0bcc08a83e11336259c4c586b123110d3e08a81bf05e626ac2fa80bd037e022c0448489036a162408081b307ee0f6c2b389ab130625cc4cd896f039e07443a4878312ae254c3df813d129e1dac44c40bd8fba0d3c05e88aa8beb170c4cb85f505e6022c0df8089036a15fc1f089ab022a122c41588bb23162054363899312a625fc4b3850d137522ee3ee811111571d3c92545f5811606fc04482f3036a170c4cb85f51057170405e918a8beb04544cd82f3037e022c04480f503660fdc4b787830e92170c4cb83db06d606d42b389ab027a17d43df8945134a251c4ab88b5113117d63ee89bf02210f86045808d011220aa179c11505e60f844b9918b0b8612242fa88ab0b22266c3f587550a9a264c4cb852b137d17d650b8a150fd602f4509874f137e15321f0c2f323160454244858d1156283450287f1142d0bce08a8489117625cc2a687dd0b8606fc045895b0596265c1f08183102a02ec06c80d7132625ec4b583830e46234208ac9c50b8617d408a898f132e202c4e182f3231504560df85f51e2e170c08a880b0b8a22ac50a41158b86265c8c58751017a26fc08a8992938b17d40df8f170a9a25ca4e1c1bf0bb126fe1cd924a9377023404489ba9177163445d49bba29e40ac162919491f7022c04483f1020206ca417c4690941170e2e1882f094d17d62fa89728b8720bc3cc81bf0916022c04680891306170c4da88fb12a607244ad83f103660ef41b6896312de0bb44b38291131e1a8c34b915491f722ec2e1882f130623ec4d8852512f615748c049b189124a1c1f9858891f722ec4da85c3105e06fc4d888fa917706fc0458089036a22ea4d8c3931362036409e49b5934a255a4d8c0250046004400c80f91ad523ee417898312f615748c985b5231d170e4178089037e260c3cc8489011625cc3fe85f50b8607440e7918b104206d44d5895312ae162407a853111f604f2417c82f011626c40c390c30116125c7c149b1811240a2417c82f12b526be046808907de3c8a4d2c08b134a3e0c0bb90c2874f0c9c0a383a6919b0c9c1d3482f919a06fc245808b011a022478b81b50afe20bc2e0899b12fe25cc1f8881b0366263c4c9836d01ea0bb44a989670d8e14343579194905f06fc466882f12e526ae0458089134f0d741ac81b2905f022c044882e919b06fc4d3918b0fca233478b899a919b23344ad49a78fba23340df808b0112256c78b81b50ace17044cd87490efe269c1f187bf12a625141c08947116a102a4d3c99b0efe1d2404581bf011206d42b380f503660d641ed83f7027a25bc47d87bf064e255c4a4893d115a0e9c4d2c16902d63f2247dc08b011203d40d983db036a159c4cd88990e921dfc3df88b511a7251c4a248cd880206fc045818507c223343ee854d0596060c05d80d701b225ac4bd83770e5e23461268af7081523368c587fb131d22ee4ad88ab8116022445590c5030e40b2455c08b011206240c7901691471d3c1cc87749143064c0a5489f86d210ba44cc08b011203d406b81b312d60fc490c897290630ff4176482f87e210bc1ae81b2905b19cc936482b87f60bb41b681b28e5b230c492884a8cab3c5c4ad461b917622f44a145f5837e022c01280230022006404485c3036a161c1ff81b31ad6260c0e889528b87256c0e589828a9b256c0e389528a7304b403f44d9928e22aa165c9570596256a255c1712091045e0c990a6822325cc4d28992817f08fc31740bd931e044405e848b011a0224012801905e602fc29a873b0a66147c225811709b10bfe1f789fa83731cec26b41178ea21e141f987b513f63cc435086c50cca08fc59440bf85e604441e58021002202fc3a887851216170c1e480e701db03b44ab40bf817a0bcc08882ff0c360f2401080110796039c255848b011a022407685c303de07a405f8ae91426105c08b89fb0d8d02fe0f481ef0b9a170c01080110796039c24584fd0fce2bbc05f81b9142e1b9c374811720ea0c5c36342ff817a0bfc33784d9a026264a255c9f10fce27e217fc635017a0bcc08883cb0042004427e82ff0fce27e405f81ef09560f2407344ab81160f240dc90591ede05a482440bf95de1c8c4fc874713920f241c380bf1516226c3b142ff8796122c244808d0112008400884d9030a14e4361854d05fe03841e485f50ce614a42c88655022e2bbc56484ab15b5195624586c3079627744fc84ab13c9045e045872d022e1734415865520961b6482a465583261952415d09f0db2423a396c0bf0186269a32ac0891ebe) (ReplayFast.packedGroup 6 0xbd2821c625089d40e639b838f0eed40ae26e8f88a02f0e441425015859a0a7a809c1930131403e10b802ca017037c3a180e09f1f068c5034f898c2a10ea7c3c6811f0319fc38d4aad8eb62ab27bec0ab02da22827bcc2070c193dd61568afe9ed7137421e4aff83f22bfa7afcb0b108e019279dc027045103a6396923c81c703a400980e29e6b1a0c14f4f318d3a1232794c5570e3527e64fc82dd014606840cf89c9243a10a41904f2385ce49f2483c90711ca17da78fc16d16593c060c9809483bf013c0ef81a1033e24dc03e4b37857e3c04424883f11022cdc048486790ce221c14a4f1b8eda173c4124f198f0a1f6a789c3f90f221f6a271c5ff09c53c162f0862c9e030afc91e4eff858a4962757c05b05a249a2754c0a100ae0dca54dc03f04e20c7454c832305ae2a6c739c131246d387616783729adb18043504d6b83fe0a8a5f7c573168323ac4624b3b917e20ca59bc00505292cce1b98b3181f603fc016486590ca213404a4b2d8156052a594c84901292c960fc829496431c543074b1d8c42112258cc833117e10f2585c04724a92c1e3ed881e960b10b40fa4aff858a0a5257dc1fd0059253e458894e8cc319842f08608956301045584af78c2a10fa57ac43f15df1ad448a88c695c300fc138807c95bf02bc0ae4a71824a29c256dc2dd24d12b6690e832095af011c04a4a9b953601f256ac119024e0dca4fcc2dd0149251e02d80a6927b0b0c35b493b8c42113249bc26904f60dca49ac05b0141069607a81a4925b013c93149258eaa489246cc72511b1216628088589247190494c491d8b962802489c08d13f1020e01e8082921b0a9c941490182da3c6247fc74b242d18663a586188c2f1d2c30b43ab864e0eaa1d1c327074513863a684e091fb1d3491947618e8e1d823b2c7470ec91d7e3a3875e8ec71d1c3b147bf8e921efa3e0c7490f811ef63a487bc87530c9c1d4463b8c7218ea19ac32506690ce61928338917b0f7490c485f811a217a458c8bd11611bee49686fa86ab24b41aa48cf925a23fa459c92d119d2226459888890a322cc428400d926e003247cc91d1201222e48e888a91df24f449d48e5927a23f2456c93d115922364a3888c8bbf23bc2ef48dd9226237246dc92511b5230e49288c2914f24d448648a5926a239237dc9230df5177e47c85de86ab229c1aa4827914a0d52006c827001926fe3a789be93570fac4d540bf8ea602fa4e1c4b713852b4e3a88f3092ef0e644bb4ad18ea62ca2485c75112152b3e3a792648ef71d3c3bd4acd8ea6499a146c7530519057e045815e82b7022c0ad4161811605820b1c08b02c50a8e04682a2853b023414e445188621142224c4310891029e04480a6959710c490d47d38ea21f4a1dcc32b07711f6e3a887da8fab1d443ea42a1811a0a82152c08d05490a7e046829e82bb022c0ae44bb886612ea3bcc74f0ef11dd63a787748ee71d3c3b947d98ea21f6205cc32f01711dde3a787768c5f1d4c3174ac58ea63872319c7530c6518ae3a9862a95831d4c914462d8ea618b2318c7530c61113e218844e889710c422545ed886a17b2104c32d0411029604480a4814302240504abd8eaa489a516c755243d13ce3aa84f289f71d5427d44f58eaa13d227cc75509f11c5e0468a2c8e1b1c3438b4ab98a4a49da55ac66f1ad9244648888eb922623aa558c373024e0cfc06f4aad8f72396a554c03f03fe00b204fc12514e609ec13489c9013e07c2552c2d506e52456477891495471ee435b409f9392022420d831706e6015c04f4a9b88522a5e0288a969533106c16d8320952f014c1b94a9580660434033408784fe0216042800f010d29fe0248a7e845f09dc1b94227845e005411340a38112016417480a2951f069c1b9428185020dca454c355117a22a2430c93710c128b63458a2c951719ec33c85e10c652a1e12a806c950720d441fc937107d29fe087845d00cd28160458a0494f70e440fb4a778f1e1f5a53ac2e306e529ce0278a71807a01f2290cbf917de1fa45fa44f78eaa12bc29084f694df1d5427b4909925a242252dc00f14b529ae13a812b00f9299e12a924e94cb03d41fd81b294bb00741144a5b803a08924edc0f513b5215612a810f00d901be49b885480db01bc000806c90af249442b48d7925a235a42fc4350d1612320e9c1d310be24d44364a578eda207251ec04f24d121ce4598872946f00a42464a2d840e0a92515c7c90d8d28a621a871a944f17442534a23824a01fa50fc1ff044928562e284a6942300749344871922621c243fc87f126a2242470c93711c1283e173868924f5281e044804f01412816057855502b9280e3aa87510b2127fe3aa87510b111c5e1b187170c5927f6018806890cb244c43247a98f521ebc38d49fb83fe08a244bc76d104916ce197832d005916a647788968b3b16cc4fd859d0b5248324fdc5b323f216548fd45b38b3e16cc2d591f481070a04095808293f31a0c24649db810201fc1cb813c9393067c0d08372938b121c2c549c381fa13d24ddc75107f22b7a3ebc7510fad26d61cc828a93571dfc3a487e10d5e1ef24bfc95312fe14344c949a58926463a4a2c09511f7019c423c847126a20ca468c12903ed20ae7ac89928b87170c415918b132e23ec0f681ef03d2256c20b895701160044046802111a2158c4bd894512de)) (q (ReplayFast.packedGroup 6 0x260c01644438206110c27b40ff87f601fc04080ff13b604ac11d83728a7300f429c538b848e0bd29c4d25700961cb457b538788e64cba488c47326a11ae635c89110ae14e1642888f0a70705f40ae5381807e0cec13a8224a6ff07e4926537d86e629d41d6829ca6f74de47ee52c182fe4b029bcc49723a94dde19d827704494dd6087846500d94dce58582c324cb49941875371a0d22b5a447c431111d48fe0ba923e887f1854160843e965b059c596536f8b96128a9b6c20900594dae0fc82ad0d6a222414a535da6ba025a9b4c05501014d9e1db829ca6cb012c57b5363890a00b29b0c2dd25414d7e096808494bb003c52e535d909e245435b4aef803a182c22646b3918e2454359443f95de10fa9adc03f13f54d6635a88899112245a9abc46b26ab015422653538bc218aa9a8c5cd09454d3e24b8fdca69b061c0a6534b812a169c3dc818f269321344758574a68f012422f924f16762bda9a2c04f04f609a44e480a6832f061c83881d8816702cc0cb815ca6870d0c1124a0582fe28129a0c181084e0f6299fc26503fa089299ec68326594cee30285fd0e354ce60f1893491530c9c1f388a8a66f0e3406e813ea66b0ec41504a37811615641da8a36a667180492d5331868a1c6a997c5bf0945052e0b5814aa65b07fc1d882a2a657119c251443f809210fa994c4070b6e0772993c1ff05394c9628f84f4a64718043535321816e12ea98fc5c50941068e0d18934a63b1ec435346f7883e132e1378322898b132c37b84c491fb03c447e531b8aba1ca4265505586fa1d82821c05f2085017602e9054a63306ac0b1531784b22a443b1531583fe08b2263c4ad098d4bc697891c0a62710c4246531180b6112a987c0f914dd4c360248f6aa61723944944a37946e0582984cb7916da14045b7433993720ce2983c65915254c160858b54a607064c56b53018a261c8c3b04e1b8e761ed24dfc543137d363e2c083ff0fb1354e2268a6e9aa3386c6a9863f1aa136366c78dab0e5636326c7c72f0e52363a230c46108ba46a277bd1ab08b246e273ece7d09323bda97fc0f110b14bee06e92fa91f711748d840f381ee03cc01642e5808e23ec04b42e185c20b941b94aa98906122455452fd8926470297dc74306914be65e08bbf0a0a2f2297bc0fb00594bd63bf929f0f3e23bc4a448f391a623ca979c4931fa14bc62498fdca5df012c04d446388c63d2422f91a888c7115c2318f4698b72e8470d8c0298b3317c62d869318b1487e392921ea5db24ac48c52eb8c8e33da6fcc6471bf14ba626c89389c3719643218e1a9af3190432b865b1af14b9e3a987510d8501a60238068a5cb005415152e380ba1132970c04101bd48f605680de86230c44932923c9143404c91a88a0a5bf198c56852378082038c0708329246d4b760d58a06911f016c44751f9858647e207fc0ff01ea01fa4edc07f0102276c11d913ea5b71ee42ba52d988460c7a96bc4dd087b012c21e52d58d060a8a969c4dd11d14b46093842903ed4b3e0cc80a0a59b066450352cb82564b2619e80dea58f0584962c02705454b0e1588b60a58302bc1d88160a57f1c843ae52bd848e18b295dc55502bd242e2be890b0e2228b295cc02d0b6609041b952b7895e149453747878f0e1e2424652b587d61ef2959c63911fd4ac6007801d04594abe17592ad83420292955c78510161ed2954c7250ec54a9e3c188cca54b1ca42b1879ea543016c934529f8efe1ef294ec72907022172206c7e507c6103294cc50f0ec14a5633e86a2a5271e143eb528f8f72391a946c3ff0fb54a2e3cc86a2a51312ec7c3528790fa22728fdd1fb15bd4a0e24386a090f3488c4728878826b1d7c580840a824304d40908372a5031d3c33b4f818d4e1a843c38f80a4ff09cc1915277890e1a7a347c7150d1d49b62168322801b02ac0065267a0161c6a932d2391121498e0c78098a4a318941b9524b8aaa06ea923c67d0d8d28160d58a04a46f02b41b94b1988ba2c62919caa5245306bc0505227803a0a7a912c5530d1a1232005c8611102002c0a54b29821e2ca2910c2c3013124b602a844d125a112a005c00b0529487e1be875ea437026c15e82a0a4330b1491e509d830e012c055909ca15b02ac85643f98f220fe43ea521788020c828fdc3f702c14126477879c9acf359c2054033809200cc22f8af7167641228fcc18701321ad448a884e93b7276c03f51f5830e2b5a838d06901312ca6023907090c7230c431400d8096061c0068b28a29f013c5528937229d46560d381a9126e45561b9914f825629ca8a3c10109f10a061368280a27f04dc091837291d305a40c4857311ce23a443088c30296001c21e4aa581422a9493442e985d20bac1b94ae1809e2b8253ac2df14e9443e0d781b106e52a961fd8aa4a1bf00fc0279240a1af12dc5374b1994fe012426e8b1889db02c427684baa16f086c01650af86b206da856c1890295427e2758372951f06a454748d5895a1384263811311a94276432814a825f04ac54b411d825e04741b9505189824142847c2c51eea23dc04c50758862497a838c18f0b4241be04a906b83aa41a6438884ca0ab017c1b9505382762d2204ac18f0129414608580c689cb139425d504b8cfa022c92845ed840e17b2033c10f008e019a824c10900cd411e11d82eea08b0a7c151823b07ea) (ReplayFast.packedGroup 6 0x24b403c844d08961c34080922e925b09ec13f92a105b20b5449a84312286013c04485b3125a4f1c22887530c164bda992c4af26494f8657081372467013c9195249809e00f492453df86520cac1eb53dd865e0cac0b053db81f603d497050a1a1d605c485053d98142069c55253d7835602829eac01b01414f4e13a807ca7a302bc0bf80410686039a9e7c5591e514b1634192c4a62b01041a19314a79b1d6c28e44e789ce1c6a9e5c017005608929e4c0af02c53aa637f870f0c1927264e48ea8a78f1d540808372a78b0f440a983d8a7871ec494952818ea64a029e0c68305464ecc7bc53bf8c2a1b4c3dc8e52a5ef013c044893700f24bda9dec41f06454eee23a84a4a773046c53953b78da61ee462053b581ea04f29a6c343044d10363f2840ca09b1c9c8264135861604d249ec6d112793ebe23a92489ec70df47b14ef782d64d32088c165022135e63f98fae88c3118477b48fb88ca23ea6a8cd791aa14b2e01e92caa5331c8c94c48d9864a2362491c237124523f627f88fca0ab18dc82a533f807e4cfa49dc3e91275242e295890aa5530df495452a787d24a9a272c55109c94ece3418d6a937f20544df45ed8d1617b297dc38d25f54ade07c92b693871d544e149778e6625da623cc4517f21fdc62353b188460c8a9d7c05508d649029d6c46909494eae07a81ba8b8f171c25353a988d612929d3c3ef05e94e9613c8084a58b0ec4962815aa747166496d53a18fae1b1a9cfc7410c0d216e42d86c2a44b0234912539d8bc21994560534380824d0a0cdc17d075e066c0ad419d833a15549c1539b8d060eb415053998b4213742b94a23807a288a920c03f24814e5e5038a3d07f60bba9cac03f04f207fc3008228a727042c0ea5391925622ba541ca8300d94e3e067802c812b011c04a485f90be1c6a514c43314514e3623384a4a15b059c85646878d8a1b241ff8687260316043eb51718f6e1b0a8b5c45f15ed450e0278adaa0df063c837512587d21e0c1d2894f0f793d8e7b189b9243d43c6057815a95f710c402f8afaa1d303e4292813c9ee31afc246440d8efe3dc420650d98f021e7a85dc7270f0242c6349879ca15305b40b78ffaa03f1c9c80f48fd8ad623f282ac2370d5a23fa826c6990f3940961c2875ea03f1a643c0879ca01b0e1c9804ff3870a19643b24f339e6624e22fac48b011a02242fa82f09fd31734253413586fe1964392880102693ee61fa82ec9f5f1c7c32c875e9ee3186c3ce4f638e4a0cd27acc817072a22aa78bc2af1f452996045808914c92c3e392905495bb1cc43b94a1391a64a7a4fac3fd0fb1272e3bf87be93370fd41dc499782d6065a4c1c79f12d723bc494495b84620d5206bc0d71fa9254e1fe929292771e0c3df48b7892e47122a6c38b0e82087c1a4440988d224ea179c737071e1de206bc2f312ae035c245808d12b60f341e383c112c6265c4b9896f0f020f741d288ad116e102415b82b3060a45c4892895f043e1a92204c9530702102c20487e50ffa06fc2a6899b1e2e260a4adc96305e6255c24582b1055a256c8a183cd0d45256e15482b105e6255c06b895306760d0c1e683c707820d144cb897312de1e041c083dd12b6102c45b88ef0f3a1ca4269897a92b71f749c742f38116023417990bb21b605e4806904c85e702340b8916f12d64e320f5c1eb21e242a20f5c16902ee436a06bc2f301ae02344e5411193ea2c3c2b18adc81af258c06b939314263e740458f8b03d60e341a18faf054e0abc7e38ff102223d8c7fa41118fba0d1c2118777022225cc4c9833710063d644b789832462256a7b1c48b13ab1ec435140d783d6035c7b189d512ad3d8e179808b21b1256e0a3895a94274e4c179808b142605a486c4a13a726022c7b88f8a93973ee4249916a85e707ac06b808b13963e2c17990a921b605dc4ab42f38116272c17981eb01ba008c00880190042079c9c98a1321b5272e17981eb01ba008c00880190042272c9c993911f3a079c7f58a1392f6157c27b49d583d60234812496b868625ac8a049cb85e6022c04480f5037e06cc0f580d707f60ffc4e5816912ad272e245808d01123ee47b18feb02d6275416286c71fe50bce0f580d701120bcc8748a1313953dc60b58fea942743a450982f303d6035c0448fe902d23dc41a190b1203d43a650982f31f3a43a4878c171222143a60468a1321e23e740f580d7068643a4858c2ad13a1272e7b18feb030e05ac4e542f381160bcc7c54a1383d6022c0468a131f1642ec806c34312d642c2509c1eb01ae4e4c509895b03e6051c1dd896e942707ac9c8834701123d8c1c685d10b8e07bc7fa87771fda064c8068a12a72707ac06b8956a72307ac06b808d12ae40964b1817122de0d0c156914085e7125c86d41eb8116409482681eb05e6255c0bc90daa04b0bcc812938d82da05c4848502583d6255a7f4c08d011243c48128f7182d2061c4e541eb9fd2022c0f5818285e73fa41c6808b011a02247b88fb91ec63e2c9c6813d02763e741b4836d01ea059c0c389cb078e0f0417982ed094a01ec191538d81163e2c7b8938d12ae3fa40f5c1eb094d4e360b78fea9fd34e347f4848f1fd5436624990d8a71f1ddc415538d8926125c8f74b3785522cda4fac9f50abe158457549f593c215744fa4a0b8ad215b450549db886210cc98744f7930a)))) (q (q (q (ReplayFast.packedGroup 6 0x456a063c45b249103163a4810b018a031c192833309fe075c1f18d668baf116c81545b58b6a3eb424991308b6b00ec03c804f20ce525c75792a109263dbc7ed8f991f6e175c36a81f911064d6443a88db0c261134228845308da136c7ea85b50216146c31c86470429525e8338079009e4f647ed8fd10daa18549349359857a4d642eb53d98926419a947d3591649492626e939916823e22833cfd3092e46ea6decdbd147a0b44732ce651f5a0ac48914e6585720abc7db4dbd8d2201e40a18e6520ce1b342f98dbca19711cca4b506789323f6a732c4991f5928ee51d8211148d23a607c84f88baf0af41688b251f6d01e6a4585d704fe013c249807908ee021409b8123154901e64748e6500f123a613f93bc80f3013c9dd91b9220648cc03c91bd2352168426e88e927b2432a732c4532491175e9dd8fd304fe4ef42eb403b9cca3dbc01d8fac9ccb00e401b90668baf09fca5a85d708ee021489f82d50639175e919827f296a4eec8a184931fb23e642d2946b1fc21f642eb928e80f324d423793b500f1398e16a82d9227d39067328e6306e538fe1688f349c7b1ee47204d699ad238f432c8e3ea96f00fca3354b18c2a1d6c3698e4ea773129423993b9140d4fee9fd90df08f24a8416a82d929614a3e36c928ea96b013c16c80a707e20c82a59c6a30d4e19fc30650a182ee4282a53d3c5030551462e9842528d64c743d88ab51d522c1a9dccae104e2529a8aac19928a110ee26e843a9d474ee48aa4ea19d423a8c1b954b1a7f609c401f946715c252c423c50bd82d205dc85e54b1a7d624d407a86f706e552be79083d0a95b03d40db54ab8e2a18b2924c27f009e021492494a7014152a60b1815d077a0c8a389c7070e25529e07a813d07260c8aa52c3930279528e0c08343079d528666a8cd30c7e335aa4fc73f09a21c54306549da49605829e6c5ab279909be137826306e54d9e1679366a907520c350549b80aa11ac225549986da0d6c09e5497a27e0212a4ac7b1112d524e95c824506e54fee139860127f64c8a17bc35b05ed51061138f3b25065102a41c6832905524602a846b1445523e989847ea91b1a9c350925b06460c7433f8f59158a19da17bc35905ed522e13f93b09f031a9c3d98f80a913060421181f6a90f0f2c1915485857a2c92a41c3b10d461ecc9e05267840e03d49335481830e052a85ed0bd055a42caa3fd175055a4522a3ec46f089551ee87982ad21d551e6941855709c551de38584d0a8eb0af4125831aa8e71a0c07183c30546009ca3952db83264b6aa39c01501c104be01e8081025e0212a38c39b0a8604f2a31c3f30d8d4d7e23b935e85af0b5ca31524188e64902a37c17f15bd51b63a9874f0cf1225e2128896a8d71094191546986e20d7c09e546786520cb4112546588e64d7a9b4c46b26d1518e16d8372a8c3107c190545f88e24cbaa2ec2732811516e2e584a6a8470ca4a11545982ca0582a2bd2c1090e4cd2a2ac8152071514e3db85210fd61fc4615545182fa07c2a27c55b09195136216831ea87f129c2e6847ea62f05eca1f52e3870a4c5a58ec621163a4b8c361885b09ea1c443eb544b803a005403f544980aa113aa23c7390f694d6e138935aa88b144c3b148d18b9a23424a2c0471289510e3a886c8a8330d0ca0c544187860582a1fc0af15615066a0c9342a87b11c49a84087824a021a19fc33f00b950ee3a78751104550e63848606a86f4f3c0b154358ba212a2a19c47509514b5e42588c325ad50c62379368a85f50b439c867aa85b19ec33c85e10c1d4ffe12292b881ff00f407f45df86864ffa0fdc1fb0bbd03fe0278a3d01fe281aa07d40509e612bc0c0940ea8031684a00542b82d20752a14c255268d080621a8201005923ce3298cf28f7f091c31845bd8f7e23cc2de5427800e21840a754258332507aa11c38906e548ee01f923aa2530acc1549128a84302c4268541fa65a0ec40be848702bd507619f80e2a8371d543a8858ea7a720345694131807e04c49e9454b8e9e152a0e9c18903a642b2a0cc02725c1505e1f987d88c5318a42284907890213a422846178bba241c30b541583fe0cec11654138ea21d4c17386890d9550461b4836d05dd1b7636e8990a81f00f408d80ad01c1503613a826506e54946173926894d705fc0b041af835e29ac928540189ba5002a05c0f506e550260ff9342a80f00b40568a74a80b046c0568104937326e45875251a77206da041c46f01064944226540387ea0bba0d7c03f009e06bca014a6b807e013c5358a8ea80729ac1b953d583564f540b1462384da188c33c422f84ce08baa00c1890ae5209e4568826a7ff02bc0bf92e0a79315549e448a785821ad2448c6b5114e22429fec089009e00fc2d950ab809e016c23f504f85b202941f8831e9e7f240479f817302f242aa79fc9011e7e413a85bc223216d4fee11383c906453cee0098f3aa7f30ca4196822ca7ef2b14234862ca453015c91453f5886211f44bc53f3890e1a8a9f8c05915494fbe16c80a4a7db016c49a819f15494fae3a9875527d3016c22853e7895e13429f2c2d90342029a03cc07901094f8e214827d064529ce0928a72a5ef1a0c3505119a23205e482f492d80f24a8416c82d5126a10c40278089007a4ee453985b30256453c9e3875308a101e695082d9126a450c027827f04f6) (ReplayFast.packedGroup 6 0x2cee2d09392928b063c4a2404988ba01249868b3b1529432e21081f69ed71af412386d4876b15641da4b419ed62d049cc50c98aaa42e60459312a15b1a0c3458608a0fb4f5c0d5886300b2500c052506780620242815c04f014d3e3e12185e90c5d2fbe04481ff280d10f626e8bef08793e2632c921e85330a641044f778a8640e278fc1ef072603e409e425d866a4a1c12e4ecb8dfa51da75fc7190e0a1342675cd0119fa1fa46754eb980820d0c11640f781ea03dc0504e639cc648142cb91f29d47167460b8c2b0a023022737c7df17ed39aea298c2e9cc716642d191ee9b7b167490391f10b5e47f26b3c36d06b604fa667d26907f60282625cc4b22323e82625cc4b1ff205cc84a4c4b82ea05dc7bb4c1b8f060e925cfc57909192e6625b80fd01712cb639a8776964b50fc2524af797562e7c1818b9895c3220c75e4aa580b61132539c7050e320ca419780df01ce04a42684a6b84e6180411348db86560ca446d487fa49a0b0443f830e944701d4038802c839314cc26841c1944607240e08cce9447318c0e28c4a925b050406f490f86c20d94195832f02b6492c9ee48db8f620f42442c1852791220e2478ec4865b0cb419592d490eb09c4a5b486785ba19f436248638aaa4f5242bc35706ca20a62a081408f7703841c680e68eb309cc3009323079a089a312c05b08620224988844d138618949b643b5815e0ed4535468f89ea1c443474749820213d236ac5e70c591ace0ba8fd686830d0430182268cbf0a349a9860b045116d630a83250da6146e3dc86b28923092c90b446d84e61804a464325809245aa10ac4dd261a1ee40efc8c511d615c20d7c55503560572098c035026104de0578a6a8263094c9a3411f893212547eb40ff870a0962005c00b01fe450c76a400b801603fc8a184931fbd002e08f80ff0016450c76981df2385047e07f91431da6047a07fc0ff024739c424b8ec681ff002c138803f01fe519c08fc00b15c2047c0278131154903fe09b800b007e09c4091946701fe126c5708fdd27f6398c51e4137892203fe0918f99024604dc00580ff035e08549fd91c0842b4ee400541378246002c07f81371fa64ebc7e840ff947a39b407f41378246002c86f8453026e06bc51e8a07057a06147ed8f6f1faa492430a86cd1fb21ad496e890f1f0a218459641af8016013c9208fd2826f002c01f804f1f5e3f4a091c4930246002c1388137147a281c9d782d505b23ae40d741378016437c8d4846d27f612648e04123892e048c21b800b04e200fc10a8635026e519c0efca3d277203fe005827101fd04de00590df1d7a11e49f091bc8247125c0058ae1009e08540ef9241026e048c75e8aa483bf18d42b38437001609c457090df11d211e451e8a0703be0b5416c8ec1035d08560058271237628f450393bb05aa0b6476581af835e4ee20efc437228618d451e82d50c62002c5708a0701ea1854138803f009e022426e8af90b662a941cd8d688017450c00581df1da907ee414865e83bf002c738800b03be124c75f41df80164fac75d8a3d05a23ab49dd82bd1d4e3b347388615055a4dac59286d311063b6446184a7142a172c76485d71d85002e8a1800b1fbe002c8a1809f892e475a005c00b00f339b401dc4971d89002e01d809f125a013c03c800b0a7211cc0fd400b8076027c03c8325125a46bc01d809f00f224b47e8803b013e01e40ef803b013e24b4880912f2356432401c85a102d2062451e82bd05a20b5416c91591d460ab40fc8b250016092c44188e710ea15d410a84990f7217bc8d9931d236d077e01d8a3d140e0b548ca409f864a00f4496804f27ca04945118a73013e24dc9a281df062e503ca02852703e90c96914923306b2453a07fc2d505b23a8a03cc03b007a013c03c8f99064a28f45038faf01fe0b640c2914f1fb6114c23992291faa49247ec4325866601e601d803d125a013c8a193d9147a281c7d780ff05a20b5416c8185229e18c42298473232a48a424b84a70b260c9403c91d0864b472488490d125a6476a03cc615178a01e415690e7249244ca03cd0ef2492457201dc04f00764f940eb8a3d140e4b3415e82d105aa06140cf8e73126e02142358079225e41f47e890c922b207e415688671e3d01e6027803b27ca075c51e82d5140e067c49b90cb1f1e39cc042846b228e450c03c8631030a0b4415e92cd064a3f6c7ea8fd90c2a137460d4325892e474c30a851b226a4dac192906c8a371b4c25385d123b10c968ae91612172175c4318f1e83f74bcc8d441d7a0ce03162498324807701e40eb8a3d057a0b4416c803b1f6e39ac7378f6f1f5a3f6c7cc81f9094a11cc2358fd51fa207ec0628fd8807700ec28cc497226900ee0eb803b094a11ac26fc497235900ee0eb803b08e6129201dc03b009b125c882403b83ae28f48a180790076281c0c282d905a20af46de804d018b48a491989372779013625f804d055a4594a2884a6809b0be42528453116e185428c8b25251e220c44288810da6215c4618871121e3e2457b85d70d76137c003804d210a05cc0624519a492458225fc49723a5075e0eb83339fa60c962478fd683f7042c22d86150b42175c26e88c1118e23144308881122a237485682970d6a1aec28d8519254e192c3dd8759097e22bc0fd86fa83af124c89884930b6a013c93482ad05a2)) (q (ReplayFast.packedGroup 6 0xbec7a84d67870a4a62673c6592049322e288875c9903340c6408c9b19ce359c670464d991619326adcbbb179219445e148998eba226449d4cf182ca4c3495e4c239ab6158c6b74b958fea48125c4ccf118462e542b48b88984715ac2b68c22a5d7028417652e383ca36f61f881b693cf0fbc12294228b3b16746de482983ca20a2314c9f113ce035a152c08d059a080c9b182a480bf017c3144cef99de1fcc3ef8d008473033c06d83ef0471279e4f0850f13cd08e61c6942304724ffc18e528983fa08a28d8cb6b16da14445bc4f5184664b8a727d0f103ca4fc44144e4d8d322dea725d32523a535de49b812e99e330bc60b856f171519ee300867a99df33fc68187e71a0d33ae6758cef0ff21f846784cef9a061ffc6774d51a7b23fda66bcf51236211648df4c5b99ae316c6a886450cba35da70cce191c92325431f8c969c9319649754e19993233f43218cf899a71a8c9f9928890530fc44144c8b9916191432e8c949917322c3238cd2998b32fc3228cc49c2f12ec3cb871a9c2b1d441f9942284af0e1412b8a910ec135ce3238c369ae30fbc3a98247284530e63218c3899af316c6a88e4f0c9235ea414d36b0365193666b8c990c9233e2320c1ef105117be2f78d731ae118ee31d864d0c82392432b8e4a8c8319143208e4c8c9b386470a863f1c2d18ee31d8c010c9a1944727536d82ee2af2661ccc319921fa4666536ba93a056a9acc24326b135ce329864b146535c651a8b350c9e2c7a31ecd710c7a39346b98e4aa6b30924943534580b249a299fcfd7092646ea992c4971fb54c362b1856118114bce07f871f15221d72674c4dd130131ee63d8ce919c615bc6784ce98ada15ac6744c7b98fa31ec2b48c82a5bf016405042d580b20b5405352d5a57a2dc42ae8b6ca57b2dec609855f1859359e078838510b12af66538cb10aba329211ecabd089a13ea11cc38d06520dcc49b8d67047a08e4943c0db271d035611e80d4a4f323bc456871f0f021e7415783a4a0931e041f4929f224a25241559048a4434af422849c58eda19e235fc4870b22271435f83fd0b8a1f52433c67d01460b7443392df014a1b1c918869e8ee71dcc56787310d3d110e0c7922081a32de40688b73259a2dda06ac239005903465bc8b7701a22d7c6bc8f891fe619645bd8b6509fa1d7c39e872316da035497d92f281ab13f4269895912ae037406a8b49216e145c2868b6b08862dba068cb7912b2255c9438b65161e487c27e86350cae18fc5b58b75047e2b442f08441088a2dbc984850d0e7e2d24306839700f648b40689278a50f15343a0821f250e4b543af87650e4613f45b680dd25e72d2428693e716dd4b5631f8b7525a7178430652cd8e42192c3af52878c6a1d7c3b287210e462dcc5b6867101ba2dac28b8b4891c3077443788e10ac94a1635787e707d61d7c44c87c0a4bf1e343e9523586864cfa8ccc23b05e913e6044925e837724d4050805709f103ee4dd83ff036a06ec53b80fb02c142ee82489289ebb1a0c1504f45806a019279bcf4522564a1c79b4f459e8a46641278f5c9e8b09441298f448be717cc8e94fab8b964caa7bec43108fd347e3278d1e9e3317941044db78e2a1c3c2ad4d758dfe36da691cd331a461abc69b45eb8056082438a870f0bd6513a6b9c6431ae935c66b88f191ae618e46bb4f198ca6191c7244a4994921d7a6b8c6590c7e192c6b84e63a5da1d7a6ddc7830f7919a633480be929b1aac4a64db78e1e183a6d7c6a91589040e4e1802d088e040c27c494d8f7a1bc448d894c8bd3090c2f482089a3f084489c4d1786ce0d64141443f8dae10fa589c03116312c0e7be923526052c06042808100a644fa175c2eb014d2bce25984b102c12986484891894934bb4378461b8ff6102c30d90ba8f4b1e043ce92e911991e863d086f50f4928e6194838b06e528c61f881e90375285e1fe8f188827198c782440f88260d2c207489b8e4a226c90f4a0d88162c0490f4a0b94162c4c579856f1419282e5058b030ad6285a2cec5670b3a398a50ed2851f55286650c8a39143a0bf45184a39860e0bec5304a19949228641808a389a2b34546d78d170ade36ea68acdb71a2a15a468f4db78ad615b46db41fb83f6231a947c24f250f095489c4e0d8f6e3832932c24727ed492e9f593eca3f70a9c9bf4f1f8a563c7a8c2c0af23f5306e1f48c1a8533090414c48db884a236a1a0c277068113b62a884eca1af0144a024d79870a35e274cc101230903f607e90d69107220c74c4ee391063b8a28dc3250c2a146a924c78d0919363e6c789f5014949062df84a6914302ac0b788a0a4671174986521788b64e22903c109128947ce0cc8934a3e314ac2c851ef81464abc4e4488f8eb63042041c05501050ede233888e835b06b41db93c8a37b015491d487f8dae21fa5d4c615175146a6361885b14ed4656239936ea30b15fc992516b88ea50d2894c2b7225145861858b96a2b72f1c5e5869317851b8637091e123d21ba48c346e18dc2461436f918a8dc31b9437091e4a29f49c439f871509a109761bc825c93531ce44d4860ea287004c00d8080a25f0acc15b91489cdf3f5c2608f6e9c1f0bc41fa82a29c1b383c706912f1cdd383e3f387ef0fc2383a898c715145944be40087eb0fee397238cc3650e3213d288ccfd100963d8286fd265012d) (ReplayFast.packedGroup 6 0x2f2c5de93f1095a1c9c49f88b30985274603b838d06864a2403d813891fb0f241e382a50a8233c42e1852f13be0eec0f2861f1fae0adc8ea461f977e2f2c5db8bc916c22ef45e08b810f021fd49528f3311f917ce6c48d711b7d01de1c680db00ee04e22e1c2a50a820f1c1e48cf123010a961e383c9071a170c15285f30c822e522f9c2a50b860f1c1dd83c9071a01ec2f98abd03de176409e8475019e187c20a800b063a4dac6b8863d073e3b344e889d30471187e1c6842f07b60fc41f983ef21e2187a2f9c2a5173a277c1e485f322b6466a2f9c5c3054a3f5c4ef83c707760f241c68423082a002c09e80cf06864dac2f985d9172917ce23a9117226a47542f98ca8854b2e742e189df07920e346488c23216a01ec03b80731b460a947ff8fc91fd63fec2118699027a3e7c1a185b71f62083c6b742a593be0eec1c68db90846105409e80cf0686444415c8eed28fe0a94a1151119d564524a1182b1054a449a6dccdb9233542d64ef838d027e05041a184232256466c15c8fc89b47170c5ce8c911846277c03d80771b46466c7e48db985620ae48a889fb2255368e1c683c70b862e746488c230846105409e80cf0776002c9b58fd7222e2dca648c9df078e0eec1c681ef0c8217642e9813d00f611d42358343192210bc50e83ef035a0a747c7863d27ed324618e8d710c7a44e47ed82b923c1308e1e383c919e109166488203048a0a725cec5c313be0f1c1e4838d173a07bc85a813f0686308a55ecabd1b464e4c6dc4da38ac615846d150b5973a105c0f281ef0b860f1c1dd83c900f601dc85a8f3b2512056c86dce15287e508a85acb9d024a105c0f281ef037e170c4ef83c707760f241c683490dfe42d2611d1111729157e2af8c230ac21574646455f9ac635bc2af8c9a972b2f2c5e48cf1178239f45ca50b5a22242d43eb92bb19e22edc5b08b811cfa051c86d511199e2429285accf107d92f5e3fa87e31b910fb65e58bc9179a2e045e08e7d0fbe0fb25cec2f90b86277c1e383bb07920e3409e8141085e033c1a1807b07b60fc41f983ef02b62e7485a90a519e217645eb847522224e245b151118ac60e7c607864b18152f5e5d782fb17ad4296897936c973b0be430fcbc717922e5c32c818c838b187c5e08b61038a2e0230fce7d2221170e4ef83c707760f241c68427084a106409e814101b6033c1a1807b00e6187c5ce87511c2a32442e190a5225233c49b6cffb056a3ec2852ccf122b639f490045c3878e0d1c1a183bb07920ca42e18a1d040a3ca485294b526da5272a5aca1d1cfa464a852d0f91f2e42940b88abc973b0f1c1a18425084e0eec1e48cf117393ca609b83b51e513ea61558fa8a93b3f1c7cb85ad143a2af46d185631b713246101848b0545308e6118c90a727157c6d54b9d973a3fec7d88fc91fd60ad473e4b9d973a43e488890eb056639f65e08bc90a1e2ef25cec7dd1cfa4e4c0b48b9d27e20ae4159919aa7e32f2c5db8bc90e3e436273ec4992291187e1e3838d084e04f406d8343019e106421289df07760f24409861f1c2e18f450c949d09064fc473e92b8a7e344e4934936b27e152761c6813d0c3e0d0c70b863d22720f1c1dd813727e128662e185f51431385e1a380cf01b60eec1e483290ea635c4a118243292e122c3cb8a292939187e1a380cf01b60eec1e483290cee4a046b894230c3e090ca4b848b1c2e276ca4ed35926c728642e1448b89164d8aa4bc489090600b20c6cbb317962edc5e48b81179a2e5c38f87df031952361f8948d03653e4e1f792b89e2f3c5c7c950b598862eb461993b90d32083c85a5477a8ee2ecc1f28bb694630fc4518948d801610baa3bcbb3178e2f2c5e48bcd0d5e1c7c3f092f4a8a318f47665129a2522872102c4350652508c54b82050059513e06a9423082a0a1268bcd17085d09961329288a87f506c748500f807e01c4807540f868608249435405a80a2e2c1f38be4a80f33c47eb5405971630b46158be5185e051c38f87df0f49500e1c680dd0a6e04f28f8d1f10bb14ffe01f923b94ba020277ac27914ba48ea748c74f0eaa2e247488ef527f74fb49dc51f1a3e217529fbd13927e30e7c9c94fa186de4fc21cfc39f21a205ac0b88fa0a5ab01647514cf199e24b5284dd3b927da3dec5af8b6d16e22dec5b986530aba483a7bdd09b02e205bc7bd509b9ffe05b484d53eda7924f540a393e596e24f863fa8b7aa7ab2fac3fa8be4a7932e2c3fa8b92a7732de45f4814717212f865b887f516f12e7649f8939125613645ce92a7188a30bc5d88d6718292e765f48b9d17c2359c5f2539396be2dcc1078b609d470d9c1b78ea2a56b3f5c88bd0cd02d24412801d1171fee05a486e45ab8b56165480151fd9f3205d47b74ea381124ae493449eb8b3a2e247518b7119e247f24efc3c90d4d2776245848501a925ee4e889d301a916f627b89930a1e25ea1f6c77f0ada0fb42de43a787ce0e9a215c635071a0a14215807500e201ec10f821713ba261c32889f313e200b24c3c9eb130e00b24eec9dd13be00b24e5cb6d0e462de21d5c6af256906363c083270e8e08cc1c29025124e1364469852313964a7c0c68191214a0b041d548998a1e1fa444c538f96f62df43ef8b78996b32f465c87e919694e2617d8b5ea6ff1514992c66d05e54c3639187291a054af6469893a9ea3))) (q (q (ReplayFast.packedGroup 6 0x3743a183c9071a0ca405580cb027a500c29d93ff01da063425984d6831b01c410b803f201e13dc4ac85611331032e20b81331ce61c2c26a40ab807e0992017c07725f6277c1dd838d065200bc05580cb194e274415b82a9171a45d2065c0ab005e0f1c03b92fb01ba1d0c4ef83bb07920e3401f93370272135c29b853b03ca109c579818d01960adc8cf93ed218506361e383c916f2310c2d18c2a8197308c9f29210815701dc97d83bb07922f0c5e480ab172e194c0c680cb007e4cda065c0ab00ee1d0c97d838d0b86032a055c96312ca2f0c03b80dd0e864bec1dd83c9042e02ac6ad818d266e13542598a22831b2f2460c8bca815714ec03d9336805f30d403b92fb01ba1d0c4ef83c908020e3408383291cf63fec7e4802f17962f0c5e486930156032c1258315112a20dc0c68ff90ca2356c036807b1e19063613c822f082e04e2065c963179225945e183bb07920ca479d8a5d172e4a241008f930ca63854a1183db07e2105ca1b818c81572f245e183c9179601dc97d83bb007e087499b8f0d172e13f429b82551add00be4ef8ffb005e0aac7dd402f9cf601dc3a192fb097a0f1c1dd838d020e0cc419493271ad60fbc6b889e714ea0b84345868d28463d947fe871b04762bcc25789fb1f1a114401780ab1fca032c92b923910a530d603b80dd13be41e484b8c35056e3dca61ac07701ba1d0c1c68c350a76135409e9091095e07bc97c4c3597922f0c1e48bcb00ee037497d83bb1ab6425477a9337183313f429b8d6e98171fd45e04bff9c2a3f247dd8ffb1cf60aaca1183f10b1e34547fb4bbba08243948bc82bf132d118e1f883f3083247c21a5c46319ad01de5ff8bbb01b6033c03b89df078e0eec1e4838d065230646058e7119523e147ee816b1c9a0d2a605c3c717fe0f245b98c0b0ac630d260ccc1900ee3e62654d0f1026e20a4547848325a92eee03b8fd7078e0f241a58c19078e2eec03b83c9195247f45bd4ca98d321a5c714856319e5152665485491ed132a60ba816b1ecd30661e383c903de33c45ff4a1d943a0ad47d44bff80ee3f5a5f3ccf11ff52eee03b89df1fb92af6148915092431d74480c96b21b1232e86c92a50efe366a3cfc79f12d61d8a31ec63d210605cc882463d82ee05e482c45f187760ae415889211d56449c20a8245284501de24b807686972f2c5b085631779099e1f883ef205501de1a581ef04ce01dc1e383bb07920e3455e88cb17fe2dcc6198c0b17ce30d438f85110f0217c415b82b9056218f478f8139120230641d488af1166131c0b990f321f24d6c875463d93be036c1a19141124204b431e45f193be0f1c1dd911b0be205a40b983f121c243c484b48cb87920eec03b8267157a232c4ef91d4957b356c5e48bbb17862f2c5de8511157a1fcc5e34abd99522f221a5c26700ee0f1c1dd83c906962af46ad8e7d17922f0c5e58d6f97821fd4654cca927e10d2e1e383c919e20d2a654c96b257d2e366b59327171a27ea653d19b1d6a36e415891511ad64c9c5c6c68907de08ec53a82f492434294895434b84ce277c1dd83c923aa0ac41a588cb8d321a5461f434b984a30cc6058be7186a1fd438f878121b224fc49c892b09b24a641a583a48be3277c1dd8eed2236508c0b9909701b6033c1a1824528fd168e1e383bb0be21a6446590f102be056c95d9097090e009c905817309460a8c88d91f722ea108c21385a30552467a465c3c707764384611816927720d0c88d87f5214a108c21391a68be330cc5f38b8d0fea1c7c136c781074e4ba486c426780ee277c1e383bb07920e343a7873704da04bc2a18cf10be204e41a4842303ca105c21394230742099c79d815b1242232a611d09721524382490d1d5056e4602465cbb716c22e040a390cc8be30f241e3807704da04bc2a18cf10a6213f43a789df077602ec1a18c23177e2f0c5e58bb7177a2f043a684ad0e4e0c9c3c0931b226a475446585f11241308e1a180cf01b6277c1dd90a51846091470a942307e210542c78c919712465a611c34301b6277c894947f057218f2136c077025e01dc13642a5957a329c6588cb30fc64832136c38d0e6e04b41a4874f065209b49ff83a108325032136c38d025a3bd41a4412f8e6e1d3c1c6832905e61ddc2138419027a0504a11826d025d01de4ef83c707760f241c682a50e9e1cdc2a2877705e61f7421384250832206c4088667027a01dca1180cf06860914a039129157a2f0c5e58bb7179a2f145e3872709870fa435592f4854b0f1c1e482a50a8233c426142d5973a0b52261c4c3084601dc152852f0a82308c239933e984718f4211838d02720d0c06783c7082a277c1dd83c90652308c70a942311fa3bb415c8e7a984709145ce861f17ae0ae4a3f4bd79ff60abc7dd4b9d9f4220a231ec423071a04e41a180cf078e10544ef83bb065243ac75591491f62508c72782452166449c0b492c28b871d4c940863d1dd5130e152852f0a820f1c1e48cf1098638542e181e5082e163c5c48ee92845170e1e483bb054a150429783c719e2130c70a88fd0b86277c1c690a5068604e403d84771e762744a1183f10832163c5c4815b213643724e8ceed056e39ea47ecbbf17962edc5e08bd727e22f3449c85692579130e1e483c7054a150467885c30a5e13f44ef83bb071a0d9c47e842f0fba27448528bc3177e) (ReplayFast.packedGroup 6 0xc1c357823307d60b2437682af01fd06ce37c84e10bf604bc4098419084a1f740f780cb0792196c26c88d3111a214c72f8e5d0f420c1c497887d10d2379c148823307ca0b1c1d18093028a051c0d98d3690d3032c1e488131cbe397432c812f060e2d1c20c84250bf62864017838d1ae2395c11a80ff04163c8406d80cf1d6a0b52429c3c907d21e0c1d392a712761ef40a2856725c6348c6998d710d5634ba32dc6f909c217ec0978813083210943ee81ef019600bc1e4838d10ee249c3d08e59060e214c7908139027a082c03085411c463ad432d94230462096a429c0cb07922cfc4098419084a17ec50c812f07760e3406d80cf1d6a508c16a8245157a37923d0c3c9071a1c8c1c28ce7204a1d8432e864709fa387c728813d02821d0e0398e168df313840978813083210943ee81ef2806032c1dd83c9071a1be47198df31c7638dc1838659070a170c43b89271fe613f40a080611d6a097c11894228b871e0c26c88d3074e4a9c49d85c31a551be627088130fba07bca0180cb07761be46f88def1bea1c7c6bc877f13051be6270812f10261f740f7940301961e043598e311c721a5c3d0893909b2234c1d392a71276170c69446b38f020f244098419084a17ec50c87dd03de500c017838d070a1c7c86c893f127224ac4698ce7204a1d8471a8ae70cba191c27e83e90f7a3844715813d0d524d6420944e18bf6204c3ee81ef2806032c1dd83c909c235846b28d5f1a92358c1f4871f25ea1aac3578d5d1ae2350a2fdc12f0832109401783bb043e153406d80cf0bf5198603d864089c304bc20c842503de032c1dd83c9071a138409e80db019e0d0c2fdc0ed048a508c7558eb5056639ea2f8d2a71276170e0a2856725c5138640987dd09fa15042e085c309c205140a392e31a1a343c6858d110e46195c49045c39a8e353c6a68d4b0cae1a5c394875d0a6325ac3d044e189c2360c6ab8d7f1b0a1c8c32b8781254a25ac3ae44e1a54e1e0c45788b11256250c9528d811aaa35f439186570eb904be40984250fba07bca0180cb005e0f1c1dd83c9071a04bc2a6813d09fa15042e584d509c2059c0a285311a7634fc69c85c31a8114c60b381450a6236a46d68da71b223fcc9c892a68a63059c0a285311b2a370c6e285c38b464ba4953453182ce051418085c30b4624fc298892b1fe6365a2e1cdc71b16367c32e8d710cf2312a2d1c729119514c649f8939125613647f992a71b9113866578ca5196232846568c850e46240467344d5934a3f22257c7090c1d04be06780db102607bca0180cb07760f241c6812f12c651dc4b28bc9177a0b542808755177d0c564ed82a4825f0d0c06780db083210940f783c707760e341948315025e12bc096828312c6259406a44af871a033c06d83c707760ca47f58ee7284632a40f5897a862b07bc2a08feb1dce32a40f58b60825f0d0c4098419084a07bc06583bb079204bc0969477172e35c433c8f36825f032c1c6832902823b9c54b8e170cf2316c8ff40cb8196206c7bb40cb805e4dfc065812e81db03b47d88fc9054e3eea076c0ed05660aa489340eda2560ab48a840cb819603741e383c919e203b2117d0a102ee05c415690a281db0ca43a780cb019e0f1c06d83bb071a03b418a822f005e032c06e80cf068614c409483c701b60eec87883c90e821d3c1dd832919a619843078d750286178c38b876d07b612bc801858f09670fcc36287d4895f159c1988d1487b70f6c2f8947e87b72f5c7d8433187e61f5a18ac22f06520f2401787410e9e032c06e80cf068614c4152812901b60e341f782d5011626c40888a652006334c5058d7510221f5a117c0cb01ba14c41178315017613f41e383c916ba2db45bd8b6f16e203c42b5872911a90c561e483c70196037467842d587de279c95c42a5886a334c307422f86520eec1e380cb019e036c3a7838d01db0fc4a11882900b214c4094874f19520b5497182a50b12120c75140cb871a03b40178f2126fe032c29e85430a6208bc09c42a587e6204421742658c7a3e643598f6e82cf3cfc2a48f8d1ee6059c7cf422f878e0f24111854d0e9e0eec19480811602450c029804f13ce0fc41f98419082a056c99383a10c0208bc79f854917fd08be2c7840118f60a941178cf1042e2ffa117d11f242a468490585b1177503b606585310a8614f4017838d1e424dfc3a0874f0652079421383a10c0217ec076858f032a162a10bc2b7056245420cac78f24b903b62548427082e108c1e383c9077603b410b8194843b3e147eb816f1edd085e6788b8914ee057c611821d042e3dec871421d971e30a42b58c1c842f1b94371918e832b33c46a840ed878e0f240768cf123a103b65ae8b6f0ad62dc2065c02f26fe04ba017c38d00ee0374017853d027a109c81c402f80ee037497d838d005e108c09c813d007e09c429d923a805f01dc97d820b01ba277c1e383bb07920e3401780cb266e04e427e85370a7614940df81e5084e03b20c6c0f10ad60652076c0ed031a30b45f58b93184208062b5814707ce03c40cac19510d621a446b88ad09c21be41d3418d8ac230945c58bc1182e2ff45f28c2b0e421a640a383e70e9a03c432883270f0250144668e15115e08c446783550bee0e142ee8ba7047e309a076cb7316c22dec5bc8b710d321fd424b9008819700bc1e3807725f6)) (q (ReplayFast.packedGroup 6 0x7bc065838d06de0f941a1842b028219042e0867918b64b8c89c90fd054e3472215c343019e036c40981ef280600bc3a083c9071a0ca4096831505aa0fae3648fa487cb04e409e90630a82188c62d905e84930644097816f1026106421281ef071a0ca43a9922f2846092470b929a874b032c1e486af0d560e9412587a11bca35c472a43a587920e3461d83291ae248bc6a242c989b2234c429429d832204bc40987dd03de500c06583bb07920b2414e892709b2234c1d285631cba214c70043a59c6a37bc3c192a712760e9c0a2856725c6349a164ce590ac638c214ec191025e204c20c87dd03de500c1dd83c9071a0ca414e82c9074a35c41f285631abe38ac330823b1c22508c32287550eba142471343e5853a1f747198d7d1ca2198470f85110c8a1d721d2c3e50ac6370c6be8de31cba38049178291074a39421f2cda71abe375471a8def245e0a4471583a58d624492164c3c903de500c14e8191025e204c20c84250fba0e3412581d3027a0504812865d0c8e0b242b18e110e8638aa164c24b1026106421287dd03de500c1e487a11c650a76391871f1c65074e1c284fd0a821d843b287230e3e197470941919026106421287dd03de500c06583c707760f241c683290366074c67e89ed195a33fc68089ef0e3e1e040c88927053a32dc14891250d6233dc3a9922f2846325c9ac8385027a13f43b0429d878e1f74212841906520e341e483bb019607bca0188130366074c67e8cad1a0233fc3c08191124e1c7c66e802f1ae20a7464b854d0cc208ec0678cd50856322a14ece49204906461f48747064e136446983a518364a9c49d87bd196e0a3c0a285670d524b8c1778c7f046208ec0c88c97070a148a0e9c329071a0f241dd83c7019607bca0187dd0832204c0d9829d195e32946588cb30e3e1e041f481d3124e234c3de89ab0d56327c6b88caa83a732bc6738c85245e198465181d319150a7614e8329071a0f241dd83c7019607bca0187dd0832204c0d982bb1a063384683930d058e249c1648c9b245e19840e98c8b19b10b1e3c183e909b2234c1d287bd19761aac6b88cfa85771e0434b879d261a1c7c66f429d86520e341e483bb078e032c0f794030fba106440981b3127e24e44a0892b09b2246c14e824b05760b243c08d79074a32e46b88e19058d0b261258813083210943ee81ef2806032c1e383c91a061e8467042c7860e35e434b8cf91a0a1aac37642bb995e35e4658429d9272234c194838d07920eec1e380cb03de500c3ee8419102606cc15d829d196632141f4929f245e1aac65542bb9936341c91783e90f061ef43558cfa853b24e446984d906520e341e483bb078e032c0f794030fba106440981b3053a327416383e9253e35c43558c94853b24e44698329071a0f241dd83c7019607bca0187dd0832204c0d9922f0cc20a7467c8d0507d21aac94f429d927e24ac38f81d323621d720e9c657294106ce6508cc7199633346608cc90d2e1dfc986879d127e24ac6bc8c89245e198465f8cc5191504be3ee80cb078e0eec1e4812f0bf606cc0e98cc71996332464486970a6235e20e9c1b30bf604bc4098419084a1f740f7940301960f1c1dd83c9071a074c45788ad116224ac4a4894305761d4c6b894230486092414e8e17027a13f416483e5193a326c4d58c8687cb3fcc1838abd19710b2667e8cdd19fe1c8c86c42bb83a622bc49581b30bf61f740f7940301960f1c70c82bb19fa337464b87232049074e0d985fb025e1f740f7940301960f1c1e481d319fa337467f8c970e461e0486c83a5127e32dc4958d711c3240920e9c1b30bf604bc4098419084a07bc1e383bb08020e3408382bb0ea635c4a11824304920a7470b813d0b820b1c183907921f245448cb829103a64a9c65e42c7993a0fac64342bb836617ec40987dd03de500c06583c707920aec64c8c95191a327464d872309850aee0d988130fba07bca0180cb078e0f2415d930d19be1acc67042bb8576339c493892911a623bc86c8cfb1a0e1aac1f48dba857733e468184c31a0906ce2fd812f083210943ee83bb09c21be40d98729058e1e0486c893f1272250449584d911a6222c1d382c907ca0c1c34b82bb01b6033c1a18eb52846091407643e590261f7406583e51a6217c472d43e59ae20f244098419084a28643ee81ef01960e341948385204a1d843238c5b09fa14046968b2b0c8201cc09e8d69250e09049e342c9825e0b1c0d987810fba1be439490d9127213641d283a7127e24ac270881301960b2422c8385204a1d8432e864709fa14046e88ddb1a42377c220857f11d10e9614883e5074911666f08e5b07d70a4460d42c98fba06cc37c8729058e43644a0888b09c204bc21283bb060e1a5c15d834323363d7407642bb825e10940f7802f071a3c8409e820b0b96269415d42c78df206cc27085fb025e204c20c84250fba07bc06583bb071a0b1c3a98d712846092470b813d0b96135418382fb1b990b1e39482c91c0e380c16386970a610b26394877f254a24fc4a0892b12360b1c6fd8dff0c861aac18386970dd90b1e6bc8df9204906ce37c84e10bf604bc4098419084a1f740f780cb07760f241c681b31c02381470480ff860e19641c287a1124e24bc482888d10fa246c07f8dcf1ae237f411a86ab0c32097c378806108b219046f540ff8cb2) (ReplayFast.packedGroup 6 0x326c4e78c89139a323464b87f3057624fc495875d09fa140409e8c8f0eaa08e20c8c3c9078e032c0f7940303a60e3406a81131ae2386407f83bb0366332c67f819119de341c81282c7124d06460f783ef085e242c0c892a30ace32020d9c38507920f1c06581ef2806074c1c680d507de10bc17c8d7107760ca40d987511c2a242c0c892a305ae08c416685670faa1df412487f319ba339497f8c7e84930e1417c9025125e24a443e88ef04b21e7415782b91f8106ce1c281d319de40940d9892f125221f447782bb1a0233dc1f4823524f20962089c3c716c603fc06583c707760f2408941d3a61a1c7c670412f827a35dc0a0411396be2dec5bc8b67224222bc4958d7916ed03fe1e38b6107922f2c0658bc907762edc08980ff172e1e0419387470e52158c1c2812f07ce0e9c45788b1128643643ef8dc51c2a242c118835501e236c20b7c3850a2219743b1412f8e52158c0b781d3025e2f320e9c8b1128643643ef8bcc82df03541c68191170104be3c087df254a24e446985f11a31044e06a81ef2806032c1dd83c91a7636a46c883850f0204bc6d687df022605bc953816b02e23e9a0b7c8af115a24ac4a481d31276159c2e9412f83de500c1dd8d91064e032c6d4874701aa0e3470a890b032208c46d08d1307ce0e9c0788826822707bca0183bb1b221e040658da90e3e03541e383c9071a436449f8939125613640e983a7027a050468980cf14625234502882881ff03540f7940301960eec1c6812f01fe044c69d8da91b2235e438f87f31201044e1c683bb019607bca0180d5025e03fc017872902de0fcc70a890b085e08c417c819104921fcc1368d79070a1964497892910fa044c477825921b2082c6c98f210a0202ec263426d9a7209b4684424982de38541188729019600bc1dd838d1a7a365c6d983270f021d342568d1b074e22bc458887b0df6250c2ed90d90f461b7c34882491e4204e4105806104b509263a083430c1d06461f981ef0b0228c43eb92e3076a04e20b7c72901960eec0b78d971b921f841f492f50d5e1aac2f9416f8fe6168c49f8939125613644698d791a8234e43bf85f1074e3422097c1ef2806032c1dd83c91a7e371c6d58d99070a1964391812f1b961f9c16489270ebd04be1e481ef280636ac0658dc70e4619641c28a5314a203541c6875107e63854485842f046236d417c850115261d8c03089270272190448280db019e4d646cf82d51b82248c6c540ff83de158c69d8da91b2235e43f98781124e136446983a71a260fc421785f11b5a1604951831c81ab07bca0180cb07761f742128813025e064414e80ff0ac603540b78753049234ec6d68da91b2236946bc83e90d56284c49342498ac60eec1e48697074a3a4c75b83e502ea4fcc74481371d0d05be06a812f032203fc2b1829d1026106421287dd03de500c06583bb284608c40b78061054a1a5c1d283e5049235246f88d79070a196479c424987d61c7c71c8249254e38b44568d71129226ac6eb43eb8f021e743d2893f07d224ac71c8d791ac90f960b581711f2d0e9618382fd1ac235946a48d430e3e35c482486ab1ab90a9669d8dad1b5236446bc83850cb21dfc38f83e9124e24bc49488d310fa23bc3de825f0da21e720b7c41928460f24409842501aa2864097819101fe158c14e81ef2806032c0178741071a0ca40a081390c8214ac06d80cf06860a9416a93590d9219e462d816f1a76361c6d683010d5e46920b7c56302de0c1c17e8d4282df43f40bb8fcc81ab04bc0c880ff0ac610940f79403005e1d041e4838d0652087c2a6866101b6033c0b7814105060a1c29585cb06de410c1528cd301aa29044d18ac882df0e3420c8329245e04bc0c880ff0ac607bca018c0d078e00bc2a6812d019e036c1c68661043e1064194922f025e064407f8563053a204c3ee81ef2806032c3a083bb079205bca118281062a32a406a839f0c7e2ba20b7c5630eaa51240b78c15049237b46f48df10872142476d424987d21aac953894f253d05be0b581711ccd03fe14e8813083210943ee81ef280600bc1dd83c9071a0ca407f8aeb15da37cc71d816f1ac648bc10f854d1c5e036c06786ab01aa4494a118283051e1c24038940e82df0f240f794030fba064407f83bb1be6204c71d85c3124e21dc0658e371b560a7420c838d03a60c1c1c286590282018412f8231046a508c3a98e2e81ff0a744098419084a1f740f780cb07760f241c6816f1b323814704824901fe353a124c3c9077605bc54f80cb1c0a2a7420c8425005e0e34194922f043e15343308dfd01b6033c6f580d50a22508c1418755025a51241f58df682df0a744098419084a1f740f780cb005e1d041e4838d02de372c72f87230492508c3aa87530e12390c72b8501074a0d0c30683e50cc20a0c7129449025a0fae21c8eda87cb3614a3683070a823aca1d2c0cb0792397c6e5802f071a3c842a68139041636140308307046a095a124c0cb0792397c6e5802f071a08c4124854d027204f46c2806109fa0c1c983424986de0f245a28b471b960eec1c680db019e4d6406a82d5048a395c6c286c91bce1ab4183829122ad05be14e8191025e204c20c84250fba07bc1f487830592249c1d291250f7a252445692a7074e05140b5817102de0924733942307ca08ec1f543e58792204c20c84251432))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dea06bc02f071a04a4790820b0a9a13f421381e5037e035406583c707760f2429d80d701fe2dec5bc8b6716be2dbc5ae8b610e3e1d1c1c283270cba03c41f387631ea2249c5b185231ae208d45ba40ff81fe2f945f48beb17c62e149ea85610ad63dec87192bb241903fe07f8b8b16fe2e445c9865d27920e142b0871f0f021e7a07fc14707ce04bc0c68c2b185a03fc5d3412f974a307c61080ff8cba1e040a383a7115e24ac07f8c2b185a2e9c1c2871f0ec503fe1f3818d174a307c61083850fea1d9206bcbdf17f62ff45c3820116d501ce1f3818c801b0034092813309a60ca41c683bb078e00340f28417024a04cc0178f210436088c06580d50846109c06b81c5079201cc07f918b22fe33c47e49079040a04bc0e9420582da430c95d815f14ee32420e9ccdb19c61404676407386520e341dd83c7001a079420b8125026600bc790821b0446032c06a8423084e035c0e2854d0792157c6ac9193240a01cc5d687f3175d07163aa89db152e00b44e192bb173103fe0068133084e035406583c7079203fc039c02f019603540068427024a04cc1c68f210436088c06b854d082e07941e383bb07922e5467881c500e63fac15482b722de4ecc90041c5865202048a18053152e056c70a943e80e701cc6078c2909fe143c4ca8c1f005a2e6425b92bb1459035e010801901ae134c2de40ff860e2e52038ccf1038900361e383c901aa0e340388343005e03fc00683bb0196087c09e853b0fba33c413281c596da2d7c5bd89cb16f22d9c5b890d912d6359a08acd73187903fe017807101fe088c10f8080822304448a682b11f85044615582b71f6d03fe1c68071068604f4017821f001a106406a80cb078e0eec1e483290036014c039804f152e3854414936b0eaa1d4ca0d81670c9a31ec52b8ef080e3003421280d5019600bc3a083c707920e3479092fb025a01d407f807100a6385440e40ff811a18a406b811101da2904521850f149901d621a8485047101c6017838d1e42033c06d812d25f60354006842501960f1c1dd83c9103a1d4470a8f93048a49a44148cf101da0712006c075001a0d0c132400d871a01d41a1813d005e088c03880d501960f1c1dd83c9065203fc874853b022a02048a1882900a601540ad8e150b1e31ec00684151d222c02006c42f07de4c9c0c8918b218a46347e5907b205a454c87d8cc3196a00dc149800c83232d8c9c48b60825f4f8468187f919f903fe1c68075068604f4017822300e2035406583c7065203fc1f78d711c3204bc23b91e516f22dc43ff8b76825f151c3aa8b0081ff0e3403a8343027a13f4105807100c2035406583c7079203fa08ac00b04ce10ba07fcb6316be2dec4e58b7916e22d8417d82330fea095a03ac38d005e3c8406780db25f601c406a80cb0e820f1c1dd83c9065201d420a80ff022a19e4a369423152e090c24586a30539045607f83bb06520e341e483c7005e1d0406580d500e23c8497d80db019e01d40058829025a01cc23a831d025e122c1518115047104be011802b04820b5470a8755283627aa07fc3bb078e0e340178f21019e0ca41e487410196035403892fb01b601d40058829025a03fc039831d025e09042f28f190c1242b4351412f8e820eec1e4848b054604543518608822b0eec20a83c700164dac1e483290e121c3c10282d70faa18a408a84a70d4609b42ce8a4281ff1054790832901fe0dbc6bb40ff8e820f1c1dd83c91c2a508c3aa87532836064463d8c5b1de101d6096842f06d60d9c1f883f307de0c54878936300ea03fc039805515a2316c1cf8ceb19e2483a07fc36b062a0d9c01682a1215a3c6203ac36706d601d40398231005901d633c85e10c1e491ca188a8a80e300bc3a083c9071a087c2a6807500f601c40e980cf025a03fc332827f085e0fbc097860f0d464e6c78c848a825f0fc41e383c901aa4bec70a84a901961c546a9858f13d503fea59814281ab00bc1c681ef01aa03fc2a68661025e04b413442a186d60fbc18a802d05423c62134c4a50bb1074e1b38269085d04be097802f01fe0e3410f80d503de345c0e9826b0285074e1c680ff005e087c0f780d51a2e10540978741095e508a097c3c903de0e3401780ff27e6153406780db0cc21a8c252846313ba508c9ec8e708227155409b40ff83de03fc132811281ff03540f7802f0e820f241c6834301fe19042a0812f0bb206ce23a8142825f1a8c2ec84750bc6183207fc34301aa07bc0178741071a04bc21783ef01fe1784307802f071a03540f783c907761d04065940302260d0c0c8812f085e0fbc07f85e107e60d9c06780db06524e6c9238f190d46334c3198447091506463a9870928da316c0c88608825f0ca41c681ef082a074c3aa852b025d03fe1a1811301fe07bc065802f0e820eec1e481b283a70d0c06781ef2806032c017874107920ca414e8cd328da52ca0d9c1d303650a76a16814284db0f6c117c22f1cc23c5c0b58f7f055e3e4212cc7df176109269cd87170c1d08e6351860e8463179478c939b0c1d074e33c8c5b2272064415c82ad0c121c5c8bd41b3822603fc0f780cb005e0eec1e4867918b6312c3a08343227206448028609055e1c5c7de4191a7e604dc1cf411382260f1c0658b788227032c1e3838d03de03540898d711c320fbc21780ff28060eec1e481d30322) (ReplayFast.packedGroup 6 0x139201dc7b10602179401f803b1e1239b422f85c31fa100ee18085e5032a00fc2fe86010d3a1ce401d85fb0c56182422f8f571e9e04e47aa46098c1246ba01dc03b0b85182639c85fb0c5646dc09c91b48603031418084a51fa50c0601d82210bca06542fe86010d3a170c2fd862b060117ee2918ad10d8517963008e4a8b870044007869d0b864c4a249c7530e9e316a247c5e5091e124a2f9c4971e11124e24985e58bca12848dd45f1892e3dba2f2c4a9092e3f4a249c4931fad176e3a9801700221a7424687870aa24cea2e1c315089516be2a9933a863746242669034860330045d0864318050bae3a78546857f45845e34245978e2e5c1808bb2832b01e43c28751002e004400785fd0c021a7439c933b032a16bc24685570f6229dc12289bb07fe0ff417593c10082088418d803f0c02169c2e18f151e3a3d3c7938f3d1e820afc7a645c38b86176c839902921822c0c8c145db84aa2bda2e1d03323b6421c58190d08b4f00fc3008fe11fb63c242d38fc28b7b00fc30091cf1e9647248bf85a78dd2169a2d7c7b1080506563a881950919169e12a822117550c563aa87890629168e0e88bfc8b3b0bcc92280e4896f0e5c25b458383fe4e022b5cf9505563e5a2b0c66326a5157e25884d08a9b03e407a85908a7b0e4c1f7823106e603e42c8453b87e20fbc05245318e4651121d2c71f0fea1d8219ac317074901ce40d8072838b0cd40e292228a5f1fec185840a81e70e5c0798a23027d1496356905514c21bc2126c7250fd226e412642478ea6091c1b945238d86091c3634517a44a217a287cf8f0c5e10d401644ff8cfa1b0a270c2b3054e3eda15fc2bf1141135651e823b272d133615f82c322cd131e26391291f7e24347d944c7a2522872169c2d3053d1316266947289871ec41a19340896f08ec11844af86860f62090c9c90242432a256c7b9176111263aa8753089105e60b681792199122e21387b11e3511de061824c88db111c351446386fa226a22cc74101cd11363d387ad1451111e3d587b3145110ae10182df1e691066127803500d110561b3835905150fb62d392da87d7160c3a44237846e1ac447f423d81f208f21f4c53528a90f9e0be92c487cb19f43b943db84fe4d7a1d4d3ad08d90e9ea2a867a874b0e4411d8282859b0adc166910a86931a341d98d6a85ab3a149f58e96859b0b541968683011a0b3415990e724f618049d98605057a44241ce8e95265a0ecc853933b14520c9c883848d097212d48828349203a3c8c8868acd06aa3cac018942927d244021aac04f15510d260b8901303262124430814c864f1544246429d8bfe0a743514315896a4cea16ac2a921dd0b3615492f7092e43ca164cccf05dd0b1e1d882a3040e3ca215dc6d704aa4dca15ccccf036d01a60238069108e4952157c1b707fe1b24152c6c70bce18ba150c4a7094a0b749508866853b1eac38d429396be2ddc1858b6884db01045f7426990124a4a133c1e52769095e1ca877484930e5440d818c848b0fcc53b424387f62cca118c3fb2815085e3958334842b1cd41cd853d0eed01ce1cd8072840b1cdc1c7834884031c8428b876283a703cc00641c591f222720c6c7350a6a1dda0b7d25f08061a8a0afc34301c904e631a86a90fba1b4c3dc84031c42394c32286491cb6228c6bf40db8b3e036a099c36306c20d5c1b28e4102d639e2097c17702d23a3207fc467089903b6139822681bb114c25240db88ba085206bd37103a90356195832f0aaa4c62067c169030e2d72065cf7511ee3bfa039c5430eed01c62d785b1220500be24b8eee801b003406a80cb078e0eec1e4838d065201cc09c80db01ba033c06b8425082a129c67880711952508c0178b9d1f1a4fec7ff40718ea23a747778ee10b7230ac61687df185d00be194838d07920eec1e380cb01aa01cc006813901b6033c06b842501ba33c40768343005e32a40978071217a51ea038c415078e0eec1e4832900e2255c4ac921d289d03b65b080ff1dde4474654816921c5035e1e3800d071a01cc09c80db0686033c06e80bb028213f406a80cb005e0eec1e48cf101ae04bc0768bbd17962edc5e480ff0e46436449f88b3098904be3a083bb048a508c1f7824881af1d543a88eb51cf63aac15988fc80e7109c20b81e50846003406a80cb078e0eec1e4838d00e64cdc09f80db019e0d0c8788b9519e203b412290da80e7079406a80cb005e0e3427e81291e4201cc3aa85250a5e1534213841708460f1c1dd83c900e2035c9fd83c907760f1c2118417084e153403880d701fe33c4194812f1f923e34a0f815b02be02dc7dd855905564cec5f3412f99e204bc861941f02b6057c05b82170ab24cec8cd412f856e0aa40978c43180e2fac5d78c13172619741f383a3070a1c8c9c88762825f04bc9ea87f50e3e1e041d48ba718122ff49c8816e825f2fa4608878107521ca497487a281ff2f2c6058bc881af33c40df918b1ef63ffc871941f2576057c8bb8a7705520fb2039c02f025215341c68f2109fa109c0f28423037e035406583c707760f2406b8cf10c3e01c4039918b1ef63ffc15490e3283e45da039c0ff185a310c6108beb17264fb403940ff81fe30ac5d38be51716305c3a383850fbe4fb419383e70f0203c461788cd1c2a256c45740ff8fea2fa460f93b900e62e42038c07117c2)) (q (ReplayFast.packedGroup 6 0x188e2428483077a1e5a2eac39507e61f54a0b86ff28be1dda2a1c74f00ee11b428f848509062b8403886230bb217543b48a29077a1e5c3e780ed81da1b8c36791c281db470436c91e680e712cc1de848500560a8c2a184a704ae01dc23680730e6603b436f8a8914a62c8c7328783842644ea36fd37b1cca1ace3498a468a8711b428f86b30a861762359c0711622291434b92f08967005c01486b30dbe1934259821501cd1b7e28f86b3002e00a436f80e7042a192236fc25700ee147c00b801f0c9a059c4fb87f913d2150c09d8faf0bb11ace236851f002e00a406f864d0966059c4fb89d913421fe44f4824913c60304841879b211112ce3a7846d090a120c0158017003e00a49ee8a3714521ccc13289f713a61e9c4c3425788da147c24284350056007c2188257085e0d9c1f783f307e20a7c36380a7063618cc5318a6914be1aac8c486e523cd095e03b846d0a3e00ac00b839507260e249bb84b3090a00ac1df82a3098e095a259c2ff090a00ac00b8029098e0a8c1de83b10f050bfe5298a4f0fe6292a12bc01700520f2c4e980df04c90726732896480ef264401480770796120c1df8161090a00ac151846d0a3e1b8421181c90dbe3f7488590d302d225620e4d1e11fb6458c3cf82b113a501de12b851f0c9212140158077077a0a8c1e3825708da147c21a801f08622ce459a81c90d661f7c303834501422cf437f80bf05fe12ca359c077078e147c12b846108da10d459c8b3503921f7c3038b3d0dfe1e7203bc51f04ae1184241802900ee05840ae86b316722cd43ef8b3d0dcf16044dd46b384ae193203bc51f04ae1acc230846d086a005c014803b00ee0eec3bd80df01ce07bc93881c90dce12947be807b0fe907263d68a4a80ef147c12b846107ae2644236834302860d1c28f801700521b9c25281c901c201dc2a0811b1ef90726252843303911fd62e1879f8f3e3f6a3bdc03b0a6f005c01480df0a6e039a12bc2570e661dec1ca89d7074211b428f89650f4a1b9c3d6cb3916361e9e0158017045a121434c8fdd22761d8c15982ad0426461c8b28a21062e0a7a3d2c4a70f4714fc25246e78dce1b7c37191be8dcf478437391c08f432c6c34c8b388bdf4f2c7ee916522761d8c1568a1a8b8717bc2e14345886a00ac00b81430c0e0d14112479fa21205dc8e9479d8b020cc23c4c3ef05dd1e0e06f81670d650986183896484b709841a6825a8ec728ec106820f14f11c863908b3f10062c423a6c4971f850e1e32e8aba84030e1c10047498e7613423a3cb430fca2cfa266c7eb16790c6e18d8747099a0b148a64747a0460b0481447438db64dca39fc991132a1f9c4ce47298fea2aba390c7f70ffa2c3237dc43508622adc05f8a248df33f0c378c49723011866597864b162d16e630c85b916690dde3a887851451085e1bb82168da345f48ac82a91fa11b269ec8fc28cf71ccc30646478a8a01f22dcc647146511b62dc851f090a11b4766867b25ce3b5233dc4311d761d4c30a86d3165516e628f84851ada16e4236c07908d916e624286a30e9e1d44753868d0b72197459e8b350fd62aea2dcc3bf0cf63ab41568e7080e301c48dd85b92209196e32d8b39166a1fdc55d446188c22c3458887f316111ace4fb89ef0fe627ca230c46116721ffc59f44618ff21fd459a445588c23d1c7a584551e911abe3c2865d167a1fac59a468d94aa292c3f38a4e8cf7121401582a28cbb19743f788011685198633087ef0ff62d1a330cb3d0fca2ce232ecac70fce2afa32dc65b15861fcc55f465b90021fec59f464d8a3e19264ca87f31331190e9498a990cd6216a314c49722bd147e28f91e91db23b5c2364515817e2632282c4fd086610c44ca85150a0a255498789808c4700ac00b801f005213da30fc73f12f914ae241858d0b2214ac4ed42e580620b9230cc63f0c8628d2304c23f0c6517964c686ab1339176e39e822a81b3036429b84d28b872c6c5178659163d16f626089b288db121423645a78c6a11e44bc4535a67608a21a5c43106964fd228fc4991fc103be39c860681d703bc1c3850d01d61d82272c35d113d12c602a947c895716442c6851f14dd124e1d892c6891f038ca1080de890309c404240138f62004a180c6011fb5004e30080131fb6004c30084be843b125c8e84195892e3d32009c1d70026129a09cc49723b1048e8ec84971fc1004e00993d9002604e42ea82212762169a01dc3150439004e34e8601007604e403c80130ea606540208221002e00442fe848d0f0e4cec2ab812308ce174c9d883010b4e0c560bc84ab21050c06110803b02721a7430085fd032a01e4009812308ce174c9d885a70442005c008803b0f0e04e434e86010bfa065403c80130246119c2e993b1159e12343a9933b0aae12c418a8041007e16f49848497267247448668f4d21062c0c81741238bf618aa009c03b008200fc11080170022003c00985fd0c021a7439c8301091a0c54228847f164a14fc1328e19030605541e28123286d0c0601d803f001e180423e84810a4e114209cc03b007e005c008800f0c021a7403c85db0272241c23e41398b7e123423f857708a100ee11080170022003c300869d091e179401d87b102720d5c1b189d718b62b442468577089504e63d58221091e179401d87b10926004c300869d2676176c62d87730a6a) (ReplayFast.packedGroup 6 0x172c23f4387831e10f21bdc4350cf503b639980ec864f1a0c24942ff80161352099c433064d04be097813285a70dec42e426785be4d1212bc45f087d09261c9864084031944100422f8726099a10ac4b507d5084e1f993d2838b51b454541b982ea41420cec8751535063621a84310cd103963b18a2f1442084c50d40c38422071203bc3ff260101c628f807700e21984117407181861cc403880e502ca11b424287b5146e00ea038c071018603940b2801700520852038c0c301ca0594038846d0a3e1214241802b005206341e18161054600ec1d783430b7a067451f87f11489067600b8029137e0fa4070418d8a3e01dc33080c30e9e0ca439b8a2900ee03940b280710a3e12145638ac30fc62abc51b818c80ef030c072816500e2147c2418435086600a403b819d158606e439b929102c2063455787f9157506e606180e502ca005c01481b9042b039c10a80de837301c403b819d14da2b0c06180e502ca10d421983d325221cd455385630b1501de061846d00ed0676072819d02ca01c41ec419d818603940b2851f090610d421980290e6e4a440b0818d05fe1fec3fe8b08831b030c1c780e502ca005c0148f77031a038401d40c3932a06e40ce82570492030c194873d06ed095e0dc82570a3d06e6038851f0cb601c455f819d0a8601e41bb87390e7a2acc0dc86530c721bea124c4610491067601480e502ca120c0ce816100e2147c1698abf158e1f7c5618387049200ea1c3c51f00e20b4c55f8ac70fbe11dc56142d38a3e01c432e84cd0a3e01c432e8b34833b03940b2807108da147c00b8029033a197416984d10f160f0c70d80e701862cd2169c51f00e20e1c0cec0710a3e10d4219929113760b4c0ce8721157e1ca4561419d81ca059400b802907861cec073803b033a0992169c79101ca05942368017005214c416983c31c3617522a1c51f02f201c432d4531890600a40b086e702b913463a387f70fd62d1a0bcc63502f206e423bc461005203940b284830786058401d446188da0f0c038851f090a00ac1a183af054616f43f58a3e875f0ca439e8377090a00ac1a182a30b7a29520dcc1b9049303940b280170052039c39d807108da147c21984d10f6a14dc3c2846104922aba0dcc0e500e210cc0618a6d06fa1c941d78929141211dc0dc8aa6875f0df495484fd09a62a9c2988501135a276c55540c38a3e10cc3f581b901ca0ebc061826501ca05942418029007605840ce89ba875f039401d846d211203940b28483005205841d883af20da09947b7819d05624a4c52a40c395e2030c54641798a3e03940388abf0a8605942368485005610cc2ec873b09a2386c26b878b0a6e0d0c0bc45d988da147c0728071157e150c0b28483002e00a459a865d255648c439e815d0bab039c01d458b8186420a2a1c543161905e60bc8a4e8a8720144018b3488c3118458a87eb1619118640187f116850bfe588880516710b4e4ca851f045e095e3fb899884931fa456340e581ca08be038897481cb147c07287fb132103964ac807108da147c015801701ca26641e6822f045a1ce435787b4845f1214236802b078a0a8c2de896481cb03944cc4179854616f2072c95908da147c39883cd01da03943f78b1b0fde0f3454087ef079a00ac00b873101da08b40bc869b149505e689d8213149503964ac846d079a00ac00b873101da08b43da878514aa2a340728b270d2a1e0a076c4350c0e183c33793ca81cb1cc423687b50f0a2cf203bc7310f0a1ed2038c071084611b4242802b00ee0ef40bc407781da01c420b851f0906005c014843100ee037c07380e503de079410a92b70b164a4c39f407780e2108c2368485005601dc1df8179854604444b2407781da01c44c8842300ee11b428f896527be0f5c08883b301f61b9434b8fc320e627dc1d8817881f700ac00b8ed1230e3f7451482b32276180c11640ed80e22644211846d090a120c015802907760f1c151816101da03ec088c111230e45941548fdc81f700ec4e940ed890a00ac1dd82a3078e0f24211851f002e00a41a184c705fe294c81c87f90252291412480e081cb147c00b802901be039c0f7821508c101c6038899080e700ac00b87390bb501c6038807304ae01dc236851f090a120c015801700520efc1e583c90a860a8c0b085bd0d1a274c3c281671c36039a038c07100e61e947ac407180e6095c03b846d0a3e12140158ae101da4b9c1e480710e6228a416987850a861b1c4d4831701c901c6039851f08da03b41e4848504ae01dc31a84830056005c00f802905a60efc1e5854302c201c44d480fb0bb213f43bd89d913a627cc4c3821311b103ee07d89e9045e4ad207dca450ffe293a039c64d005201cc28f846d0baa03b41e384830776058424292e70652095c00f873714521e5c3e78adb01f625944ac899912e2257434b814721a51756039864d0f4a40e22dece6522ca3f74156913a8a8709cc9e544b3890a07261f7946280e7147c039864881cb07242f7407380e612cc12b80770a8616f43d28395090a120c00b80290eee2cb437f80e5094a19cc33386c30662129c0c18581295116f6259854300e60e543a7807708da147c2ea86230b7a1da45148ecf0d9e3b4a2dec46d0a3e005c0148b2d01ca1b6488591d52112472c08585bc8db31b3c8eb91cd211644343cd810b138d))) (q (q (ReplayFast.packedGroup 6 0x47b49098ce9241108b619a8b2b0c722c6a082c4a500f611d413f8075047603c403884a70ba202fc2428435002e007c014810507be4b9c42d86c30f864bac351822d043e49c41ec93c502be060a116c4350056005c219822d27f24cc21efd39705e1041613a84a500f611d413f84a700e21714a2d80750476174408243358c3218dc31f8b1e820b10c421984f30056005c082881f047e0a06179822c820b12146b583ad06564cb400f80290ea23c4c1b98a0f036a041213fc4a700e21714a2d80750476129407885d1017e121400f839107de204c36193a705de028413f8475050a35ac99683bd077606dc9ed816712b109fe242802b002e10c423f83350ce235ac1dd822c81e310d4218852480eb121407886c7060626644ce8969132226343f089ab129624244959055131208fc4ca863f243e25b410f874100e908fe337827e81e303c41f980710f9a08fc4078999050225d211fc75101e20d8421a843307e601c43e3871b0f96266423d896881e3266403880f11026204425380710fba1d4400f802b002e00a44b4899109ee2654282871f047e0c0c1ef898d0ace1f14356863f0eba249c498890511ea41544c4849d00e21f7421a84331dca16ec38d855d0c3d08fe38f899100e21f74242843508621aa4362823f0c5e18d433586650eba25e44c4892f093e1a4c48d86ea87bf1c7c03887dd1e2625c4181898d0c7e1d7449384d922422592181c43508621822078c99900e202fc242802b002e007c014897512d22644181841101e20a040c6880f0d8a263425384f70d5a46442d291a2850325a44c8830307be01c43ee8485086a10c44ca871f07060a04362823f0c5e18d433586650ebe4bb4268428187061c7c03887dd1e2625c430d840b131222e49ce892b131a18fc3af40f1817e25d44c883031d6201c43a88435002e10cc00f85670f921f1450a871b08f6203c2c0857d0b8226544ae89810502096c1c181c301e201fc4bc895901b2195c42c897c882302fc4b4897513220c0c758899900e21d4421a843308221f243e2871b08f6172487a447b92ea26441818071017e00ac00b801f0052209427b818d0e6a26344be86ad0aba4672208c96912ea264418183df00e2007c05f84850056005c014847b144e104441284f7031a1b144c686ad2322468c2cb919c882301c43ee84330862173c40784f3132a260438f8383082222e449587610ebe14242d3447b817e43d2140ca150ea2007c014843108f211ec26a828100f616042be81048a4b19ac31744d58862129c412867308f103ae53781010b19030606080ea86730df419c8b0e884f109c03844c9886610c408084fa88fb1cac38f8a8488af08ec934443985e20fd49d9423d8f6e121400b801f086226344bc834b00fe11f411e84b70d9625a435891e3236a115c8e1423d931a1edc219801f08622574295823d130210e4264447d88621d543a78981132a10e43228ede88ef1d0430643e9886201ec23e437b80e21f744cc898d132a26244ba89650e3e0e0c34c85dd0ebe4c2c2fb427f890a10d439986a30c0d09ae1358a530d66292a135c7a10d2e1a5459140bf9332264405f82398d2e259205fc0bf07d20be44cc807104d609fc1bd825b0eda13f43ee8635132a1c7c3ae892f123611dc2688665131a25e41398991090a10d437986ed093e1aa42f286ad130a25a42e083fd0fb61bfc11c44d18c6a264403887dd086a10c44c486750d2618cc35486ec88ef0fa405f827f13320dec12d84fd00e21f7431a876d132a1c7c3ae892911de24bc48d8927120a264417c86710cd626244c6869320aa1bb44b486a90bca0c5c4b28825203e1704789897086f718d403889910fba0be424d84a50ce219cc3358989132a263434985250de625a448c8317125625d41c192cc817f01c421880bf075e0d2a05fc431086a0fa405f898d132209c423b863f0c6e26541bd898888ef26644c8848512ca1a8c34b91e088db1a4c4c443e985f225844cc847707d211564ca899104bf10c46bc8659124e234c119825f00c2096c252845508fd08ce03887dd086a10c41a98233046a11b44b4898d133a2b14354929e88ab35e4499876b125e246c32c871f070a01c43ee849b094e129452486f30b8a1aa434989890cc617944098f1312ea0fac4b843e980e21f7417c84d10c6a2644107825b0936129c252881b101e199c4ba899d07d2263212dc43108f611544bc420f8c6a258400b801f00c20204336866713122634393869304b6083c4b2425b90f2096a268c017003e10c4268834b08f20202268c2f312da25840158017003e10c44c884a508fe01f43088733131208ac68f447788ee13444ca84cd0f4a0d2a266c017003e1332268c99908ee124c27e807112c20be43ab871f1322209440f86590b9611b41a58061152513363238080892710940384477933201c43ee896105f210d421886350eda26444ca8d79124e24bc469891b08ee124c4ce89ab12d2259434b86ed0d522b142f2449392c201c44c8876d132a35e4499876b1252282421a84330862204c4ba832107d648ac4b886790cee4a442a085330e8225544be929d12d911de44b807088db10d42188233046a25a4915898c88c310d438e87270e3e183c58f425f870a097a21fc36d06b6050212fc25f152235e21f5c37f07ba14ba1f4c77f07c625321d7c4a7094a) (ReplayFast.packedGroup 6 0x5e0158029002e007c27b807312ea0be403a89951006147c078896d06521cf41bb882281e301cc4ba89951006141403a8b0f12661dac45e8971078a25640e7840e81db01cc4ba8073017e147ca1d8075086a10cc0618eb10f5103961f183dd154102fe05f8984818725941848990818301cc4ba40bf80e625d4402899080f710cc3a44073884e01d4039897d0e7601ec4ac8493090a120c21a802b086600a421883c9077e05844b88965054602fc1bb80c109ca030c217836b07de0fc438d89690956257493584d7052213ec0a38537171242fa061c3bf0056121415183c906be0e4422393cb098d030603a807312fa1cec03d8959002e02fc1bb899d079225b40158433003e00a440c881709ee265428284d706fa02ec12640bf80f600a42418075077e0584249835706c210bc40c84a7025e220a03dc3cb00e9009621a8431004a18aa039c071017e092c03a84350056005c219801f0052203440c88171322267427b89950cb20e14391807b250a22644b4897106561e2c4b280c1089a1c6c39c873d00e626240728695227503064ce802b0052005c00f84f700f62644242848313fe4b9c21a8431158a1794779407b80f6030a05fc075086a00ac00b801f0052258405f8213060626344c885e500e21f7440c8817094e13dc4ca85050e4618fc3ae8927120a234c06089890e7203b43388ef91df6113430340ed80ea00ac0148017003e206427b82130bca25e424f91c281830c0c4c680750426267400f8237256625a41a9831707de46643e0807b014102fe4b08391097a01d424284830056005c219801f005210c44c884b3017e0094361818d0cd62654252897902f2144440c84f7093e3af48dc922f0a8e153c2a68924817f01d4406807080f7159c2b484c9130101d603a843508660304076807b00e21f7405f80fb09fa03c44b08999132225d41a5837f0c6a1db440f8825132a17043b2892f1266246c3b583eb12e24a4478987410d5209ac37640f181f601ec0388075002e007c040807d099a03c207dc0fb01820bcc05f80ed00ea26644c8820f04b503ee076807501f502fe03d807128b6129407680c1017e121435181b3103e4c941359186836701c4253945b01da01d440780fb933211544b0407b890a030435183bb0052120c1e3816101da02fc213899900f6256487f8fcf02d2431a060c0c101db01d44b0826113210306060807512c225b41068964818303b431a80c100ea25844cc8991132a25b43248f8904be249c27e88d304664bca07cc725067103b6060807501f2170c0158017045603b489c40f980ea1214351834481e3150441240ed80ea0392061c56d12b9030603a80bf090a1a8c9e580ed018209ac25380e5225a030c40d8070804b121400b8025003e00a421885230a1e1b0a061c96113220c2c4ba40c180ea005c00f84310182018404084cd08f218d433689990cce03c44b0896d131210444c683790e56030a078ca3316362a0459582110e4e08d412e40c1869606cc0384075933201d403dc239132101d624286a300ea02fc4c8897512ca0c248c3407580ea02fc060807b090a1a8c11d8391050a3b8c242802b12ca131c15183b3077603ea060c0710fba10d4218820b018208fc10f8991132a25b47b186350c7e1452060c07b133201c403a8485086a10c434f8ee3018203c407c818d2456207a082c74f0ea2207a07cc20b00e21f7421a8433132225544ba8989131a0e0439392231206239447c83511252250410b92cd12da265439b874f0e3625943be904c81e3121434f807b017e03c48c391e70dba4702078c0750182082c4cc80710fba08ec21a843112aa2624393827f031a48ac0788995133a25e43bf90bb0401030603d84850d3e3b8c105899900ea08ec05f8483086a007c218839701820fbc082823d01424e9c97382e11312257407c898104fe48ac29e899d0ade477213fc72713221aa403884850056005c00f80290d86263440888130c6e488c4ca84f70c2e2394282834d12520e9211ecee3090a12dc3a9875125ce3bf42f28990820b08ec242801f25d6411c97384b6818301ec03880c1020a09e40d9c76d04b5041603d83e9090a1a7c77180750182063408283fd047a2672082c0c100ea08ec05f89b500f6121434f8ee30e9e00ac00b913f0501030603d807100ea10d4218881f2456030431a83e90c750306038881f086a01d4218922b020901ee03a823b094a03c413f807128b610c403d847f0c6a19c433980c1020b082c1bd40c193221294038945b086201ec23f8673132a01d411d80bf00f60a0c1ba8999094a01c4a2d843108fe19cc24286710d3e118413f881f07fa18d425385c509361f743af892f1236030493587db0d5211b437540c1925223bc03a823b017e01ec141838b06ae2664252807128b610c423f8673090a19c434f846104fe207c3a887dd086a10cc3a2871b0efa42c44c4407b84fe10c421984a7133201c42e2945b09e601d411d84a501e2126c3ee80bf00c211d403d8105050a0d641ba83990716207c23e833503663aa4a4f86910fb61aa41ef89950182398c37540c18c7e2be453e8ae3018226f21efcb3515fa270454080c115cd0cd603a823b017e129423a8105050a0e6407884a7133201c4a2d85c5090a1a7c1ef822d866a08b459a43df87be10464c4869313210f7e218843309e6)) (q (ReplayFast.packedGroup 6 0x147e3dc84aa8a13184c35c43798d064cf41bc829e8a0b06ac49a44eb8302049c19e92d11d32038a1bcc37907624b9226ac2d9255912c60c3906b23e9113e3aa844e887f1424282810d20ad0bde1628aa284570bdc11541a58f2612c2012c025021e1352070c0e10f7610fc0d244cb8852132a274c05b09d613a415c44f7830a48fa168c2bd058a0b42278d32d090e4b02139c75926461804139944089631e540b0446f8d06275214fc32d0d060a7c1d882a3004e080c10382f5274e0dac1ac83fb286e1ecca5786a4835b13dca374083896213c4237935500aa020c1f481ad0bd1145e805855f01c1145602f89c315f50d961b2901280531bf438584d7005114463d586a289670c6c259450f89ba38f221cd27d08724e2a20bc421082e0dca218c347086114260878505a1ee3d0c0849076889f1d4c22744fb8212043c84044f9a7d63aea15ac2b5056e3eb227bd1852756177a12fc25f0ae113967928f5b02163cb226ac10d20c1056e1e5815a84bb461412e41bba28e06ea267c9c3099e039a0aec18502b913464238a94899f2ae406f44cd88de46f2264c6131121131e92f87d30f1e058225ecc4113ea2f5224ec49d23f512ce1788bd489570b0c023935c82fb1a0c0be9482893f0b147ba849d91121ada219cf1313ea3d72193c19325b64e1404d417d82fa0c9a1b2d38525b50c9e1b28326880710cc2018426893719fc319438382520e0a1d9ccfd07663342249c6830d45123693e847d88724662230c7fb08c10cae195847c88db2b3c236436386c61232169c72f05a50a762fc829c82bf01040af4023804617aa246c36d1f410dde1bb918a837b08cc0de4485a07222ac13b82268907525c25d447d8f2a12e438d447b8712089a23cc1f7018217ea176c1c905d911b61d0926f044d06260c49031220e061c8674189822e40740c4901888c30c248c5445588361f442c84433886611543fd8801188511565fa87f317ed11362a885ae8823112420842fb8a42514c73588031889091657b824505f60c1c5ea444b987a31043ef8c3e88230174208444792e6258c184898e847f2fcc11f8c3e886b2da45bc87eb16f9109e213843510021fbc6224435987a1fac6204433987e30f43fb8bf284b32ebc12c8bac87ff0ffc0604431899e038a0aec0af02b9109e5f98bf50fce2fe205fc0bf0cb2193c61942ed8a460bb4363441b87fe0fec363415da79e0572208d09f08950d361a684110cb223ca208ccfd0c9e33d2207ce0d188d102e9e790b887e7206440985fb24ed0fc61ff929287d7092c03242b9857202821f4c03d06c10f9e24b8fd0870f16b41c343e380820d0c0c0811924790f7e16d841b063d0ece3f58d0086cb1564a3c4357865e0ca41b283571259045e0c7811686ff012c1bf43aba70a15ca1d2c60107070cd40138eb88703138c350437fa5ae3c02097c193025d0df626e85950ae50de696082c7076a1554267837886f73aa46db855b0e0618321bcc703068e156c057817f01cd0dde4af898f061625ca1b0c08b015e00b21a9c1e3094d045608a865918710d462fd8ea903ee1f5a1a6cc971926192c64c40b9897202e21a5ce6f1fa90d163e485c50b190ce61ab83630516519a0fbc36715a2216a0f9c1f303ee12dc18f4335868606049704303825a177c95a42eb9f0e0582164c2c924d10b4693e8fb684b71a0412d429f8d064cd2148d4011f090a0671f82d1142109fe16e80f113f109f60cc83e684db19f4515426b80a60bd209ac61502690986a0e923684bf184c8b8425d81664c5a12dc55302c10936138940884870ec4431423f8fca310211ec035163104d6025813484731eac94a4017802e3cc211bc0170a2d03ce00b80f28467005c598422d802e090a115c0172925074e00b81d2842f005c9434213802e13e2081c0170205084600b904a841f005c5cf4201802e09b20e7c017216d072e00b93fc8387005c7b841c1802e16ca0d9c0170f0d063600b92b882f3005c9124171802e48b20b0c017091900b600b802c828f05c48534135858a2bd2055c27100164e54300927f063a02ac921412f90ca053207dc27d28c103c63a9944281db0fcc406929281cb05ec87840cd802e244a064c1c10396071c0e18c4c818745fc8c084c120e5000e06680030191030600b8a7724921f5a05fcc310ca630f203dc58514ed01d6233931080e70f0c1514071853e49ec7bc402b8eaa0baa012d1130212424a00fc78107ba233200bc071002e01d43ee88151016030400f8025070600ac39e8073017e26741f1807b081502fe30984350c6a16e4116821f0c1901ee45a88d3117224ac06083e3004a0e0c00f80750fba1d7c3b286f50e4613f43de86ab00f62b9a039c0c3018100ae00b80751016267406080c312da03041f180250706007c3ee89910c7e2832012c01700ea20544ca401f802e01d440a8995132200ac012898d00e6007c060801700ea202c4ce896d12c20f8c09a401f8ea601d421a84330cd6129400f4073802e01d440580c10ea61cf421a843306521c6c3c580e50efa1f742188073124e234c4ce83ab0f7a36bc4b4407380ea1d4c39e843508660ca438d80c107061f743af87650e4613f4935897c804b005c03a880b004900ae00b8075101618d4012c025131900a63aa854a802f01d421a843301da005c3a780bf0a3e129c00fcae10f51) (ReplayFast.packedGroup 6 0x1a6428809880a71aa40348fd700a63c2405585c880a701a41998fd700a601247848f991fb64ebc7e885b9070e3f641268fb7026a1b4c0974069866601a49dd8f0880d3024c19981791fae3c247ed80691f6e4ea47e885b9026a0e1c3698fd9025f28547f040699fb639c4736809302f217249d492f709263f442dc87390b1a0e1c9e0860d11823f641ce871510c208dc77b85551f09014e0978fd706663c2402486a9007e09c49d7806908ea3ebc02993a480d301247cc8f6f02164ebc7378068825f012427e8fd7066604bc09d84d31e563c740aec4c1260904be04981791cde3dbc08593a9277601a67e88fdb0b7216341c388c51fb2237450a93cd1fc10126024849700d101ce03c927d059e13c4a0483e31d1609ba034c54b01261aa40ae807300d205bc097848d1f862c2c7db884f122a130c7f086db05ed04be049815d0d5213f473784d3025e0bc42b78bce825f05bc2a5806900e6011c9d9839d076200ec0978f8482df14247ec40739e1201a42a581d700e6024c0ae85090d5213f426693bb04d60dfc7e1407380d214247ec8f090092165427e809309a639bc2a581d702ba1424354807305e215bc52c8dd30ba2131c7f087b91bb105762a585090d5213f40eb80690752289c236816f1fb23f6c2a38fe080d306fc049815c8093024c27e80490a9614243548597267e15c41fa831b00d23d3492c884b118648cc9d691ac86231b6c188406989fa14242a580931fae01242cb933f0ae20fd4034918087eb0ea43548a2723a614748ec40699e9a01a48e9426b8d064ecc93e81ff208a0fd41358a708b2f13f42a580931fae012499f93bb0a1214d435484cd007e197c8c082c300e60bc45d98bd305521b4430a916280e700fc34181ff208a089403984928ae314248e844cd807e1334235805529364d5c9b4859700fd152e2ea934f092a175229ac271276106b60bf81ac853f4cf414f406b865a01aa272c32d0b85085e0208216804b0094272443f80c210fa297c4872351080e101901486c70d6c1b1450b8aae4c82150c2a103ad12f625381d6894312940eb429d853a1a8212ec17b04b912162428adc893b162c8af4419a3a6485c8d6425b811a07fc341927d04b604cc763847d0a690dfe7ed8fd11f6e1b5c09a406980620954232806884a706cc3da41fb8ba210b4129944c826b116c09a41f38ba207ca0e2c6830a5e4bda0bec9d50ba505e6024804d02bb01247cc406b811a4bdc34181790266138a024c1d7009214240ae837f00d6125c89a82b3058605f40e28f4d0ba2093c3a191d882fb4744354916b23b21b6c3dc84bc80d705747d6806b1fae3c247ec8b0b0b7a10642ca884d0a16114c47584a10ae217442a5406b9fae45ac2d582c31fb23f8436d87b9093a3edc03587b91cda39c41618fd12232137419385711f0a23b448a893d02fa3f72035d49b00d64d5a0aec6f902ba1be40fd849709930b0c8e9913504a21b5c90b82b3235a0c3c264935683f73f5c1618fad1fb63f6436b859503f6526c9ab846b09b6184ca1a86b90a971ee47f041fb9fb61b5c16186a91fa207ec30a85d11c8a1efc6ee41c5a26a20bc0e245098b8e075a0aec509092e474c0ae8f4c8a1313f47d68fdb1e12152c20c41fb8b723f6c7e88fe104a2163430a81fa86ff012437c415d806211942e0406b89b61422024c1d700f201ac24b8048810f174458240498b8e021c76391d1226a17549d691ad29163d340658049246611748af908311920dfc97b8851219a17e42ff8ad702f605722eac11f23a9021e2e380868a3b05bc9db449f892e10f2043c497087a289c89a84fd0d52474c8e891d90da61d6c3dc849f010e457a21ec49923a9094e4118a171049021e97b8acf02de396a035c1d71f5a01ac2e785c7010e10f49d684a70ba23f6478484fd0d523f847ed86d30eb61ee4129816f1cb649bc6bf443d810e289c2ed851c824b036c7f040878b8e3f5c0438125292216e47ed8fd90b2a10f47f087b91fa2163426e81de887b16542e88b05030a10f47e841fb8eb607ea035c1d709fa3f5c2ec8e6f09a601ac2ea93ad1fb5175628e85d50bb73f8478480db1fa114762e38fd880d713f47378fad0a96129c2c985d11e12011c01a825300d604347b7406b80d620e446e851d0eb63f822ecc1d70b8e13f47eb8e6f09a617649dd8fda8bb31aa47ec85d51fc21b4c3dc8ae5098e38d22eac5950ba230222e7cfd70b9312547ee45c38d063cd480a8e1c8b834a3c03445bd806a011c1278f5e8b77063c2219069167508a60ff8a1f273e08a22dccfd108b63f6a2d9c097058a3eda2d7c54b1fb5169e8fc8f848b4b3f0c90b8fda8b2f44c4560458d88b64d922c5d3650e5a48620e2d1ad1e9a117420c408788ea021a029c4a900a60144a3881c48b0b3c242b9c45d1fa115be16182c51f6915b67838fc51eda01247e545699f8610647d640c5818a1bba2b1c0c520fd1576062916c8a9f031481d454b9faa119478444d1808e134458545478da62ab22a1c601263915069f58e74891b1234a044217811a07fc10b8a1e86370af493e831a8a7b4ecc93e81ff078211f411241f3885a49b4a1d81f285bf022401f81ff05be160c1164537830e50aa153c251054d14c675c939d268514be30590151e09018e0318b488a5715540b045259ed60582153c1f9054e21fa290d4110571)))) (q (q (q (ReplayFast.packedGroup 6 0x35c126826b0cfa17ec0fb820f00424b2c21782ca84d719f42bd858102c20f84923424d8cfa4b9c25e925b0bf607dc2c0857d041e435c010893725960b5c18e4237a752075a097c67d032e4a52024c135030613f4024813509a6059c001812f2115032639c92d28107198c2504049826a059c0c1854b0cfa13f4049806d041a093412d813b046e09ac4558f59134e020c25082cb0cce0122041c0c91892020c63c426b8cfa1a7c33684a0846f152c09a818302ce08dc036425ba776075a126c54b09fa04d4036820d07ca059c0c182378cfa12f411b895702c108de27e84d30aee4c22106ca1503ad07e618f832305b609ba0cbc5fb03ee4a4a0c4c469163905be19882ec826b04d4033c003013e019a09ac54b042201b62a584fd0cfa27542e984bc80a702bc0bf92cb121e0ec403690f10e12081c38b83fb00a504be5b681038982475a041c10703a2020a074c465150d035e19783291d7e039a041cc4f1a4a073463e406780063f7a024c20f0d85000e001806700924412033c0030092019624b8f9880ab0cb4341935708d60154a4d844f01d212d414e860b1e6a383c9c54053952e0fa2001c083012601947eb854b01ae019c029800300921aa41328f4d21063b1408585bb23a2040c20c91d309924d5c23586d7007e184c98f825b23b2457c20385b7114e077443989168207420c01b82c30d52024c23a9433263e164c8ec816f080e43340ee886f053e20fc8af82a90121020e032800323010196033800300921aa404980650586040c08580828207019c2f840d780ce158c08580030d920b0c02486a901264cfc041c4fd0982134c5e78b5529320bd41b483590279019e03380d70106106435481d7026a00f403380d701064d5c02a86130c16474c1b086d723f24332041c0d70a96014c041860102063d32041c1d701ae3f5c03382c3009204d423a8083025e474498f9135235a47641598407062104be06b8067031e110c42688eb273246b2041c4750586526c417844909b6164c09791d1263e3b148ec8083080e433495a8196826b035c0298f4c81af075c2a5806700a6000c354809301ae01042468135092e3c247ed837f0dae4d5c235805515de184c1b085a6826b180424b8f09020709e49a640d780ce152c0eb85ad0586000c35484fd01ae00f409a84971f5a3f6c2d282a71fa23edc9ab846b29360234341860b0206432498f8188826b035c033854b03ae16b4161809308ea07e424b8fad22323f4492a8849109a220447591fb1f6e0234341820d1fb24c7c0b08fe10aaa04d2106c18f273107e623a82c32936112426d84971cda04bc7ec931f010606267f081359f0a101c4cb412f831e0eac22140e9811a1a0c98940d780a617ca01cc039226901b6057817f0762243c794837106d64daa033c00323020196001874c80a701240298f9900ca043c02980030d52024c2b48fc316161344424884b1ede220441b806700da001412594091f6e493418384b280cb1174032805300c213f42d78099a75a3f42032c33300a701240268003021e014c24b82e505864602029c46508ba4f6424b91ad275a474a001c00303f20654029800301d213f40238031021e026477f82c50932212c172883708a61174232849700ca092c99f91d5235a04bc8e94099813218a4001409981d2043c00180530132119417282bd24fa127a04cc099097e000a04cc003092e3b1c04c91d100d610f204cc05301d20124594945d04c9014e0018053013202ae31480cb0a31014e0748099021e000c055805326f21a0c97b86a30e7201c415e82e508ca12fa055c13501d2026408780030092024c055822b16521264106846f00d6477c0c485b701ad08ae0bb92b48157043c76380ab1d15083608791d50156434a09ac20d009203a404c80030c7a2ca424c81350aaa03349bc4135a10a47748e89137026a1a0c945420d8092024c00ac3b1258205fc243890f0546005405792c128ae0ed40bf83b1090e155c167936b21e20a8c1b89266815716b405541f980c202620bec115175505be0c390710a6d02660b7809900060654001849702f34eec8e9417582e6427204cc099000605bc9d4819482df4f64001409982de000c04c845b09bd02660ba80030c6a1a0c97b84930e7201c415e809909bd05d60ba849d235905d624b800282df000c0299378825f29ac99183a7105d044e18e832307de08aa074c0030092013204cc0e90b19014e24c800380a604bc08785cf1fae16b40558f8500063eb413985cf1cda014c27e8fd7025e39c408785ad01563e140018fad026e011c16880971096230c41b8849110201842d78fdb00ce2a540368325000a3dbc1258fd1015e02647db8297073a516408941378aae156499d92828227043c59480d7110a3f62001c053025e13f47eb810f0b5a02ac7c285cf00920ccc0238061006a05bc0ba8fb7058a07e404b8849109601bc440883715fe0a5c0338065041a0e742c2882f000604dc089848702f9000e7378f6f04ca000a0bac08b1ce239b408780610d064bdc03585f90bfe3f649e78945262616120b7c03509fa3f5c08785ad01563e1402380610b5e3f6c4a2806702623f644198fd1219248e434185b2826b16b40878047098205d447085650802237c4719239106e025ca3a8f44825f01247cc40ab82d612c204cc04103fe287c1b09367067d) (ReplayFast.packedGroup 6 0x24c8c0849923aa2cdc14f915e82df125c86681752359051e16292531ee901c603893d8825f03248eb407180e24d4405a41158192027a05fc6cd0a35021e05f8561022901c605a847108ce01c40308b2480e3000c09781d7028e24440b784a108a611d423591ab23924d9446088c91102214492b917f00e245747ba8535226501c62e38003122246ac0258ec31d82032434181c525ee124c101873900e20af41678a17013639cc0bd8185010d05ee8e391cf23564efc8e4416f83ae051c0648911000647320a3c1d700063fa47a5412f89324bf40018499239612644888f5280130954004800510fd002616086d704aa0c3c43f8895001222ea08cc05b03464a8449a8db7042a488203bc18f00ee0252083c10707d5032606481138006022a064c0c9271a075a029c12d02fe10c402940ed889a496a06bd18114ce474a064c1d72482035c33e80c913aa03b2081c91103ad039695a822b028d00e604884970071035e06b93790932035e0eb924101ae173a070c473025a120206bc0c903ae516c9c680ec81934a5c0eb40b5800622da059c4972105022e45b8fd480ef166c9a44073a7523f8a02ec4952121000e02e849700050046057817b0116010409b825d016601cc13181128007000c0088fde80bb004400191d68033040c84c401183ae00642e3854b09420934008925b0cc605ba008c1d70032171c25e805d003206042a581d70032174402e84fd002207bc92d867d03924b9c03b8ea9293e0cc429186c30bc202d2041c73b0abd00462a5809300320174008925a80ef01043028343091d004627e808303ae174433e92e70942035c23f801103e2106c0648ea9293e01dc29186c30c4e02d2064c1d70cfa106c2e892e700821814539848f04364a540339293041e06f2008c4a109fa035c23f808303ae174433e8119024e079c0708ea9293e03244dd87d701ca216c1bd862720ea1834010801108b1032633e92e7248e148c361862701921834382874105c23ee41e940e189fa020c0eb85d101c226eca5140e1808229cc33e92e7024e0464923852305c23ee4a5140d783ae1744a48812e810703840f8925b03ae1294041847f0ba2035c1f8929481c301e433e92e70232049c16b831e81af01e433e92e7248e148c36182db15aa189c05a80d7293d02d6130847701c5020e0eb85d10cfa4b9ca48819d032d01760eb80190b8e152c02e8083094219f4333866d09fe216c134869e810712840c380830032152c02e80e1097a07b400c854b016a061c02e808303ae4eec27e867d0312062c0e0869f2526216c1fe866b048a125c2b641c18cc619c4297885b02c24a4c0e0418b8cfa062c321869e81c313f40eb867d0312134c070833103921c4406084f3011600ec0fb40e189fa26ec0eb93bb07aa4a4c1f880e0831719c419140838a96496c02e854b010613fa02ec54b030e0174076c12f24b501760c5854b03ae4ea402e8187016a4a5494980ed082a0ff4122874c838320ac1bb418b8a96496c2a5867d049a1b0c064818709fa0f9405a849709fa134c1808e6f111e3f82070c36906b204fc0f8405d8a96061c00c929500ba1e141ef87d680bb00642a592950cfa1b0c92d862709fa134c39c80c9002619f4973823900b902d60c3854b016a496c2a581d7094a19f433184ff10b614443eb40b5830e02d42a584fd07ca03840c5828723a63cdc8c091d90eb61ba46bd418b8a96075c33e80b5030e4ea40c540e18a96061c05a81d70cfa00640cb93a901c24a5494986c30192496a0cbc67d03170d4492d418783ae289c00c40b58a964ccc2a584fd09a60064086818707ca4a543d5867d24b6065c00992e70f6617f402e83390e3605bc25080b50882008424484ba82df19f4361885b278502d62a5925b0cfa13f404981610a2a14bc25c8445005a05c40ff816f230247641228831084d01769d880790dee0f7c10c826f0e36017405a84ef0905061e2a581d70cfa4eec9d4824d026b065c92d410d944e075a070d273153103665138fe081af108c1f181f8818b1c0c59040bd83024b22036cf2f021a4192024c2b121d90066024801900c9019e0458137002d0126882801980ce12f42a5925b0a9601b433e8019009215e404186c280bf125c86640498a9619f40b080190c6a1a4400184a10ce2198c336895f0d86262c4c789930caa258c1838385066e1d2c11a80c5031625bc454891e803308dc2a5925b0a9601b433e80190af21b0c31086270aa6154424492e70092128422292950f66032438d8041038100662a581d720ea0064204925b0a9641d403681d70b8a017c05e898f12c60bf422389af12cd017e2a59075049a1ce403681d70b8a13f41f280d70cfa4b9c02484a100be0f2c11c832301c24f9c06c897e81c313b44cf8857267649d202fc54b20ea093439c806d03ae171427e83e50022035c33e92e7009204d41ab80e127ce527c22a805f0dee0d0c1b9848f0a9a264c32a8957030e0e7c3ad90d481c300441ab802101ce03841e482ca849b4a542a5423781ae13f423f84a0841f17d492340d784b6035a0fbc9e113ca14044f840d7897a152c33e8135009201b4106823701ae496c0fb85fb0b0215f410790d7049a09ac0c3865484d702f486a840712e60d3c217424d8cfa4b9c03c9295126e521a06bc4bd0a96496c2a5806d009213f41068237007a)) (q (ReplayFast.packedGroup 6 0xa1480b846f073201ec8a58bf905f61ee42bd9144800b02243418161147a08ec5038185007e09d40ff93b306aa08b41ce81590152053c7474003800600147eb40338e22154c00880eb0b1100462a9878d02c1000e24a8003000a3f72001c0c9000a000c7ec8113248200e2001c00500063f540198039000a00442e68a011f86011c0088103006e001402590071e1e1ee436d84aa80971b5c0028fe10a3e3c22023c0390022040c01b800509163eac2378fb71fb63f4412b8f088023011c002846f1fc2011c196805f031e1a0c01b80330072001400180930f724e8c03b88e711e2218442884431f8e39a4783837900aa3e0c7e2816b290205340258010808f0014023859b1f31011e01b809300660bc401980050ade00e40898fc31f32110c0c7884d11d64e8c7f085cb17a100de0028fde8067001401980c91fbd00ce00280031faa00dc01c80050066517c2df932f2656114c7e880050b163f6a019c0051fb200140198053008e0254425884d118623ac0288069064a3f42034c0390b960014a4a8fda808f011c0198037058a00e400280690136212c4618fd1064a3e64a1e8fda80d300cc0028fd1030a00dc1628039000a017ca1e85cd26a23f6c30a83250b6a231c7f08915085a1aec0fa87b70a8a208a02fc0051f31014e01c800500a6063c02f89111f31017e0028f0880a700e40028053232a3c22029c037058a01c49d1806911e100ce01b82c5007200142338fab27524d440298f031e22063c019405380723eac0028047012e21344758f9900a300140c7806a806f00dc0028fb6806f124c3d8803709261a0c97b8739065a001402f80511eba0a8c15e8027040e014c0398e671f4e102ca1b87b90b323e6c0c28575270a4bba039c18f00e200ce01993a280e300147f04053800a045c029803300d74e8c7f04033806623c2029c0051f4e429c2cc836480a3017c35492f7065a124c01b805100a610cc3418203000a024c3c583b1022e06d41d683c500e2399c7d387b900e6320c271806b0a9101c624992f7078a0ec4049803700a2014c0da805f022e1aa4219807080e71ee469a8c830da60e7a038c0051f0a3f840b587b9190501ae08e84c480bf4bdc249803700a2014c0028fd880a71ce4341808d0d5200e4002809328be14ac2df932f27820efc1fc805305f63f82029c7750a5a269c2c74051806e124c97b87390d060234354800500063fd47ce8e7700a23fb4295806b1f163fbc3b993c1077e0f140b586d307f20eca028c005006e000c7ce8ff50b621aa401c85670f7210cc2e980771c8e3c2c36994331fdd00de01c849325ee1ce4341832d0d52001400185c700a23fa47f6805f006e0af496c4037800600147fa85991cee014c1518027040e0c9c7c5840b286e3f8c0c2803725dd017e0028003008e012c0398f0a80a7000c0028ff5073a0ec47c5819325b60c9ca1388e680a3171c24992f70e720cb4a1a81f303f649b433983c5278100e60028332806721449314011873a052490d4005a7b200140089241016900169ec8497025e00cc05a8005092e00e423993a9211a3b74070812d0a72519489e944b008a014413d8147093245a427291ea8073125c05a80c9006600e484186150c6a10dc8ca9465051a47643698c368073125c8e98005016a00cc1ed9082806f4e149d14021865e008405b93cf05d5001605a81d7000a26dc2df821c800b125c00191c503ae1bc4488804d0ace2444008849900e204540c782c30886212441f8881006e423c1548295092e00140488303226900de2218849107e0324049849723aa457c01b848d056644d201bd15f091a014c0728038802312649bc8037092e433401984970022420a00ac087268d00469ec80b5006e017c24b9181032a04540498ec71d8a004400a81370359005602f91810126005404740119d8a3b1c35485cd287a004499591d3226a04c48d6408f832a02ac08a405f822a065401b849f00be2c2c424883f0062125c04780910566032e15480b3a26a4cf48af408f892e045405a819527b20874585884f122a011c04782bb23a611c405986db26de4762059c2c321be1ad4551824b0c2627148ec4071806602ca01bd3d9032a00c402380b5006600dc41e8841247220dc92c930315ae47d415e818500e2032c82e85cd08460c6408381f4819701c40ca8037107a48e48fa930327b2032c05a4071832a045401b883d2472125c03840cba20e17340949488806f02d49ec8037032a125c08a91d12606212c42688c311d6032c8e98325235a119c9a88fab220a0fb48ec40cb892e50f488283ed093247649bc85cb292900de24b8033210604540ca8031092e01c44258837006e4f6405a86a90de212648ea80cf226a032c159824f22be4dcc36d846f23b1033e0948181066a0e0c1d2941900364e7406b80ff235901c65859303232d00de0ca8497028a04543548093036a00dc882816920ce12648ea918105520acc8af848d226900de0a2803320b6060c0674033816a00cc9c693d8806700cc038804c8067045426f804b27b200cc05a847326de00dc24b91d92696474201bd3d900664e1c05a4033832a137c0b78003116e00cc25f8109009605cc01b821d092e4d2c837849923b2164ca4a91d4806f4f64019932f27b200dc0018453240e125c8e891c528be474a0b7c4df02de032424b81730176) (ReplayFast.packedGroup 6 0x5a401b800b014e174c886810f0b6e058c63587e70fde31a41ca8c6282df00dc08386cf02da174c4178c2916ae06ec2838c1c82db00dc0b4c42922a9058e0df810f0b6e174c633408f829e031408387d9005e472c8e6808f238d053e017811f23d1000e01b80c500f2056c1b183731db200dc0ad8363005e041c06287d900f20dcc3a786fd0e26053c00187b50846103a001c7551d423a6c0018e9f1d4a1b3c287414f829e056e01b8057034e02820a7c037018a01e41b183731d8600dc083802f0016029c0878ec9006e1d5476884f91daa1b3c26e8c6481bb00dc06e8935022b002c07ec47f0949037601b8199020e02de2e984a6805f00dc06284a7016e042406e81a7033203f42e980370112031405b80dd034e04241508199094a129c1b1800b00f24e3429385330a1600bc08a835f083e0e2c7c093c5002e05360aa8129079d045601b824b014e2a3c76a8e7100623b349a38eba805f00dc06280b705420d8c9c68631094e129429f807901ba069c08480fd277a2a3c0178ed51d9a1b4c0be406580ca4412089c6370c9631d206ec0dd0213490408340dd806e042406280b70142015c07e813901b9042601b80890542031405b80a100ae03f4263801b014a04249f986a7295225dc18b840e821300dc04482a1018a02dc050805701fa131c25284a700360424191882d084d04261df815a820b044c01b40fd806e0a84005811511b651ac3d88425020a09ba06ec089006e031405b82a106c624d431884a5094e002c23f85bf0b96131c7ec80d59fc23f447ef93bf1fb5031601b82d90352029205bc037252e041c25284a7016e4b3c06a867128d6174a05bc0c500f202da062c037252e041c00580a7018a3b0c01b8e951d9213e45898e7081ab4c742e940c5806e006c252819927064ec43389282805f00bc74140b7806e015c054c36306e648749de408d806e0b7419040258a1200940c1405d981e140461e404d96ae2d441858b4a8093142402e818302ce012427e84d31cde2db2024c509009a125c024406d86120c2c54190668093012402ec4fd0049012601b84fd0a123cfc0c19083021601740248a0724522d249da94a5072e0a4c8c0405d806e002c8294049a106042c28481831e7e13f48294025820e009402440198032480a024c03710c60ec483e4025806e075c084814d004a4b740468211020e15540d5850901d602a407e81af02c60f141de946f027601245a68b5b16a211845ab404980ba029a012c1d701ba00dc5028089006e042417381ab0aaa02dc07e8163035e0f140eb808d25ba08440838a0301aa142409d84d3077a0f040248d8d038601b423f922927ae0ba4537800f003a0dd49bb80c5004a317c6288c6118b21032012d15b004901b609d80a718a6367421f80250dca01b205bc089006e04242aa81ab016d042601b81ab01490176087810900ba0092024d10b0ad60b34024410783ae00dc0ac8057003615540d58a0301aa025c0a78037020e05669eb8036829f4874a54414d8a0a00da044c089006d052626e88bf114a097c21d414788d6029a09bc10f265104c6636863f18e10306207882b018101463988778806f014401b412f999e0634934412987ee05640db40938b3e024a08eca1506c60b7425380a50d0e16041524039a7d600e208bc26f064504561b187b113aa1094a35904f0d020a241cc8b0682273fa4083d0ab094903fe044807925ce11e4297862709ce01d2075c08902c103a633e849a81c70b9c9288689244d033e2538363019d03868d5917d021e03a206bc47f019f022402d89350afe15ec22886d5291d03260eb8051076e0f9a05cc7310f6902de0e18590816b07846de406d80da4452055c487259e066400d93828153022424386bf00221642049c7b90125029e0ca8f08813710840c08ad5067a2344071926b1c360f6204bc1b127dd02567058ce507964fca049c4dd03be175a047c7b90d9e3102046c55503560d1202fc7d50362017a043c467154901ee3d1842680a3125c02840778cfa0fca039c3fd018101c64cd83b907ee029a035c52124d101a694687db00bf0ff405240558592015c0db82ef0149014e1b7870928260822004c2a90011000e00182d480a3000c7b0404b8096315c6d985131b41012e0258c550a1a36a2025c5030a023172002c0052302000c7a6800b205d00e602d8ccf126a0d8c23493110202107490e8322800b3d3401c800500722f1a023c155030500e636b817903ad00de001902e800b00147a68305007200dc7eb830500720aa415991350d5200fc023855d05fe28f49dd936922e61efc5d49168808f10ac200858306924cf4044803f009e07fc016927d27661a0c0e58a0708de058411683f91dde12e42ad857b0e9e0bea01cc00305f21aa42a78f6505520adc1599027207e408499e805508724e5493e848d007e11f480d9037207a404429e816d0c2a3252002c0031e9a40bc0028037940e28f485281cb006e0aa415b91751dda0b7a01bd0a5039628f45038ffb1cf60aac16f8fba800b075c7eb82b30552013c04482f90d524eec5038a3d199e001489a803f00fa4da404080f70f7e11cc01b917322d20bbc30a9235045e2fc201bc68303fe4ecc10b8161005a056405c4005947a0af40278ccf140e4eec7eb82b301120be4354824b05fe08ec1898683065a224c0b08861000a))) (q (q (ReplayFast.packedGroup 6 0x2a9401b416f999e00da0b6c201006d05a6914803682c7189401b4161940a00da0a7d425006d053698880368263272401b412f951e00da094c089039d049e8558036824b251c01b411d8112070a08bc089262504569be8036822702240d940a3814600da084c08902e1016602c803680af015c01b410780064602080c08902c103f600182ee813b027401b40fb85ce00da078c003085d03ae171803681bb000c14240d780060a2a06ac0030505013e0278036819f000c143402d811200b2052c0a5006d02860508036818b49a401b40c1833200da05fc19f006d02f60d08036816f000c7e1405b80b600da054c0370f7e4d14318408d806e000c046409f873608c2047c037011204ba046d28914ba0b22043c03700060db402b82c880e700dc02c845680d3000c1ad8367085d0116044803707fe01cc052402386e20dac0db4015802a31cc63b863918dd005608981308017000c87a82cd1f31000e02280030a1202a4882400380d2125c00180452209000e01b807906c602fc00193e3139202a47634003806e01e404f8003011a002c252801508fd000e01b8089011a0d8c04782810006008c25282a1002a002c02d924b254224d404384511386035204fc03700f2023404784a50542000c04f80eb0996492a04fc037011e023400a83a90229011601b808d011e129415080150006002c0df8045075203f401b808f011a011400a83a90016129425383630542035a022c045015244d2022c045006e023c140862900d1011604f8037011a4eb403482ad0016029c0df80310006011405b8835107e125c95a8090816f00dc00580a700d200c453f84de808b00dc03482ad037e005400580a7000607ac83388451082210c443883710e2521401b800b014e01a404684a508a6129c2c99269014a01140c289fd0922076204fc037037e023404784a505420054001800b08fe033c0754099806e02249888aa5254224d410a8524812f049c05e408f80d212649bc8068802b02347f48014811b4f64034401583ae516c00a407596e203045a44015800601d400a8099013e18d4046809723ba00dc005808f014d027e94b809e802b000c03a84a7252e129429f8015013f12fc0344015806e0a84252800b014e01a401880b7002a00dc150809f00d102de8d680a9892e01a204cd24103ad025e24c806986660264920803701320ccc04b806926c24a5c0464099806e0264199809705ba02940c28adb008a0a84034936101e2047c1b1800b014e3fc473f8fe71f46443c22e8b412001026601b8333012e0b740528069000600e407d80b6812f047c7ee80370666037406284a5094e13f41b1800b012e035c04c8332812f040473880371cda037404b92290151040601b84370666031425284fd001611fa07ec47f01d700dc02d893525420ae404381011595037619980c501ba4eb40758fd11fb200dc001800b014e48cc46288eb05223e62075c33301ba4eb45138fd1006e031400580a71fb204947ef40dd806e0ccc25280c509fa002c23f80370666129406284fd06c6000c02d93eb126a4a8466780871cda114408089c3278e0ae42148117011200dc001810105720d8c7368ccf278e0a04005802301ab00b42758042818b03147ec833324823f52062c0c51faa0ccc25284671fa103160628333252e3f52062c037001610dc19983af011200dc1b184370c62159c26380d4817f135401b4069806e4abc03c827f0a12129c513806880eb00dc2748074816f00dc9b0811c811b00dc1b1800305ba2b6c0528057055d021e01b92650bce36dc075403986ba42ba017c935006d000e0eb80b7006e0374001807902b600bc062836301fa0424253803923b23b1c1b9921d010e107c0468d8e810f0dcc90e8771083e1bdca17840e80730314253810900d2037401c8087017e474a043c03701ba000c07e91d90212031425380690fb201e40178363010e01d4208862d0a52107c380870f0f6a103a07ec03901ba000c06280fd094d02fe01b800b014e02fc8ec40fd806e11c4233800b014e16fc03480fd23b102fe05f91ac81fb46b48e980bfa3a202fc8eb406396d6018c5af40dd892a00e2060c1d116d100e6017803923a902dea2d8002811f46cc8f385b523d101a601b836326c20b7405286870c5e1c3c34293a08073125c0178fdc8007000c017811f2395000e01b8003020e056c05b80c100b600e423480690e321c342284069806e03040ad8107000602dc01c8469254224d49f5805b23e603141b1841d011e11447b58069147205340754069806e030402d8935254200bc0ad8107000602dc01c8469011e11447b591f306c64fac20e80c506e6104c932870f094e03ac094815500d2037440a811f23c2442c7ee91d502ee0d3206ec81f071e0f4a047c03702b6000c9f5802f020e00e427a84410e061c54047840a807300dc1b19311154a1c6427a8039295503060018107005e289c01b800b014e047c0b140b7806e000c0ad80c506c6002c9b082dd01e201e420e8ad901f9000e01b810700060b740528199016d023e01b805b1d5e1a3c22840038006037403c8123006e0224083815b005e031400584a5094e0924191921d105a1bf412980c0800700dc0478003005e041c06e800b014e053c0b685d3105e058e88591dd23662c4c7ee414f806e041c047814f000603143ec80dd02de) (ReplayFast.packedGroup 6 0xdac1ac8114806b00d4071800b00261f7499e8349034e02e43da87390e7a084c113403581c61f7456984070016004c1a4805d0306059c5b48035034a0f249d99447044d017600580130fba502498a81a500b725dc2134047808a02dc1548013059a101c15b800b0416125c8ea915f01664ecc0728035878a0efc5b4400b8016005c022401d80d2069410780e90ced002e00580b7006a0114159801d03ae4a5c89c80a7251e1ba45d5400b802600740eb807f0fba070c042804f0142011405b800b036e099420380cd008e2da201ac01d01c6075c3ee80b7252e004401a80578386129201acfad1fb609447ef8fd7014e00d40d984ad01923f6200ec045016e06dc00e8683019a1eac3d980e3002601e4738805704ca0b1c0b54057816e075c7ef86db002601140058fd50b6e39c404184070f321f7402b8add1fb61d6c403805b12a23f4443981370131016e7ea8fdb1fbe10dc05494b080af01e43508381094a19b425a805d0129004e02281d70fba14240818013036e005c0718199019a015c7ea8fdf1fb204640498fd101b606b202bc0b7008a00761598518802f02dc0da912305523eb2009c7dd008a1424009817d0182053c02d801b00b2029408880ab033603f499981348027075c0228509002604443d5801d014201c41a98057002e129c2ad81e9097204a41e7405783ae01140098111003a0314050816f06a602dc92d808d031a0104113803b07920a4a00ec7dd03ae0114081801302221eac284811d013a007402b83cd25621804082401d809e0074007801b26863ae404b809a813b013c1e484212562296c04dc60103ed015e01d87dd00ae02f41dc83cf207210d202bc04f00ae02940f8899b027e0e341e740138fba040c03c817b03fe004c00d800f01361ecc06693b324fa157c1e283c3077e02740738a5b01e607c204dc34901d608b43da81310e725052009c7dd069205ec0758509023a01e405080bf002608b405c87b50262105c04d8341007605d417d81e30765004e05080bf0fba040c1a4817b01d6142408e80790f6603349d98db70ab60f141df870b0972074c55880130076121421a41039fd2075a031c0790b9a040c284803b005205cc090807300c501fe0e1807e810b08040d28393010908be0d58ba083f302dc117823280f7075c03d84a680c7018c23881f8832f14243a88173032d08d61178bf6846708fc5d7830b17ed08be11f87fb0fc22fe2116c6fd0e0e1ed2096cacf0cda12a208ec95307e2029203fc12d007a01fa022c045179a04745dc87ef178d04760228bcd045a1f74100839517921f9c5e3404583ae1f74008c04500220474253422d8fba14241168045179908b61168bc10fda2f1a116c1d70b9a2f1c3f087e70fde2f2c5e48f59177103c61af836b01e106de05b81b71fba0acc89d422b8c3a05c210ec08907ad086e1858bc683bf077c7ea421984820d84a4c421797822d340e88bb8831300fc0ff8188842b013c0a18109007e01f2109c1a5080507e60fc8b5f16fa06ac8f291db0f72478a07ac0f50275084601e807c81273f6c7e88fd91fbe024c7f0420f872a08020f9c8fb03e64722104c059009e4ac452e838b01a9081e07a8203873604ea100c18b01e107ee03c816f278e02820d2c18b034907e60fb839714f503ae07580bd014903b6076817883ef01cc06a41f581ae2d2a0f9c45f235507be09581ed839201f2047c04f0256023a0e5c04f03b2070c01f81cb014107ae0e184a28113022403841e782b6028c1b9414d828e05320efc10f1f3107161ad835901f9020601f81c5038202020ecc04f0189074e0ff93b30d0600b41958100811b063404641cf809e00f405080c50397020425b807e8133051c04c414183fe14c2030c06108fd04fe030813e827701840a0404380c2010a06bc0610275035603080d6819f018406a40a780c2033a03fc07f014d020604080a680fb01f40534085810a029a08dc11b014d04ae09580a6839309d405341c584f2029a0e1c473014d04b609680a6838311d405341038206029a01ec03d014d00fe01f80a6809f013c053409b8136075a02fc0af00bd00460088196813f1d3c04f41bd90aa02da0ddc1ab26e9002600480b6836f0ad405b41b589c202da0d9c1ab268d06c60d5924e806f1a7401b41af80ae279a03fc04f00fd0206027808080fb013c03e41ada776029a0d5c255016d06a602d845082d73e147cc816b256906961c880f0822f0a6c01640ad80b6114410a811680bf006c05681928023004402f411d8af2160408e80a4820f1f7436780450a1d02de05b810682334eb408c40b7892e02da077c10102f21a0c0d1405596f2118c5b240378bc603ba001c00300aa00da035c00300d600da044c0890349017e02f8036834f090c01b405380a600da0d1c003059200da038c071006d02ae055803681ff03fc01b40e180060382019c089006500460448010834306ec01b4119823200da0cfc541006d06760018788833309f401b41978112131a0cac4f9006d064e15c8036831f283c01b40e381c600da088c003022106360019046802f022400b40f3811203ca090c121006d062e29d8036826702240994189811208ca0c3c0890459060604481d282fb4b3c01b417b84ce00da0bcc213006d05de96f803682eb000c3704173a3de00da061c003018503de07b803682e3)) (q (ReplayFast.packedGroup 6 0xbe0018635016e0034105801d037e00d2014c003003a00340df80110042008c0ef80b70686082c20080290c6a00bc01ac0f7040604ec13b80351ec62e6c1858bdc806b02dc5d6830b187900be0018635169e01347b1867316b100a600e800d037e0044010802303be003c09380a10052177c7ed81ab169607dc015ca15007100a600e81270142008c03080c5001a00441a18041001e06fc20080f7040e03d40e28a15032605fc9e884cf03521af436081010106207a011c01d00220084200800f003e04440208079001a06fc0ec808103de008c0128fdb009e02840b7800f003a004400681bf142a017ca568215042216749304025809e05bc0f380168047013c0508ecb27a2285401140218802004400e800f093e007e2a1801f024e129200fc3430f6212bc0bf846f01120f4200ec00328b6476424b800328b63f82009cc2b17b6000c23180f90c6a082c053401180260034008800f003a007c010802500524de401591c523a211bc2a18b13008646b411581628057125c00e4029801a06fc00880b7004213ec06b801d04ca114c0368b56804b01240454021801e2474009401f89320076006800f0026004448e80199ede3f5c0df84d301ae05747ea4013801a0044007945b037e099405b84d301ae13ec5aa8b490696060c01280310026082c00c801d0122125c065849e803b00c44208843106e21c40d881bb01c2471484091c7005e166c27b4019a392421c26091d2802702dc053928f03e90046008804f014206140068013094a129c22981470386164c00e834b003e00640068497238a042c84140198696006424b81d509be19f48e291d1029221b200fc021001900760068013094a02dc0e184d3009e02840df8c0f061609945d18b6d00e6060c0aa80ee8027004c0db805709a6013c05081d900f200340df801d28d212dc5de8b970436030a00cc34b092e001400c401d801a06fc00e818302ce2d8200ec003003a015c269804f014200340a28bbd169a2f240e6900d16c2249c494815309b228245db801f05a62f2c1e68bb4803b003c02780a10026015c00681bf00f2076400e802902f603ec102874f09a6004401588150952051c0e081a10c62050c02885ed0072142c3d4402b801a06fc20094a707b100a6102800d037e10040888b4d042e073440a94a716c10076a4c809e802b1ebc3a24013801e004c03c85cb0386072c37e870b09ae00aa009c003001a06fc00880810026051401f804f0142076403c84d3003a0a3c07d81ff02f600b40a8815713860534318801516da2d9c06183dd080a0e8c457892b01a21d3c04f81ed025d005600681bf0802312c0e6932d0d160f3c114821f06760bcc9da8014803b00340df8011002600fc0ec8111002e00745b08021837e099200ec0a309a6056c040804f014205bc0ec8079001a06fc0a88bbd178e030c1858b97021207245e181e7278e091c9da874f178a012c31b91c8802f013c0b781a3031a086403e4013809e02840c18167032606240888b608023013c007800d037e10042e2816902b2060c0b380750022134c09e8b6d072e0a4c06140118b8a07aa007c00302450036001800b0272075c51380648017000c03280d903ad000e02280030016005c24981b68017000c022800b003a003c005807902f603ac008874f001a04c41cc82268023075c3ee80110006103c005801325620eec993800b00264ac43ee81d703fe00440078003035e39c475c83c7029e0c549c740138fba075c008800f00164c54009400f8016075c00187dd001e00442078201034a11ea007c7dd041e003a00ec6a70221003e05b8003008a075c3ee8011046a0c2411f400d8e9e0e3c098400b801a002c3ee81d70022000c0fc400d80161f740eb801100b5002e005817b008a01e43ee818b001a003c0d283910a1204c405b8e710e0e1c2c0a782b70ab60334768400f83ae062c3ee81ff002205ec0718079143e0e240c083bb04024ecc9a183c70a1204c40a780631d92065476a87551da2041c761400d8fba075c0088221008a002c0bd800f008200341ca80b700060964183844a80270284001817d03d2078401d8cea801b075c050818b000601e43ee820102fa07a40f2813103c2065c01d8029025a33aa005c04503ae000c3ee8111252a18143008011001a002c0078223018a02840d181c5002601a40f0817d0439004e3ee8775084d00363ee81d7008a04440088003252a01cc45181a3009e07dc1c8840e8017000c0228111252a021c30087dd0026068c00d8a5b016e0e840058389033a003410080a5066a0f1c060803b0321002e3ee800a8027075c001804502224a5404387dd002217f4300860500b20dbc1ad817703fa00b43ba82250042004c28483430076103c05a938e802718143ee860106b61dd401a4003803a1f74001835b13ae004c01ac0690017075c0088426800700740eb8045006a04443ee8011008e002c009807f006e17f4180800325ce18b43a780f1033e3a0403d94b11fa9000e0eb8045006a044408987dd0016007403f84a5006e1ce4008801300f24cec033805d026601ac0938003031601ea03fd25b0412068a00ec7dd03ae011401a81110022002c0099297275a180424286a1003a109a02ec0792666496c25e817901da19f407f85d2806b011c0098f9900f205ec00581ff00ba00d405b405d86d2) (q (ReplayFast.packedGroup 5 0xc007801f0012008410681a1097a125c00291c5235a475c8e8801182f2137403b8010802b0614005c0a1009e000e08f8003001e002600a84bc80074dec0048fd700163f542d6810f037e000c00c8017006a3f6c0de883910e2006c00e816502d606143d893f315bd005e001800b1faa083400b8fd91fa208f42a18fac804302640eb401f835a075a008c01117d9007600881da803700440ee400380063f8200ac5cb03ad002600181d700224dec00a8497016e47648e291ad144e441400b91d3035606ec232883b106616a4452846f22be0aa4004830d23ae0af41369247024a47443db81850b4215d200bd3ad03ad005600181d7002a289c09c4015892e44149bd91c5000602dc0188b1314fe20d441f91d923a211bc024915f02c20aa40729066802300440eb4013807a046c04740118036005400880a7002d004600b80030c6a003400a801b001e004405d81bf00e6033c3b7833d072e007c2318b4f021e07440e681c70026015400e8b82803f005400d8073019e0e5c008833d001a003c05d81bf16b2043c0e881cd038e004c5bc8b91003b17140bf8038802f005c05b830506122eaa00bc2bf016d00560d6804f014205bc008803d0036003c00e800d037e005400b801f02fe008c010807c8047013c05080730056037200bc1d900f20cf400b8023042201cc06e4023809e02840b78020803f007c00a804f014205bc008803d03b2006c007801d00f200340df848f0256005c010ca152959005e01e804f002e0d840298024803f004401e86fd068e007c057817f02b6023c06f401f80220d1c00787af0dfe0054027840100e20f4200ac04f0142004401e81d90036003c03c840108de05ec0a1801f0dfa1c043d7834707b2008401380d3030e1d9c00a4021807a013c016829907a1007e00d800f08de050c0ec80fb009e004401e801d00f200340df801f06ba0d7c095833d039e08442478147051a05fc2f681930b8a00f40ec804f00f200cc38d80b1022e04ca00fc01b001e11bc0a181d901f605ec02780a1002200f400e807903f603743bc814d00fa1efca2882308037003c00e801100f21004020801f00424c5400d804f03b202040f7816d0dfa50e200dc0110042502400e9315031e05040bd8401001e007c00d86710949006e00e8ab5001e004400681bf080203548a7839702be006c02f80a10b8a008c03081a90b0e208401b80ac8047003400e817103e6168c5a94021800600441a1820b003a00340df80211faa008c0ef8029005e00d45ec8b5301ee080c09d8c05072e08bc7b1403588ca3f6a017c029003a00340df80110042008c0ef8fd506864eb4017857316a5) (ReplayFast.packedGroup 2 0x18499000600049bc40038b9e00060078003003e12f4004820d0042068400b8fd5000200147fb8fe500223ff2000c00f002a002c001810d003e083400480171faa00342508453004239c47ec8fdb1fa20df45a080c711ce00040038fdf00de21840dc817902963dbc7c2803d00be05540098516802f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31209 : (runProg 6 (evenMask 217) (s31209,get4 s31209 0) p31209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h86 h94 h98 h103 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3282,(R Z7028 u70 70),(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z4202,(R Z7820 u110 110),(R u65 Z866 65)⟩,⟨Z1606,(R (R Z4863 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2580,(R Z5703 u120 120),Z2580,Z2580⟩⟩,⟨⟨(R Z190 u72 72),Z3519,(R (R Z7250 u34 34) u98 98),(R Z190 u72 72)⟩,⟨Z1035,(R Z4456 u120 120),Z1035,Z1035⟩,⟨(R Z1870 u98 98),Z5071,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u101 Z2734 101),(R Z6096 u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3780,(R (R Z7444 u34 34) u98 98),(R u91 Z557 91)⟩,⟨Z1208,Z4642,Z1208,Z1208⟩,⟨Z2226,(R Z5189 u120 120),Z2226,Z2226⟩,⟨(R u121 Z2932 121),(R Z6715 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4020 u8 8) u72 72),(R (R (R Z7646 u34 34) u98 98) u110 110),(R u94 Z709 94)⟩,⟨(R u27 Z1400 27),(R (R (R Z4769 u8 8) u72 72) u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,Z5415,Z2418,Z2418⟩,⟨(R u57 Z3112 57),(R Z6919 u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3313,(R Z7089 u110 110),(R u65 Z28 65)⟩,⟨Z925,Z4264,Z925,Z925⟩,⟨(R u94 Z1644 94),(R (R Z4881 u8 8) u72 72),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2626,(R Z5785 u120 120),Z2626,Z2626⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3570,Z7293,(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1092 u86 86),Z4512,(R Z1092 u86 86),(R Z1092 u86 86)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R Z5090 u86 86),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6338,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z598,Z3833,Z7489,Z598⟩,⟨(R (R Z1252 u72 72) u120 120),Z4686,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2251,(R Z5231 u120 120),Z2251,Z2251⟩,⟨(R u57 Z2948 57),Z6759,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,Z4052,Z7679,Z758⟩,⟨Z1467,(R (R Z4789 u8 8) u72 72),Z1467,Z1467⟩,⟨Z2442,(R Z5473 u86 86),Z2442,Z2442⟩,⟨(R Z3182 u30 30),(R Z6942 u70 70),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,Z7164,(R u65 Z69 65)⟩,⟨(R u91 Z973 91),(R Z4334 u86 86),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1799,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1799,Z1799⟩,⟨Z2653,(R Z5834 u120 120),Z2653,Z2653⟩⟩,⟨⟨Z475,Z3644,(R (R Z7333 u34 34) u98 98),Z475⟩,⟨Z1152,Z4546,Z1152,Z1152⟩,⟨Z2130,Z5129,Z2130,Z2130⟩,⟨Z2850,(R (R Z6542 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z616,Z3877,(R Z7546 u110 110),Z616⟩,⟨Z1348,Z4726,Z1348,Z1348⟩,⟨Z2267,(R Z5326 u86 86),Z2267,Z2267⟩,⟨(R u121 Z2981 121),(R (R Z6819 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z778,(R Z4108 u120 120),(R (R Z7745 u34 34) u98 98),Z778⟩,⟨(R u94 Z1532 94),(R (R (R Z4806 u8 8) u72 72) u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2467,(R Z5501 u86 86),Z2467,Z2467⟩,⟨Z3236,(R Z6970 u70 70),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z141,Z3443,Z7199,Z141⟩,⟨Z1015,(R Z4406 u120 120),Z1015,Z1015⟩,⟨Z1836,(R Z4965 u86 86),Z1836,Z1836⟩,⟨Z2675,Z5963,Z2675,Z2675⟩⟩,⟨⟨Z507,Z3743,(R Z7385 u110 110),Z507⟩,⟨Z1187,Z4602,Z1187,Z1187⟩,⟨Z2193,Z5163,Z2193,Z2193⟩,⟨Z2872,(R Z6608 u110 110),Z2872,Z2872⟩⟩,⟨⟨Z669,(R (R Z3988 u8 8) u72 72),(R (R Z7592 u34 34) u98 98),Z669⟩,⟨(R u91 Z1383 91),(R (R (R Z4753 u8 8) u72 72) u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2345,Z5387,Z2345,Z2345⟩,⟨Z3075,(R (R (R Z6891 u34 34) u70 70) u98 98),Z3075,Z3075⟩⟩,⟨⟨Z806,Z4154,(R (R Z7763 u34 34) u98 98),Z806⟩,⟨(R u27 Z1559 27),(R (R Z4840 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),(R Z5581 u120 120),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3266,(R (R (R Z7000 u34 34) u70 70) u98 98),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3291,(R Z7035 u70 70),(R u1 Z10 1)⟩,⟨Z878,Z4218,Z7827,Z878⟩,⟨(R Z1627 u30 30),(R (R Z4869 u8 8) u72 72),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2589,Z5707,Z2589,Z2589⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3525,(R (R Z7254 u34 34) u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1039,Z4464,Z1039,Z1039⟩,⟨(R u101 Z1902 101),Z5076,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2742 101),Z6248,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z576,Z3787,(R (R Z7449 u34 34) u98 98),Z576⟩,⟨Z1216,(R Z4660 u120 120),Z1216,Z1216⟩,⟨Z2231,(R Z5193 u86 86),Z2231,Z2231⟩,⟨(R u121 Z2936 121),(R (R (R Z6721 u34 34) u70 70) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z728,(R (R Z4028 u8 8) u72 72),(R (R Z7650 u34 34) u98 98),Z728⟩,⟨(R u91 Z1421 91),(R (R Z4776 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2429 u103 103),(R Z5428 u86 86),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3137 121),(R Z6924 u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R (R Z7108 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R Z932 u86 86),Z4278,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1649,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1649,Z1649⟩,⟨Z2639,(R Z5803 u120 120),Z2639,Z2639⟩⟩,⟨⟨Z406,Z3579,Z7300,Z406⟩,⟨Z1098,Z4522,Z1098,Z1098⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R Z5096 u86 86),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨Z2806,Z6366,Z2806,Z2806⟩⟩,⟨⟨Z604,Z3859,Z7498,Z604⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4694 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2255,Z5282,Z2255,Z2255⟩,⟨(R u57 Z2952 57),(R Z6773 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z764,Z4074,(R (R Z7733 u34 34) u98 98),Z764⟩,⟨(R Z1472 u30 30),(R (R Z4794 u8 8) u72 72),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2446,(R Z5478 u86 86),Z2446,Z2446⟩,⟨(R u94 Z3188 94),(R Z6946 u70 70),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,(R (R Z7178 u34 34) u98 98),(R u1 Z92 1)⟩,⟨(R u91 Z982 91),(R (R Z4354 u86 86) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1812 u103 103),Z4904,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2657,(R Z5853 u120 120),Z2657,Z2657⟩⟩,⟨⟨Z482,Z3651,(R (R Z7353 u34 34) u98 98),Z482⟩,⟨Z1170,Z4554,Z1170,Z1170⟩,⟨(R Z2141 u34 34),Z5135,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6552 u34 34) u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z630,Z3882,(R Z7554 u110 110),Z630⟩,⟨Z1357,(R (R Z4733 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2271,Z5354,Z2271,Z2271⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6840 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z784,Z4118,(R (R Z7750 u34 34) u98 98),Z784⟩,⟨(R u94 Z1539 94),(R (R (R Z4810 u8 8) u72 72) u86 86),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2471,(R Z5507 u86 86),Z2471,Z2471⟩,⟨Z3245,(R (R Z6976 u70 70) u110 110),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3462,(R Z7209 u110 110),(R Z164 u8 8)⟩,⟨Z1021,Z4420,Z1021,Z1021⟩,⟨Z1850,Z5039,Z1850,Z1850⟩,⟨Z2682,(R Z6056 u70 70),Z2682,Z2682⟩⟩,⟨⟨Z511,Z3753,Z7404,Z511⟩,⟨Z1193,Z4610,Z1193,Z1193⟩,⟨Z2201,Z5171,Z2201,Z2201⟩,⟨Z2877,(R Z6656 u110 110),Z2877,Z2877⟩⟩,⟨⟨Z673,(R (R Z3996 u8 8) u72 72),(R Z7599 u110 110),Z673⟩,⟨(R u91 Z1388 91),(R (R Z4757 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,Z5392,Z2388,Z2388⟩,⟨Z3092,(R Z6902 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z813,Z4164,(R (R Z7767 u34 34) u98 98),Z813⟩,⟨(R u27 Z1566 27),(R (R Z4846 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z5663,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3270,(R Z7009 u70 70),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3297,(R Z7047 u110 110),(R u65 Z20 65)⟩,⟨Z898,(R Z4238 u120 120),(R Z7841 u110 110),Z898⟩,⟨Z1631,(R (R Z4873 u8 8) u72 72),Z1631,Z1631⟩,⟨(R Z2593 u98 98),(R Z5757 u120 120),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3545,(R Z7272 u110 110),(R (R Z268 u5 5) u8 8)⟩,⟨Z1044,Z4474,Z1044,Z1044⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5081,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2753,Z6276,Z2753,Z2753⟩⟩,⟨⟨Z588,Z3822,(R Z7468 u110 110),Z588⟩,⟨(R Z1225 u8 8),Z4668,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2237,Z5206,Z2237,Z2237⟩,⟨(R u121 Z2940 121),(R Z6730 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z737,(R (R (R Z4036 u8 8) u72 72) u120 120),Z7665,Z737⟩,⟨(R u91 Z1425 91),(R (R Z4781 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2434 u103 103),(R Z5445 u86 86),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3144 121),(R Z6929 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,(R (R Z7132 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z936,(R Z4298 u120 120),Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2645,(R Z5811 u120 120),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z441 65),Z3596,Z7313,(R u65 Z441 65)⟩,⟨Z1105,Z4530,Z1105,Z1105⟩,⟨(R u121 Z2096 121),(R Z5100 u86 86),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2824,(R (R Z6454 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z608,Z3863,(R (R Z7523 u34 34) u98 98),Z608⟩,⟨Z1307,Z4706,Z1307,Z1307⟩,⟨Z2259,(R Z5307 u120 120),Z2259,Z2259⟩,⟨(R u121 Z2973 121),Z6793,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z770,Z4086,(R (R Z7737 u34 34) u98 98),Z770⟩,⟨(R u94 Z1481 94),(R (R Z4798 u8 8) u72 72),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2451,(R (R Z5484 u86 86) u120 120),Z2451,Z2451⟩,⟨(R u94 Z3199 94),(R (R Z6953 u70 70) u110 110),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3390,Z7183,(R u65 Z116 65)⟩,⟨Z1002,(R Z4362 u86 86),Z1002,Z1002⟩,⟨(R Z1817 u103 103),(R Z4955 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2661,(R Z5864 u120 120),Z2661,Z2661⟩⟩,⟨⟨Z489,Z3713,(R (R Z7358 u34 34) u98 98),Z489⟩,⟨Z1177,Z4570,Z1177,Z1177⟩,⟨(R (R Z2164 u98 98) u110 110),(R Z5144 u120 120),(R (R Z2164 u98 98) u110 110),(R (R Z2164 u98 98) u110 110)⟩,⟨Z2863,(R (R Z6560 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨Z645,Z3892,(R Z7572 u110 110),Z645⟩,⟨(R u27 Z1369 27),(R (R Z4740 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2313 101),Z5377,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6844 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z796,(R Z4130 u86 86),(R (R (R Z7754 u34 34) u98 98) u110 110),Z796⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z4819 u8 8) u72 72),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2481,(R Z5547 u120 120),Z2481,Z2481⟩,⟨Z3257,(R (R (R Z6992 u34 34) u70 70) u98 98),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z175,Z3472,Z7223,Z175⟩,⟨Z1027,Z4434,Z1027,Z1027⟩,⟨Z1861,Z5044,Z1861,Z1861⟩,⟨Z2689,(R (R (R Z6064 u34 34) u70 70) u98 98),Z2689,Z2689⟩⟩,⟨⟨(R u27 Z531 27),Z3757,Z7416,(R u27 Z531 27)⟩,⟨Z1197,Z4620,Z1197,Z1197⟩,⟨Z2214,Z5177,Z2214,Z2214⟩,⟨Z2884,Z6676,Z2884,Z2884⟩⟩,⟨⟨Z680,(R (R Z4004 u8 8) u72 72),Z7615,Z680⟩,⟨(R u91 Z1392 91),(R (R Z4761 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z5403,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3098,(R Z6910 u70 70),Z3098,Z3098⟩⟩,⟨⟨(R Z824 u72 72),Z4178,Z7798,(R Z824 u72 72)⟩,⟨(R u91 Z1585 91),(R (R Z4854 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2548,Z5677,Z2548,Z2548⟩,⟨Z3274,(R Z7019 u70 70),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3306,(R (R Z7058 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z913,(R Z4254 u86 86),Z913,Z913⟩,⟨(R u94 Z1636 94),(R (R Z4877 u8 8) u72 72),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2619,Z5776,Z2619,Z2619⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3563,(R Z7281 u110 110),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1079,(R Z4498 u120 120),Z1079,Z1079⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5085,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2771,Z6318,Z2771,Z2771⟩⟩,⟨⟨Z592,Z3828,(R Z7475 u110 110),Z592⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z4678 u120 120),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2245,(R (R Z5218 u86 86) u120 120),Z2245,Z2245⟩,⟨(R u121 Z2944 121),Z6749,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z752,(R (R Z4044 u8 8) u72 72),(R Z7674 u110 110),Z752⟩,⟨(R u91 Z1429 91),(R (R Z4785 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2438,(R Z5452 u86 86),Z2438,Z2438⟩,⟨Z3158,(R (R (R Z6936 u34 34) u70 70) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,Z7141,(R u1 Z41 1)⟩,⟨(R u91 Z964 91),(R Z4314 u86 86),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1773,(R (R Z4895 u8 8) u72 72),Z1773,Z1773⟩,⟨Z2649,Z5815,Z2649,Z2649⟩⟩,⟨⟨Z455,Z3616,(R (R Z7322 u34 34) u98 98),Z455⟩,⟨Z1114,(R Z4538 u120 120),Z1114,Z1114⟩,⟨(R u121 Z2109 121),Z5112,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2831 u39 39),(R (R Z6534 u34 34) u98 98),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z612,Z3873,(R (R Z7527 u34 34) u98 98),Z612⟩,⟨Z1331,(R Z4716 u120 120),Z1331,Z1331⟩,⟨Z2263,(R Z5315 u86 86),Z2263,Z2263⟩,⟨(R u121 Z2977 121),Z6802,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z774,Z4098,(R (R Z7741 u34 34) u98 98),Z774⟩,⟨Z1499,(R (R (R Z4802 u8 8) u72 72) u86 86),Z1499,Z1499⟩,⟨Z2455,(R Z5492 u86 86),Z2455,Z2455⟩,⟨Z3219,(R Z6964 u70 70),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,(R (R Z7192 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1011,Z4386,Z1011,Z1011⟩,⟨Z1825,(R Z4960 u86 86),Z1825,Z1825⟩,⟨Z2665,(R Z5869 u120 120),Z2665,Z2665⟩⟩,⟨⟨Z498,Z3724,Z7370,Z498⟩,⟨Z1182,Z4586,Z1182,Z1182⟩,⟨(R (R Z2169 u98 98) u110 110),Z5155,(R (R Z2169 u98 98) u110 110),(R (R Z2169 u98 98) u110 110)⟩,⟨Z2867,(R (R Z6568 u34 34) u98 98),Z2867,Z2867⟩⟩,⟨⟨Z660,(R (R Z3980 u8 8) u72 72),(R (R Z7588 u34 34) u98 98),Z660⟩,⟨(R u91 Z1379 91),(R (R Z4748 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),Z5382,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3066,Z6852,Z3066,Z3066⟩⟩,⟨⟨(R Z801 u8 8),Z4140,(R (R (R Z7758 u34 34) u98 98) u110 110),(R Z801 u8 8)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z4828 u8 8) u72 72),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R Z2487 u110 110),Z5558,(R Z2487 u110 110),(R Z2487 u110 110)⟩,⟨Z3262,(R (R (R Z6996 u34 34) u70 70) u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z183,Z3509,(R Z7232 u110 110),Z183⟩,⟨Z1031,Z4448,Z1031,Z1031⟩,⟨(R Z1865 u98 98),Z5062,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2698 u120 120),(R (R Z6078 u70 70) u110 110),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3773,(R Z7428 u110 110),(R u91 Z548 91)⟩,⟨Z1201,Z4632,Z1201,Z1201⟩,⟨Z2221,Z5184,Z2221,Z2221⟩,⟨(R u57 Z2924 57),Z6694,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z689,(R (R Z4012 u8 8) u72 72),Z7624,Z689⟩,⟨(R u27 Z1396 27),(R (R Z4765 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,Z5409,Z2411,Z2411⟩,⟨Z3102,(R Z6915 u70 70),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z836 1),Z4186,(R Z7807 u110 110),(R u1 Z836 1)⟩,⟨(R u91 Z1592 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2568,(R Z5698 u120 120),Z2568,Z2568⟩,⟨Z3278,(R (R Z7023 u70 70) u110 110),Z3278,Z3278⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3283,(R Z7030 u70 70),(R u1 Z5 1)⟩,⟨(R u65 Z868 65),Z4206,(R Z7821 u110 110),(R u65 Z868 65)⟩,⟨Z1616,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1616,Z1616⟩,⟨Z2582,(R Z5704 u120 120),Z2582,Z2582⟩⟩,⟨⟨Z191,Z3521,(R (R (R Z7251 u34 34) u98 98) u110 110),Z191⟩,⟨Z1036,Z4458,Z1036,Z1036⟩,⟨(R u101 Z1898 101),Z5072,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2736 101),(R Z6100 u70 70),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3783,(R (R Z7445 u34 34) u98 98),(R u91 Z558 91)⟩,⟨Z1210,Z4646,Z1210,Z1210⟩,⟨Z2227,Z5190,Z2227,Z2227⟩,⟨(R u121 Z2933 121),(R Z6716 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4022 u8 8) u72 72),(R (R Z7647 u34 34) u98 98),(R (R Z719 u70 70) u110 110)⟩,⟨(R u27 Z1401 27),(R (R Z4771 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2421,Z5416,Z2421,Z2421⟩,⟨(R u57 Z3118 57),(R Z6920 u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3315 u120 120),(R (R Z7097 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z929,Z4270,Z929,Z929⟩,⟨(R u94 Z1646 94),(R (R Z4882 u8 8) u72 72),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2627,Z5786,Z2627,Z2627⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3572,Z7294,(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1093 u86 86),Z4514,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z5092 u86 86),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6340,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z600,Z3837,(R (R Z7491 u34 34) u98 98),Z600⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z4688,(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2252,Z5233,Z2252,Z2252⟩,⟨(R u57 Z2949 57),Z6760,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z759,Z4058,Z7680,Z759⟩,⟨(R Z1468 u30 30),(R (R Z4790 u8 8) u72 72),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2443,(R Z5474 u86 86),Z2443,Z2443⟩,⟨(R Z3183 u30 30),(R Z6943 u70 70),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3376,Z7173,(R (R Z87 u70 70) u98 98)⟩,⟨(R u91 Z977 91),(R Z4342 u86 86),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1800,(R (R Z4901 u8 8) u72 72),Z1800,Z1800⟩,⟨Z2654,Z5837,Z2654,Z2654⟩⟩,⟨⟨Z478,Z3645,(R Z7337 u110 110),Z478⟩,⟨Z1158,Z4548,Z1158,Z1158⟩,⟨(R Z2138 u34 34),Z5131,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z6544 u34 34) u98 98),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z617,Z3879,Z7549,Z617⟩,⟨(R u94 Z1350 94),Z4728,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2268,Z5331,Z2268,Z2268⟩,⟨(R u121 Z2982 121),Z6822,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z780,Z4110,(R (R Z7746 u34 34) u98 98),Z780⟩,⟨(R u94 Z1533 94),(R (R (R Z4807 u8 8) u72 72) u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2468,(R (R Z5504 u86 86) u120 120),Z2468,Z2468⟩,⟨Z3239,(R (R (R Z6972 u34 34) u70 70) u98 98),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z161,Z3445,Z7200,Z161⟩,⟨Z1016,(R Z4408 u120 120),Z1016,Z1016⟩,⟨Z1837,Z5005,Z1837,Z1837⟩,⟨Z2676,(R Z6038 u70 70),Z2676,Z2676⟩⟩,⟨⟨Z508,Z3745,(R Z7387 u110 110),Z508⟩,⟨Z1188,Z4604,Z1188,Z1188⟩,⟨Z2194,Z5165,Z2194,Z2194⟩,⟨Z2873,Z6618,Z2873,Z2873⟩⟩,⟨⟨Z670,(R (R (R Z3990 u8 8) u72 72) u86 86),(R (R Z7593 u34 34) u98 98),Z670⟩,⟨(R u91 Z1384 91),(R (R Z4754 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,Z5388,Z2348,Z2348⟩,⟨Z3076,(R Z6894 u70 70),Z3076,Z3076⟩⟩,⟨⟨Z807,Z4156,(R (R Z7764 u34 34) u98 98),Z807⟩,⟨(R u27 Z1560 27),(R (R Z4841 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2519 121),(R Z5582 u120 120),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3267,(R Z7002 u70 70),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3293,Z7037,(R u1 Z15 1)⟩,⟨Z883,Z4222,(R Z7834 u110 110),Z883⟩,⟨(R Z1628 u30 30),(R (R Z4870 u8 8) u72 72),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2590 u98 98),(R Z5728 u120 120),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3531,(R (R Z7255 u34 34) u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1040,Z4466,Z1040,Z1040⟩,⟨(R u101 Z1903 101),Z5078,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2745 101),(R (R Z6256 u34 34) u98 98),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z578,Z3799,(R (R Z7450 u34 34) u98 98),Z578⟩,⟨Z1219,Z4662,Z1219,Z1219⟩,⟨Z2232,Z5198,Z2232,Z2232⟩,⟨(R u121 Z2937 121),(R Z6724 u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z729,(R (R Z4030 u8 8) u72 72),(R (R Z7651 u34 34) u98 98),Z729⟩,⟨(R u91 Z1422 91),(R (R Z4777 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2430 u103 103),(R Z5429 u86 86),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3138 121),(R Z6925 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3331,Z7111,(R u65 Z33 65)⟩,⟨Z933,Z4282,Z933,Z933⟩,⟨Z1650,(R (R Z4886 u8 8) u72 72),Z1650,Z1650⟩,⟨Z2641,(R Z5807 u120 120),Z2641,Z2641⟩⟩,⟨⟨(R u1 Z411 1),Z3589,(R Z7301 u110 110),(R u1 Z411 1)⟩,⟨Z1099,Z4524,Z1099,Z1099⟩,⟨Z2064,(R Z5097 u86 86),Z2064,Z2064⟩,⟨Z2811,(R Z6380 u110 110),Z2811,Z2811⟩⟩,⟨⟨Z605,Z3860,(R Z7506 u110 110),Z605⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4696 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2256,Z5283,Z2256,Z2256⟩,⟨(R u57 Z2953 57),(R (R Z6783 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z765,Z4078,(R (R Z7734 u34 34) u98 98),Z765⟩,⟨Z1473,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1473,Z1473⟩,⟨Z2447,(R Z5479 u86 86),Z2447,Z2447⟩,⟨(R u94 Z3193 94),(R Z6947 u70 70),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,Z7180,(R u1 Z101 1)⟩,⟨Z989,(R (R Z4356 u86 86) u120 120),Z989,Z989⟩,⟨(R Z1813 u103 103),Z4910,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2658,Z5854,Z2658,Z2658⟩⟩,⟨⟨Z483,Z3707,(R (R Z7354 u34 34) u98 98),Z483⟩,⟨Z1173,Z4558,Z1173,Z1173⟩,⟨(R Z2143 u34 34),Z5136,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R Z2858 u103 103),(R (R Z6554 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3883,(R Z7556 u110 110),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1363 27),(R (R Z4735 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2272,(R Z5359 u120 120),Z2272,Z2272⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6841 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z787,Z4122,(R (R Z7751 u34 34) u98 98),Z787⟩,⟨(R u94 Z1542 94),(R (R (R Z4811 u8 8) u72 72) u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2478,(R Z5508 u86 86),Z2478,Z2478⟩,⟨Z3246,(R Z6977 u70 70),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z165,Z3463,Z7211,Z165⟩,⟨Z1022,Z4426,Z1022,Z1022⟩,⟨Z1851,Z5041,Z1851,Z1851⟩,⟨Z2683,(R (R (R Z6061 u34 34) u70 70) u98 98),Z2683,Z2683⟩⟩,⟨⟨Z512,Z3754,(R Z7405 u110 110),Z512⟩,⟨Z1194,Z4614,Z1194,Z1194⟩,⟨Z2205,(R Z5174 u120 120),Z2205,Z2205⟩,⟨Z2880,(R Z6660 u110 110),Z2880,Z2880⟩⟩,⟨⟨Z675,(R (R Z3998 u8 8) u72 72),Z7605,Z675⟩,⟨(R u91 Z1389 91),(R (R Z4758 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,Z5394,Z2389,Z2389⟩,⟨Z3094,(R Z6903 u70 70),Z3094,Z3094⟩⟩,⟨⟨Z816,Z4168,(R Z7784 u110 110),Z816⟩,⟨(R u27 Z1571 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2532 121),Z5670,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3271,(R (R Z7016 u70 70) u110 110),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3300,Z7049,(R u65 Z21 65)⟩,⟨Z901,Z4242,Z7843,Z901⟩,⟨(R Z1632 u30 30),(R (R Z4874 u8 8) u72 72),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2594,Z5759,Z2594,Z2594⟩⟩,⟨⟨Z300,Z3546,Z7275,Z300⟩,⟨Z1053,Z4478,Z1053,Z1053⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5082,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2764,Z6304,Z2764,Z2764⟩⟩,⟨⟨Z589,Z3823,Z7471,Z589⟩,⟨(R Z1226 u8 8),Z4670,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2239,(R Z5213 u86 86),Z2239,Z2239⟩,⟨(R u121 Z2941 121),Z6731,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z739,(R (R Z4038 u8 8) u72 72),(R Z7667 u110 110),Z739⟩,⟨(R u91 Z1426 91),(R (R Z4782 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R Z5446 u86 86),Z2435,Z2435⟩,⟨(R u121 Z3149 121),(R Z6932 u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R (R Z7133 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R u27 Z941 27),(R Z4300 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4891 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,(R Z5812 u120 120),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z443 65),Z3613,(R Z7314 u110 110),(R u65 Z443 65)⟩,⟨Z1107,Z4532,Z1107,Z1107⟩,⟨(R u121 Z2100 121),(R Z5101 u86 86),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2827 u39 39) u53 53),Z6468,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z609,Z3864,(R (R Z7524 u34 34) u98 98),Z609⟩,⟨Z1321,(R Z4710 u120 120),Z1321,Z1321⟩,⟨Z2260,(R Z5308 u120 120),Z2260,Z2260⟩,⟨(R u121 Z2974 121),(R (R Z6796 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z771,Z4088,(R (R Z7738 u34 34) u98 98),Z771⟩,⟨(R u94 Z1482 94),(R (R (R Z4799 u8 8) u72 72) u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2452,(R Z5485 u86 86),Z2452,Z2452⟩,⟨(R u94 Z3202 94),(R Z6956 u70 70),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3412,Z7184,(R u65 Z117 65)⟩,⟨Z1005,(R Z4364 u86 86),Z1005,Z1005⟩,⟨Z1818,(R Z4956 u86 86),Z1818,Z1818⟩,⟨Z2662,(R Z5865 u120 120),Z2662,Z2662⟩⟩,⟨⟨Z492,Z3716,(R (R Z7359 u34 34) u98 98),Z492⟩,⟨Z1178,(R Z4574 u120 120),Z1178,Z1178⟩,⟨(R (R Z2165 u98 98) u110 110),Z5152,(R (R Z2165 u98 98) u110 110),(R (R Z2165 u98 98) u110 110)⟩,⟨Z2864,(R (R Z6562 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨Z647,(R (R Z3974 u8 8) u72 72),Z7573,Z647⟩,⟨(R u27 Z1371 27),(R (R Z4741 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2316 101),Z5379,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6845 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4132 u86 86),(R (R (R Z7755 u34 34) u98 98) u110 110),(R Z798 u8 8)⟩,⟨(R u94 Z1549 94),(R (R Z4821 u8 8) u72 72),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2484 u110 110),Z5552,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3258,(R (R (R Z6993 u34 34) u70 70) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z176,Z3475,(R (R Z7228 u34 34) u98 98),Z176⟩,⟨Z1028,Z4438,Z1028,Z1028⟩,⟨Z1862,(R Z5047 u120 120),Z1862,Z1862⟩,⟨Z2693,(R Z6066 u70 70),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z541 91),Z3758,(R Z7417 u110 110),(R u91 Z541 91)⟩,⟨Z1198,Z4622,Z1198,Z1198⟩,⟨Z2217,(R Z5179 u120 120),Z2217,Z2217⟩,⟨Z2885,Z6684,Z2885,Z2885⟩⟩,⟨⟨Z682,(R (R Z4006 u8 8) u72 72),(R Z7619 u110 110),Z682⟩,⟨(R u91 Z1393 91),(R (R Z4762 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z5404 u120 120),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3099,(R (R Z6911 u70 70) u110 110),Z3099,Z3099⟩⟩,⟨⟨(R Z827 u72 72),Z4180,Z7802,(R Z827 u72 72)⟩,⟨(R u91 Z1586 91),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2554,Z5678,Z2554,Z2554⟩,⟨Z3275,(R Z7020 u70 70),Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3309,(R Z7062 u110 110),(R u65 Z25 65)⟩,⟨Z918,(R Z4256 u86 86),Z918,Z918⟩,⟨Z1640,(R (R Z4878 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2621,Z5780,Z2621,Z2621⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3564,(R Z7282 u110 110),(R (R Z326 u5 5) u39 39)⟩,⟨Z1081,Z4502,Z1081,Z1081⟩,⟨Z2011,Z5086,Z2011,Z2011⟩,⟨(R u38 Z2772 38),Z6324,(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨Z593,Z3829,(R Z7476 u110 110),Z593⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z4680 u120 120),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2248,(R Z5219 u86 86),Z2248,Z2248⟩,⟨(R u121 Z2945 121),Z6750,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z753,(R (R Z4046 u8 8) u72 72),(R Z7675 u110 110),Z753⟩,⟨(R u91 Z1430 91),(R (R Z4786 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2439,(R Z5453 u86 86),Z2439,Z2439⟩,⟨Z3172,(R Z6937 u70 70),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R Z7146 u110 110),(R u1 Z43 1)⟩,⟨(R u91 Z967 91),(R Z4320 u86 86),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z4896 u8 8) u72 72),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2650,Z5816,Z2650,Z2650⟩⟩,⟨⟨Z459,Z3619,Z7325,Z459⟩,⟨(R Z1121 u30 30),(R Z4540 u120 120),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2112,Z5113,Z2112,Z2112⟩,⟨(R (R Z2832 u39 39) u53 53),(R (R Z6536 u34 34) u98 98),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z613,Z3874,(R (R Z7528 u34 34) u98 98),Z613⟩,⟨(R u94 Z1344 94),(R Z4718 u120 120),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2264,(R Z5318 u86 86),Z2264,Z2264⟩,⟨(R u121 Z2978 121),Z6803,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z775,Z4102,(R (R (R Z7742 u34 34) u98 98) u110 110),Z775⟩,⟨(R u94 Z1527 94),(R (R (R Z4803 u8 8) u72 72) u86 86),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2456,(R Z5493 u86 86),Z2456,Z2456⟩,⟨Z3225,(R (R Z6965 u70 70) u110 110),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,(R Z7196 u110 110),(R u65 Z127 65)⟩,⟨Z1012,Z4390,Z1012,Z1012⟩,⟨Z1826,(R (R Z4962 u86 86) u120 120),Z1826,Z1826⟩,⟨Z2666,(R Z5870 u120 120),Z2666,Z2666⟩⟩,⟨⟨Z499,Z3727,(R Z7377 u110 110),Z499⟩,⟨Z1183,Z4590,Z1183,Z1183⟩,⟨Z2170,Z5158,Z2170,Z2170⟩,⟨Z2868,Z6576,Z2868,Z2868⟩⟩,⟨⟨Z665,(R (R Z3982 u8 8) u72 72),(R (R Z7589 u34 34) u98 98),Z665⟩,⟨(R u91 Z1380 91),(R (R Z4749 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2325 u110 110),Z5383,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3069,Z6866,Z3069,Z3069⟩⟩,⟨⟨(R Z802 u8 8),Z4146,(R (R Z7759 u34 34) u98 98),(R Z802 u8 8)⟩,⟨Z1553,(R (R Z4831 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2488,(R Z5562 u120 120),Z2488,Z2488⟩,⟨Z3263,(R (R (R Z6997 u34 34) u70 70) u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z187,Z3510,Z7233,Z187⟩,⟨Z1032,Z4450,Z1032,Z1032⟩,⟨(R Z1866 u98 98),Z5065,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2699 u120 120),(R (R Z6080 u70 70) u110 110),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3775,Z7429,(R u91 Z550 91)⟩,⟨Z1202,(R Z4634 u120 120),Z1202,Z1202⟩,⟨Z2222,Z5185,Z2222,Z2222⟩,⟨(R u57 Z2929 57),Z6696,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z698,(R (R Z4014 u8 8) u72 72),Z7627,Z698⟩,⟨(R u27 Z1397 27),(R (R Z4766 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2412,(R Z5412 u120 120),Z2412,Z2412⟩,⟨Z3103,(R Z6916 u70 70),Z3103,Z3103⟩⟩,⟨⟨(R u1 Z849 1),Z4190,Z7811,(R u1 Z849 1)⟩,⟨(R u91 Z1596 91),(R (R Z4860 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2571,Z5699,Z2571,Z2571⟩,⟨Z3279,(R (R Z7024 u70 70) u110 110),Z3279,Z3279⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3284,(R Z7031 u70 70),(R u1 Z6 1)⟩,⟨(R u65 Z872 65),Z4210,(R Z7822 u110 110),(R u65 Z872 65)⟩,⟨Z1623,(R (R Z4865 u8 8) u72 72),Z1623,Z1623⟩,⟨Z2585,Z5705,Z2585,Z2585⟩⟩,⟨⟨(R Z192 u72 72),Z3522,(R (R Z7252 u34 34) u98 98),(R Z192 u72 72)⟩,⟨Z1037,Z4460,Z1037,Z1037⟩,⟨(R u101 Z1899 101),(R Z5073 u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),Z6112,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z560,Z3784,(R (R (R Z7447 u34 34) u98 98) u110 110),Z560⟩,⟨Z1212,Z4650,Z1212,Z1212⟩,⟨Z2229,Z5191,Z2229,Z2229⟩,⟨(R u121 Z2934 121),(R Z6717 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z724,(R (R Z4024 u8 8) u72 72),(R (R Z7648 u34 34) u98 98),Z724⟩,⟨(R u27 Z1403 27),(R (R Z4772 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2424,Z5417,Z2424,Z2424⟩,⟨(R u121 Z3132 121),(R (R (R Z6922 u34 34) u70 70) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3316 u120 120),Z7100,(R u65 Z30 65)⟩,⟨(R Z930 u86 86),Z4272,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u94 Z1647 94),(R (R Z4883 u8 8) u72 72),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2630,Z5788,Z2630,Z2630⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3574,Z7295,(R (R Z350 u72 72) u103 103)⟩,⟨Z1094,Z4518,Z1094,Z1094⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R Z5093 u86 86),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6344,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z602,Z3854,Z7494,Z602⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4690,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2253,Z5261,Z2253,Z2253⟩,⟨(R u57 Z2950 57),Z6761,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z760,(R Z4062 u86 86),Z7683,Z760⟩,⟨(R Z1469 u30 30),(R (R Z4791 u8 8) u72 72),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2444,(R Z5476 u86 86),Z2444,Z2444⟩,⟨(R Z3184 u30 30),(R Z6944 u70 70),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨Z88,Z3378,Z7174,Z88⟩,⟨(R u91 Z979 91),(R Z4344 u86 86),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1801,(R (R Z4902 u8 8) u72 72),Z1801,Z1801⟩,⟨Z2655,(R Z5843 u120 120),Z2655,Z2655⟩⟩,⟨⟨Z480,Z3647,Z7338,Z480⟩,⟨Z1164,Z4550,Z1164,Z1164⟩,⟨(R Z2139 u34 34),Z5133,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R (R Z6546 u34 34) u98 98) u110 110),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z618,Z3880,(R Z7552 u110 110),Z618⟩,⟨(R u94 Z1351 94),Z4730,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2269,Z5338,Z2269,Z2269⟩,⟨Z2998,(R Z6823 u110 110),Z2998,Z2998⟩⟩,⟨⟨Z781,Z4114,(R (R (R Z7748 u34 34) u98 98) u110 110),Z781⟩,⟨(R u94 Z1536 94),(R (R (R Z4808 u8 8) u72 72) u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2469,(R (R Z5505 u86 86) u120 120),Z2469,Z2469⟩,⟨Z3240,(R Z6973 u70 70),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3446,Z7201,(R Z162 u8 8)⟩,⟨Z1018,Z4410,Z1018,Z1018⟩,⟨Z1838,(R Z5032 u120 120),Z1838,Z1838⟩,⟨Z2677,(R Z6040 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z509,Z3750,Z7389,Z509⟩,⟨Z1189,(R Z4606 u120 120),Z1189,Z1189⟩,⟨Z2197,(R Z5168 u120 120),Z2197,Z2197⟩,⟨Z2874,Z6622,Z2874,Z2874⟩⟩,⟨⟨Z671,(R (R (R Z3992 u8 8) u72 72) u86 86),(R (R Z7594 u34 34) u98 98),Z671⟩,⟨(R u91 Z1385 91),(R (R Z4755 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2352 u45 45),Z5389,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3077,(R (R Z6895 u70 70) u110 110),Z3077,Z3077⟩⟩,⟨⟨Z809,Z4158,(R (R Z7765 u34 34) u98 98),Z809⟩,⟨(R u27 Z1564 27),(R (R Z4842 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2523 121),Z5584,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3268,(R (R Z7003 u70 70) u110 110),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3294,Z7038,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z894,Z4226,(R Z7836 u110 110),Z894⟩,⟨(R Z1629 u30 30),(R (R Z4871 u8 8) u72 72),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2591 u98 98),(R Z5747 u120 120),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3536,(R Z7259 u110 110),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1041,Z4468,Z1041,Z1041⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5079,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u101 Z2746 101),(R Z6270 u110 110),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z580,Z3818,(R (R Z7451 u34 34) u98 98),Z580⟩,⟨(R Z1222 u8 8),Z4664,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2233,(R Z5204 u120 120),Z2233,Z2233⟩,⟨(R u121 Z2938 121),(R (R Z6725 u70 70) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z731,(R (R Z4032 u8 8) u72 72),Z7655,Z731⟩,⟨(R u91 Z1423 91),(R (R Z4778 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2432 u103 103),(R Z5434 u86 86),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3142 121),(R (R Z6926 u70 70) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,Z7113,(R u65 Z34 65)⟩,⟨(R Z934 u86 86),Z4286,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1652,(R (R Z4887 u8 8) u72 72),Z1652,Z1652⟩,⟨Z2642,Z5808,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z434 65),Z3591,Z7303,(R u65 Z434 65)⟩,⟨Z1101,Z4526,Z1101,Z1101⟩,⟨(R u57 Z2067 57),(R (R Z5098 u86 86) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2813,(R (R Z6412 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z606,Z3861,Z7509,Z606⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4698,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2257,(R Z5303 u120 120),Z2257,Z2257⟩,⟨(R u57 Z2954 57),Z6790,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z766,Z4080,(R (R (R Z7735 u34 34) u98 98) u110 110),Z766⟩,⟨(R u94 Z1475 94),(R (R Z4796 u8 8) u72 72),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2448,(R Z5480 u86 86),Z2448,Z2448⟩,⟨Z3195,(R (R (R Z6949 u34 34) u70 70) u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3386,Z7181,(R u1 Z104 1)⟩,⟨Z999,(R Z4358 u86 86),Z999,Z999⟩,⟨(R Z1814 u103 103),Z4914,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2659,(R Z5857 u120 120),Z2659,Z2659⟩⟩,⟨⟨Z485,Z3708,(R (R (R Z7356 u34 34) u98 98) u110 110),Z485⟩,⟨Z1175,Z4562,Z1175,Z1175⟩,⟨Z2147,Z5137,Z2147,Z2147⟩,⟨Z2860,(R (R Z6556 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3884,(R (R Z7568 u34 34) u98 98),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1364 27),(R (R (R Z4736 u8 8) u72 72) u86 86),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2273,Z5360,Z2273,Z2273⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6842 u34 34) u98 98) u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z789,Z4126,(R (R Z7752 u34 34) u98 98),Z789⟩,⟨(R u94 Z1545 94),(R (R (R Z4812 u8 8) u72 72) u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2479,(R Z5528 u120 120),Z2479,Z2479⟩,⟨Z3247,(R Z6978 u70 70),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3469,(R (R Z7217 u34 34) u98 98),(R Z166 u8 8)⟩,⟨Z1025,Z4428,Z1025,Z1025⟩,⟨Z1853,Z5042,Z1853,Z1853⟩,⟨Z2687,(R (R (R Z6062 u34 34) u70 70) u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u27 Z518 27),Z3755,Z7411,(R u27 Z518 27)⟩,⟨Z1195,Z4616,Z1195,Z1195⟩,⟨Z2207,Z5175,Z2207,Z2207⟩,⟨Z2881,(R Z6664 u110 110),Z2881,Z2881⟩⟩,⟨⟨Z676,(R (R Z4000 u8 8) u72 72),(R Z7606 u110 110),Z676⟩,⟨(R u91 Z1390 91),(R (R Z4759 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,Z5400,Z2392,Z2392⟩,⟨Z3095,(R Z6905 u70 70),Z3095,Z3095⟩⟩,⟨⟨Z819,(R Z4174 u120 120),Z7791,Z819⟩,⟨(R u27 Z1572 27),(R (R Z4851 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,Z5672,Z2537,Z2537⟩,⟨Z3272,(R Z7017 u70 70),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3302,Z7051,(R u65 Z22 65)⟩,⟨Z906,Z4246,Z7847,Z906⟩,⟨(R u94 Z1634 94),(R (R Z4875 u8 8) u72 72),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2600,Z5774,Z2600,Z2600⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3547,(R Z7279 u110 110),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4482,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5083,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2766,(R (R Z6312 u34 34) u98 98),Z2766,Z2766⟩⟩,⟨⟨Z590,Z3824,Z7473,Z590⟩,⟨(R Z1227 u8 8),Z4672,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2242,(R Z5214 u86 86),Z2242,Z2242⟩,⟨(R u121 Z2942 121),(R (R Z6738 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z747,(R (R Z4040 u8 8) u72 72),Z7671,Z747⟩,⟨(R u91 Z1427 91),(R (R Z4783 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2436,(R (R Z5450 u86 86) u120 120),Z2436,Z2436⟩,⟨(R u121 Z3150 121),(R Z6933 u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R (R Z7135 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R u27 Z945 27),Z4304,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4892 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2647,(R Z5813 u120 120),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z447 65),Z3614,Z7317,(R u65 Z447 65)⟩,⟨Z1108,Z4534,Z1108,Z1108⟩,⟨(R u121 Z2102 121),Z5108,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6472 u110 110),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z610,Z3866,(R (R (R Z7525 u34 34) u98 98) u110 110),Z610⟩,⟨(R Z1329 u30 30),(R Z4712 u120 120),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2261,(R Z5309 u120 120),Z2261,Z2261⟩,⟨(R u121 Z2975 121),Z6798,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z772,Z4090,(R (R Z7739 u34 34) u98 98),Z772⟩,⟨(R u94 Z1483 94),(R (R (R Z4800 u8 8) u72 72) u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2453,(R Z5486 u86 86),Z2453,Z2453⟩,⟨(R Z3205 u110 110),(R Z6959 u70 70),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,Z7186,(R u65 Z118 65)⟩,⟨Z1008,(R Z4368 u86 86),Z1008,Z1008⟩,⟨Z1823,(R Z4957 u86 86),Z1823,Z1823⟩,⟨Z2663,Z5866,Z2663,Z2663⟩⟩,⟨⟨Z495,Z3718,(R (R Z7361 u34 34) u98 98),Z495⟩,⟨Z1180,Z4578,Z1180,Z1180⟩,⟨(R Z2166 u110 110),(R Z5153 u120 120),(R Z2166 u110 110),(R Z2166 u110 110)⟩,⟨Z2865,(R (R Z6564 u34 34) u98 98),Z2865,Z2865⟩⟩,⟨⟨Z648,(R (R Z3976 u8 8) u72 72),Z7575,Z648⟩,⟨(R u27 Z1377 27),(R (R Z4742 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z5380,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6846 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4134,(R (R (R Z7756 u34 34) u98 98) u110 110),(R Z799 u8 8)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2485 u110 110),(R Z5555 u120 120),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3259,(R (R (R Z6994 u34 34) u70 70) u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z181,Z3491,Z7230,Z181⟩,⟨Z1029,Z4442,Z1029,Z1029⟩,⟨Z1863,Z5048,Z1863,Z1863⟩,⟨(R Z2694 u120 120),(R Z6068 u70 70),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3762,(R (R Z7424 u34 34) u98 98),(R u91 Z544 91)⟩,⟨Z1199,Z4626,Z1199,Z1199⟩,⟨Z2219,Z5180,Z2219,Z2219⟩,⟨(R u57 Z2915 57),Z6688,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z684,(R (R Z4008 u8 8) u72 72),(R Z7620 u110 110),Z684⟩,⟨Z1394,(R (R Z4763 u8 8) u72 72),Z1394,Z1394⟩,⟨(R (R Z2406 u39 39) u45 45),Z5405,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3100,(R Z6912 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R Z828 u72 72),Z4182,(R Z7803 u110 110),(R Z828 u72 72)⟩,⟨(R u91 Z1590 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2562 u34 34),Z5679,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3276,(R Z7021 u70 70),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3311 u120 120),(R (R Z7072 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z923,Z4258,Z923,Z923⟩,⟨Z1641,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1641,Z1641⟩,⟨Z2623,(R Z5783 u120 120),Z2623,Z2623⟩⟩,⟨⟨Z343,Z3568,Z7283,Z343⟩,⟨(R Z1089 u86 86),Z4506,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u38 Z2025 38),Z5087,(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨Z2784,(R Z6328 u110 110),Z2784,Z2784⟩⟩,⟨⟨Z595,Z3830,(R Z7478 u110 110),Z595⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z4682,(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨Z2249,(R Z5220 u86 86),Z2249,Z2249⟩,⟨Z2946,(R (R Z6754 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z754,(R (R Z4048 u8 8) u72 72),(R Z7676 u110 110),Z754⟩,⟨Z1447,(R (R Z4787 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2440,(R (R Z5469 u86 86) u120 120),Z2440,Z2440⟩,⟨(R Z3180 u30 30),(R Z6939 u70 70),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R Z7159 u110 110),(R u65 Z63 65)⟩,⟨(R u91 Z970 91),(R Z4326 u86 86),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R (R Z4898 u8 8) u72 72) u120 120),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2651,(R Z5828 u120 120),Z2651,Z2651⟩⟩,⟨⟨Z471,Z3620,(R Z7326 u110 110),Z471⟩,⟨Z1148,Z4542,Z1148,Z1148⟩,⟨Z2117,Z5114,Z2117,Z2117⟩,⟨Z2845,(R (R Z6538 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z614,Z3875,(R Z7533 u110 110),Z614⟩,⟨(R u94 Z1345 94),(R Z4720 u120 120),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2265,(R Z5324 u86 86),Z2265,Z2265⟩,⟨(R u121 Z2979 121),(R (R Z6808 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z776,Z4104,(R (R Z7743 u34 34) u98 98),Z776⟩,⟨(R u94 Z1529 94),(R (R (R Z4804 u8 8) u72 72) u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2458,(R (R Z5495 u86 86) u120 120),Z2458,Z2458⟩,⟨Z3233,(R Z6967 u70 70),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3437,Z7197,(R u65 Z129 65)⟩,⟨Z1013,Z4402,Z1013,Z1013⟩,⟨Z1827,(R Z4963 u86 86),Z1827,Z1827⟩,⟨Z2667,(R Z5871 u120 120),Z2667,Z2667⟩⟩,⟨⟨Z501,Z3729,(R Z7383 u110 110),Z501⟩,⟨Z1184,Z4594,Z1184,Z1184⟩,⟨Z2175,(R Z5161 u120 120),Z2175,Z2175⟩,⟨Z2869,(R Z6580 u110 110),Z2869,Z2869⟩⟩,⟨⟨Z666,(R (R Z3984 u8 8) u72 72),(R (R Z7590 u34 34) u98 98),Z666⟩,⟨(R u91 Z1381 91),(R (R Z4751 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,Z5385,Z2341,Z2341⟩,⟨Z3073,(R Z6870 u110 110),Z3073,Z3073⟩⟩,⟨⟨(R Z803 u8 8),Z4150,(R (R Z7760 u34 34) u98 98),(R Z803 u8 8)⟩,⟨(R u27 Z1554 27),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),(R Z5568 u120 120),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3264,(R (R (R Z6998 u34 34) u70 70) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3512,(R (R Z7248 u34 34) u98 98),(R Z188 u72 72)⟩,⟨Z1033,Z4452,Z1033,Z1033⟩,⟨(R Z1867 u98 98),Z5066,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2729 101),(R Z6088 u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3776,Z7430,(R u91 Z554 91)⟩,⟨Z1205,(R Z4636 u120 120),Z1205,Z1205⟩,⟨Z2223,(R Z5187 u120 120),Z2223,Z2223⟩,⟨(R u121 Z2930 121),Z6704,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u94 Z700 94),(R (R Z4016 u8 8) u72 72),(R (R Z7643 u34 34) u98 98),(R u94 Z700 94)⟩,⟨(R u27 Z1398 27),(R (R Z4767 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R Z5413 u120 120),Z2414,Z2414⟩,⟨Z3105,(R Z6917 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z859 65),(R Z4194 u86 86),(R Z7818 u110 110),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,Z5700,Z2574,Z2574⟩,⟨Z3280,(R (R Z7025 u70 70) u110 110),Z3280,Z3280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3290,(R Z7033 u70 70),(R u1 Z9 1)⟩,⟨(R u65 Z875 65),Z4214,Z7826,(R u65 Z875 65)⟩,⟨Z1626,(R (R Z4866 u8 8) u72 72),Z1626,Z1626⟩,⟨(R Z2588 u98 98),Z5706,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R Z193 u72 72),Z3524,(R (R Z7253 u34 34) u98 98),(R Z193 u72 72)⟩,⟨Z1038,Z4462,Z1038,Z1038⟩,⟨(R u101 Z1901 101),Z5074,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),Z6188,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z565,Z3786,(R (R Z7448 u34 34) u98 98),Z565⟩,⟨Z1214,(R Z4658 u120 120),Z1214,Z1214⟩,⟨Z2230,Z5192,Z2230,Z2230⟩,⟨(R u121 Z2935 121),(R Z6719 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z726,(R (R Z4026 u8 8) u72 72),(R (R Z7649 u34 34) u98 98),Z726⟩,⟨(R u27 Z1404 27),(R (R Z4774 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,(R Z5422 u86 86),Z2427,Z2427⟩,⟨(R u121 Z3136 121),(R Z6923 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,(R Z7101 u110 110),(R u65 Z31 65)⟩,⟨(R Z931 u86 86),Z4274,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u94 Z1648 94),(R (R Z4884 u8 8) u72 72),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2632,(R Z5792 u120 120),Z2632,Z2632⟩⟩,⟨⟨(R Z352 u103 103),Z3575,(R (R Z7297 u34 34) u98 98),(R Z352 u103 103)⟩,⟨Z1096,Z4520,Z1096,Z1096⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R Z5095 u86 86),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z6364 u34 34) u98 98),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z603,Z3858,(R Z7495 u110 110),Z603⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4692,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2254,(R Z5281 u120 120),Z2254,Z2254⟩,⟨(R u57 Z2951 57),(R (R Z6769 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z761,Z4070,Z7686,Z761⟩,⟨(R Z1470 u30 30),(R (R Z4792 u8 8) u72 72),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2445,(R (R Z5477 u86 86) u120 120),Z2445,Z2445⟩,⟨Z3186,(R Z6945 u70 70),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,Z7176,(R u1 Z89 1)⟩,⟨(R u91 Z980 91),(R Z4348 u86 86),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,(R (R Z4903 u8 8) u72 72),Z1811,Z1811⟩,⟨Z2656,(R Z5849 u120 120),Z2656,Z2656⟩⟩,⟨⟨Z481,Z3649,Z7340,Z481⟩,⟨Z1169,Z4552,Z1169,Z1169⟩,⟨Z2140,(R Z5134 u120 120),Z2140,Z2140⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R (R Z6548 u34 34) u98 98) u110 110),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z621,Z3881,(R Z7553 u110 110),Z621⟩,⟨(R u94 Z1352 94),Z4732,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2270,Z5353,Z2270,Z2270⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6839 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z783,Z4116,(R (R Z7749 u34 34) u98 98),Z783⟩,⟨(R u94 Z1538 94),(R (R (R (R Z4809 u8 8) u72 72) u86 86) u120 120),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2470,(R Z5506 u86 86),Z2470,Z2470⟩,⟨Z3241,(R Z6975 u70 70),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3447,(R (R Z7205 u34 34) u98 98),(R Z163 u8 8)⟩,⟨Z1019,Z4418,Z1019,Z1019⟩,⟨Z1849,(R Z5038 u120 120),Z1849,Z1849⟩,⟨Z2681,(R Z6044 u70 70),Z2681,Z2681⟩⟩,⟨⟨Z510,Z3752,(R (R Z7401 u34 34) u98 98),Z510⟩,⟨Z1190,(R Z4608 u120 120),Z1190,Z1190⟩,⟨Z2198,Z5170,Z2198,Z2198⟩,⟨Z2876,(R Z6632 u110 110),Z2876,Z2876⟩⟩,⟨⟨Z672,(R (R Z3994 u8 8) u72 72),(R (R Z7595 u34 34) u98 98),Z672⟩,⟨(R u91 Z1387 91),(R (R Z4756 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,Z5390,Z2382,Z2382⟩,⟨Z3091,(R Z6901 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z810,Z4162,(R (R Z7766 u34 34) u98 98),Z810⟩,⟨(R u27 Z1565 27),(R (R Z4843 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),Z5586,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3269,(R Z7006 u70 70),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3296,(R (R Z7043 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z896,Z4234,(R Z7839 u110 110),Z896⟩,⟨(R Z1630 u30 30),(R (R (R Z4872 u8 8) u72 72) u120 120),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2592 u98 98),Z5750,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u38 Z267 38),Z3539,Z7267,(R u38 Z267 38)⟩,⟨Z1042,Z4470,Z1042,Z1042⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5080,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2748,(R Z6272 u110 110),Z2748,Z2748⟩⟩,⟨⟨Z583,Z3820,Z7457,Z583⟩,⟨(R Z1224 u8 8),Z4666,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2235,Z5205,Z2235,Z2235⟩,⟨(R u121 Z2939 121),(R Z6727 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z733,(R (R (R Z4034 u8 8) u72 72) u120 120),(R Z7661 u110 110),Z733⟩,⟨(R u91 Z1424 91),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2433 u103 103),(R Z5441 u86 86),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3143 121),(R Z6928 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z35,Z3339,(R (R (R Z7131 u34 34) u98 98) u110 110),Z35⟩,⟨(R Z935 u86 86),Z4292,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1657,(R (R Z4888 u8 8) u72 72),Z1657,Z1657⟩,⟨Z2644,Z5809,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z437 65),Z3593,Z7308,(R u65 Z437 65)⟩,⟨Z1102,Z4528,Z1102,Z1102⟩,⟨(R u121 Z2093 121),(R Z5099 u86 86),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2815,Z6414,Z2815,Z2815⟩⟩,⟨⟨Z607,Z3862,(R (R Z7522 u34 34) u98 98),Z607⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4700,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2258,Z5305,Z2258,Z2258⟩,⟨(R u57 Z2956 57),Z6792,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z768,Z4082,(R (R Z7736 u34 34) u98 98),Z768⟩,⟨(R u94 Z1476 94),(R (R Z4797 u8 8) u72 72),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2449,(R Z5481 u86 86),Z2449,Z2449⟩,⟨(R u94 Z3197 94),(R Z6952 u70 70),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,(R Z7182 u110 110),(R u65 Z115 65)⟩,⟨Z1001,(R Z4360 u86 86),Z1001,Z1001⟩,⟨Z1815,Z4930,Z1815,Z1815⟩,⟨Z2660,(R Z5863 u120 120),Z2660,Z2660⟩⟩,⟨⟨Z488,Z3710,(R (R Z7357 u34 34) u98 98),Z488⟩,⟨Z1176,Z4566,Z1176,Z1176⟩,⟨Z2159,Z5141,Z2159,Z2159⟩,⟨Z2861,(R (R Z6558 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3886,Z7571,(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1365 27),(R (R Z4738 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2275,Z5361,Z2275,Z2275⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6843 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z793,Z4128,(R (R Z7753 u34 34) u98 98),Z793⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z4817 u8 8) u72 72),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2480,Z5530,Z2480,Z2480⟩,⟨Z3251,(R Z6979 u70 70),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3470,(R Z7221 u110 110),(R Z167 u8 8)⟩,⟨Z1026,Z4430,Z1026,Z1026⟩,⟨Z1854,(R Z5043 u120 120),Z1854,Z1854⟩,⟨Z2688,(R (R (R Z6063 u34 34) u70 70) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u27 Z522 27),Z3756,(R (R Z7413 u34 34) u98 98),(R u27 Z522 27)⟩,⟨Z1196,Z4618,Z1196,Z1196⟩,⟨Z2211,Z5176,Z2211,Z2211⟩,⟨Z2882,(R Z6672 u110 110),Z2882,Z2882⟩⟩,⟨⟨Z678,(R (R Z4002 u8 8) u72 72),(R Z7612 u110 110),Z678⟩,⟨(R u91 Z1391 91),(R (R Z4760 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,Z5401,Z2401,Z2401⟩,⟨Z3096,(R (R (R Z6907 u34 34) u70 70) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z822,(R Z4176 u120 120),(R Z7797 u110 110),Z822⟩,⟨(R u91 Z1584 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,(R Z5676 u120 120),Z2541,Z2541⟩,⟨Z3273,(R Z7018 u70 70),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3303,Z7056,(R u65 Z23 65)⟩,⟨Z911,Z4250,Z911,Z911⟩,⟨(R u94 Z1635 94),(R (R Z4876 u8 8) u72 72),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2616,(R Z5775 u120 120),Z2616,Z2616⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3550,(R Z7280 u110 110),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4486,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z5084 u120 120),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2768,Z6316,Z2768,Z2768⟩⟩,⟨⟨Z591,Z3825,(R Z7474 u110 110),Z591⟩,⟨Z1232,Z4676,Z1232,Z1232⟩,⟨Z2243,(R Z5215 u86 86),Z2243,Z2243⟩,⟨(R u121 Z2943 121),Z6748,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z751,(R (R Z4042 u8 8) u72 72),(R Z7673 u110 110),Z751⟩,⟨(R u91 Z1428 91),(R (R (R Z4784 u8 8) u72 72) u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2437,(R Z5451 u86 86),Z2437,Z2437⟩,⟨Z3155,(R Z6934 u70 70),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R Z7139 u110 110),(R u1 Z40 1)⟩,⟨(R u27 Z954 27),Z4310,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1765,Z1765⟩,⟨Z2648,Z5814,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z450 65),Z3615,Z7320,(R u65 Z450 65)⟩,⟨Z1111,Z4536,Z1111,Z1111⟩,⟨(R u121 Z2106 121),(R Z5111 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2830 u39 39) u53 53),Z6484,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z611,Z3868,(R (R Z7526 u34 34) u98 98),Z611⟩,⟨(R Z1330 u30 30),(R Z4714 u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2262,Z5312,Z2262,Z2262⟩,⟨(R u121 Z2976 121),(R Z6800 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z773,Z4094,(R (R Z7740 u34 34) u98 98),Z773⟩,⟨Z1487,(R (R (R Z4801 u8 8) u72 72) u86 86),Z1487,Z1487⟩,⟨Z2454,(R Z5487 u86 86),Z2454,Z2454⟩,⟨Z3211,(R (R (R Z6961 u34 34) u70 70) u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3415,Z7190,(R u65 Z125 65)⟩,⟨Z1010,Z4378,Z1010,Z1010⟩,⟨Z1824,(R Z4958 u86 86),Z1824,Z1824⟩,⟨Z2664,Z5868,Z2664,Z2664⟩⟩,⟨⟨Z497,Z3719,Z7366,Z497⟩,⟨Z1181,Z4582,Z1181,Z1181⟩,⟨(R (R Z2168 u98 98) u110 110),Z5154,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨Z2866,(R (R Z6566 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨Z656,(R (R Z3978 u8 8) u72 72),Z7576,Z656⟩,⟨(R u91 Z1378 91),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),Z5381,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3052,(R (R Z6847 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z800,Z4138,(R (R (R Z7757 u34 34) u98 98) u110 110),Z800⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z4824 u8 8) u72 72),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2486,Z5556,Z2486,Z2486⟩,⟨Z3260,(R (R (R (R Z6995 u34 34) u70 70) u98 98) u110 110),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z182,Z3508,Z7231,Z182⟩,⟨Z1030,Z4446,Z1030,Z1030⟩,⟨Z1864,(R Z5051 u120 120),Z1864,Z1864⟩,⟨(R Z2695 u120 120),(R Z6076 u70 70),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3763,Z7427,(R u91 Z546 91)⟩,⟨Z1200,Z4630,Z1200,Z1200⟩,⟨Z2220,(R Z5183 u120 120),Z2220,Z2220⟩,⟨(R u57 Z2917 57),Z6692,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z686,(R (R Z4010 u8 8) u72 72),(R Z7622 u110 110),Z686⟩,⟨(R u27 Z1395 27),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2409,(R Z5408 u120 120),Z2409,Z2409⟩,⟨Z3101,(R Z6913 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R Z829 u72 72),Z4184,(R Z7805 u110 110),(R Z829 u72 72)⟩,⟨(R u91 Z1591 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2563,Z5685,Z2563,Z2563⟩,⟨Z3277,(R (R Z7022 u70 70) u110 110),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3312 u120 120),Z7088,(R u65 Z27 65)⟩,⟨Z924,Z4262,Z924,Z924⟩,⟨(R u94 Z1643 94),(R (R Z4880 u8 8) u72 72),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2624,(R Z5784 u120 120),Z2624,Z2624⟩⟩,⟨⟨(R Z347 u72 72),Z3569,Z7285,(R Z347 u72 72)⟩,⟨(R Z1091 u86 86),Z4508,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2028,(R Z5088 u86 86),Z2028,Z2028⟩,⟨(R (R Z2800 u102 102) u120 120),Z6332,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z596,Z3832,Z7480,Z596⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z4684,(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z2250,(R Z5221 u86 86),Z2250,Z2250⟩,⟨(R u57 Z2947 57),(R Z6758 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z755,Z4050,(R Z7677 u110 110),Z755⟩,⟨Z1461,(R (R Z4788 u8 8) u72 72),Z1461,Z1461⟩,⟨Z2441,(R Z5471 u86 86),Z2441,Z2441⟩,⟨(R Z3181 u30 30),(R (R Z6940 u70 70) u110 110),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,(R Z7160 u110 110),(R u65 Z64 65)⟩,⟨(R u91 Z971 91),(R Z4328 u86 86),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R (R Z4899 u8 8) u72 72) u120 120),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2652,Z5829,Z2652,Z2652⟩⟩,⟨⟨Z472,Z3642,Z7327,Z472⟩,⟨Z1151,Z4544,Z1151,Z1151⟩,⟨Z2121,Z5128,Z2121,Z2121⟩,⟨Z2847,(R (R Z6540 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨Z615,Z3876,Z7543,Z615⟩,⟨Z1347,Z4724,Z1347,Z1347⟩,⟨Z2266,(R Z5325 u86 86),Z2266,Z2266⟩,⟨(R u121 Z2980 121),Z6815,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z777,(R Z4106 u120 120),(R (R Z7744 u34 34) u98 98),Z777⟩,⟨(R u94 Z1530 94),(R (R (R Z4805 u8 8) u72 72) u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2466,(R Z5500 u86 86),Z2466,Z2466⟩,⟨Z3234,(R Z6968 u70 70),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3441,Z7198,(R u65 Z130 65)⟩,⟨Z1014,Z4404,Z1014,Z1014⟩,⟨Z1828,(R Z4964 u86 86),Z1828,Z1828⟩,⟨Z2672,Z5872,Z2672,Z2672⟩⟩,⟨⟨Z506,Z3742,(R Z7384 u110 110),Z506⟩,⟨Z1186,Z4598,Z1186,Z1186⟩,⟨Z2179,Z5162,Z2179,Z2179⟩,⟨Z2870,Z6588,Z2870,Z2870⟩⟩,⟨⟨Z668,(R (R Z3986 u8 8) u72 72),(R (R (R Z7591 u34 34) u98 98) u110 110),Z668⟩,⟨(R u91 Z1382 91),(R (R Z4752 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2342,(R Z5386 u120 120),Z2342,Z2342⟩,⟨Z3074,(R Z6884 u70 70),Z3074,Z3074⟩⟩,⟨⟨Z804,Z4152,(R (R Z7762 u34 34) u98 98),Z804⟩,⟨(R u27 Z1558 27),(R (R Z4839 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2511 u33 33) u53 53),(R Z5577 u120 120),(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,⟨Z3265,(R (R (R Z6999 u34 34) u70 70) u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3517,(R (R Z7249 u34 34) u98 98),(R Z189 u72 72)⟩,⟨Z1034,(R Z4454 u120 120),Z1034,Z1034⟩,⟨(R Z1868 u98 98),(R Z5069 u120 120),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u101 Z2732 101),(R Z6090 u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3778,Z7431,(R u91 Z555 91)⟩,⟨Z1206,Z4638,Z1206,Z1206⟩,⟨Z2224,(R Z5188 u120 120),Z2224,Z2224⟩,⟨(R u121 Z2931 121),(R Z6714 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4018 u8 8) u72 72),(R (R Z7645 u34 34) u98 98),(R u94 Z703 94)⟩,⟨(R u27 Z1399 27),(R (R Z4768 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,(R Z5414 u120 120),Z2415,Z2415⟩,⟨(R u57 Z3106 57),(R Z6918 u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z862 65),Z4198,(R Z7819 u110 110),(R u65 Z862 65)⟩,⟨(R u91 Z1598 91),(R (R Z4862 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2578,(R Z5702 u120 120),Z2578,Z2578⟩,⟨Z3281,(R (R Z7026 u70 70) u110 110),Z3281,Z3281⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31209 ok31209)
