import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s34111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309885) (lf 1062977062656868420) (lf 57349)) (node (lf 8412526040113556504708) (lf 1026943873429831776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 1112477078286237708) (lf 1925327) (lf 1925327)) (node (lf 16846266603) (lf 738668409583337486) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 7084324429206577840156) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283796) (lf 98417297096740) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007267) (lf 8117360107336654782484) (lf 2007267) (lf 2007267))) (node (node (lf 10671562903) (lf 1144021518205829148) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 837768498012127272) (lf 1515687) (lf 1515687)) (node (lf 69825498701915) (lf 1153052358504087662) (lf 69825498701915) (lf 69825498701915)) (node (lf 9372081034554964132026) (lf 8117459193125526880288) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218043535) (lf 109964250480692) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 109964049203264) (lf 17114325179) (lf 17114325179)) (node (lf 107598382910851810972958756) (lf 1044912086343778316) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 9482770506747171569856) (lf 9445732855025110859812) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1204359) (lf 3260743) (lf 8781641079862801956934) (lf 1204359)) (node (lf 1384489) (lf 1144040762276560998) (lf 1384489) (lf 1384489)) (node (lf 6241755149) (lf 1044933529236733964) (lf 6241755149) (lf 6241755149)) (node (lf 139104127639725) (lf 9445525677347623534606) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5436088335) (lf 3375481) (lf 5436088335) (lf 5436088335)) (node (lf 131404458745999) (lf 1144016570403504156) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526963769431) (lf 98418102566960) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131061) (lf 990873288056635412) (lf 8121131061) (lf 8121131061))) (node (node (lf 828750302635278484) (lf 107214867333160) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639541) (lf 1035937876733116456) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194702) (lf 6051198665889813790732) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153060609606910172) (lf 8191345248612301635616) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 87046201075363972919820312) (lf 123157785698400) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 869299194036617376) (lf 1144030866067931220) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 1062926485121794060) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 891809488611885104) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 1044957166320730192) (lf 4630618117)) (node (lf 1044936279962468516) (lf 1008916277895102488) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449731087) (lf 1044933529370951694) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538181550126) (lf 990869989521817614) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1220629) (lf 878296495538143256) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681343016) (lf 8486529180390187106332) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832853203) (lf 129754385449028) (lf 14832853203) (lf 14832853203)) (node (lf 991351) (lf 9445795896623801139220) (lf 991351) (lf 991351))) (node (node (lf 6241361941) (lf 878300894926897196) (lf 6241361941) (lf 6241361941)) (node (lf 9150449853405299277976) (lf 9150449846254446313516) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313305) (lf 8117288045344570212364) (lf 70925010313305) (lf 70925010313305)) (node (lf 9445881521099733975230) (lf 8191147092427720228900) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 1035935129564659776) (lf 1335331) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 954873085050912832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870067985174806694) (lf 8781650055176219508748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195163) (lf 1062946276331159600) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 1071984262045827160) (lf 13356032135)) (node (lf 7315234853) (lf 8412426952121298173980) (lf 7315234853) (lf 7315234853)) (node (lf 46734814781461) (lf 738678307805233184) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906709681) (lf 8191075026037589147668) (lf 15906709681) (lf 15906709681))) (node (node (lf 99516339658901) (lf 878300893853155356) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 1135009371282964510) (lf 1482805) (lf 1482805)) (node (lf 139103322218715) (lf 130853897093200) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854497302812360888) (lf 8117360113933724549152) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87971467526284) (lf 878300895061114926) (lf 87971467526284) (lf 87971467526284)) (node (lf 1423205656265392172) (lf 9298276000423524368428) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 140752589668512) (lf 9445471633052583362572) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304359002361) (lf 999889283538616356) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274414894044026257412) (lf 139651400097918) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 745549) (lf 1144037464077221984) (lf 745549) (lf 745549)) (node (lf 16712016101) (lf 8781316789903305113614) (lf 16712016101) (lf 16712016101)) (node (lf 3244331) (lf 120952453726276) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286727) (lf 3440961) (lf 108857557385286) (lf 286727)) (node (lf 6912548903) (lf 1135030264486920288) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 98415686483980) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 8560027918612425900046) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 3342701) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 129754184654988) (lf 8264925057125391384604) (lf 129754184654988) (lf 129754184654988)) (node (lf 103367511432038939215151126) (lf 98417297195044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 9445525680646158417940) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 878300893987373086) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 9371756729744811786280) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 6493893502061884063756) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658067549) (lf 9445624766435030515744) (lf 8658067549) (lf 8658067549))) (node (node (lf 999903581552427150) (lf 1026919680415924276) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 117661167468630) (lf 1581121) (lf 1581121)) (node (lf 128108474425509) (lf 891789697402585100) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260675) (lf 8781713118765142343716) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3195211) (lf 8781713137456840015942) (lf 1597579)) (node (lf 7046832169) (lf 6641584554839210524696) (lf 7046832169) (lf 7046832169)) (node (lf 15906480269) (lf 1071955127001006092) (lf 15906480269) (lf 15906480269)) (node (lf 16980484301) (lf 990869989521653774) (lf 16980484301) (lf 16980484301))) (node (node (lf 663565) (lf 3473785) (lf 663565) (lf 663565)) (node (lf 1071961176731410574) (lf 1117002669220626460) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 53332287332377) (lf 1071955129416925232) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852433461) (lf 1071938082557263892) (lf 7852433461) (lf 7852433461))) (node (node (lf 6107160605) (lf 954870334661230632) (lf 6107160605) (lf 6107160605)) (node (lf 8120639529) (lf 9298194933431208296488) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918370892693662) (lf 666609716033650700) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023726687) (lf 9445723845626832846880) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 106113677910169) (lf 126456924946534) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933327044768) (lf 1026943872825852000) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214782563847118798886) (lf 999876089399148556) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326221) (lf 8560181059691454447664) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3178845) (lf 1062977062656868432) (lf 10000375941)) (node (lf 163830319906850) (lf 1144024266716463128) (lf 163830319906850) (lf 163830319906850)) (node (lf 16040845519) (lf 806232304161914900) (lf 16040845519) (lf 16040845519)) (node (lf 17114718415) (lf 8707854072781503954958) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801155093) (lf 109964250251288) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460911) (lf 9298275991627431346204) (lf 12953460911) (lf 12953460911)) (node (lf 1126021967399051474) (lf 108863664291910) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2040055) (lf 738678305187987488) (lf 2040055) (lf 2040055))) (node (node (lf 2214830101) (lf 878307491996762156) (lf 2214830101) (lf 2214830101)) (node (lf 16778748082) (lf 1026930677746794540) (lf 16778748082) (lf 16778748082)) (node (lf 70925010280529) (lf 8781370831999322030092) (lf 70925010280529) (lf 70925010280529)) (node (lf 70927023841401) (lf 90165322743844) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11208532131) (lf 116561655914580) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 9298167925027583557696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 9445777877827245113356) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326235) (lf 8707854091473201627184) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1188972293469028356) (lf 3391845) (lf 8707863122861712195676) (lf 1188972293469028356)) (node (lf 3288703013) (lf 6346436651858344083484) (lf 3288703013) (lf 3288703013)) (node (lf 51132995510293) (lf 891811143248035872) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153052362330144944) (lf 6493992585651732906004) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 117110136348821) (lf 878307490923020316) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568007182266614972436) (lf 1117002669354844190) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103322218701) (lf 135805524607064) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056315) (lf 8781442900588476366880) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489035404) (lf 954870335063883822) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362592303) (lf 1116994973847191598) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 792710506137124876) (lf 15772475619) (lf 15772475619)) (node (lf 141304358969537) (lf 1153011673150914596) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125906229436579) (lf 1035944475614822484) (lf 125906229436579) (lf 125906229436579)) (node (lf 876623) (lf 1117019164847833190) (lf 876623) (lf 876623)) (node (lf 136904835899561) (lf 720654010268516366) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211569) (lf 130849266335812) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 1062958370958999622) (lf 548899)) (node (lf 11342766215) (lf 1117018061242564708) (lf 11342766215) (lf 11342766215)) (node (lf 5436448837) (lf 98415686582284) (lf 5436448837) (lf 5436448837)) (node (lf 13429788191944845590572) (lf 7305703364793423233038) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 122893) (lf 3285391) (lf 122893) (lf 122893)) (node (lf 3288719375) (lf 837768497206820892) (lf 3288719375) (lf 3288719375)) (node (lf 1108007568553951430) (lf 1062947929356861476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859795) (lf 990873288056537108) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233365) (lf 1008913529518686238) (lf 48930482233365) (lf 48930482233365)) (node (lf 2023615) (lf 1008908582387449896) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424395685918) (lf 639588118806249484) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139105067180253) (lf 1044923081460154400) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509830175) (lf 1135014320561684532) (lf 6509830175) (lf 6509830175)) (node (lf 96718788228421268019740704) (lf 136352865140856) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134705812644005) (lf 8560181039900245147660) (lf 134705812644005) (lf 134705812644005)) (node (lf 3514795) (lf 96762392510512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 129749620555856) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 837764098891808792) (lf 128104984289447) (lf 128104984289447)) (node (lf 6376005711) (lf 1112477078420455438) (lf 6376005711) (lf 6376005711)) (node (lf 139104127393965) (lf 891790796914212878) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 401441) (lf 3219847) (lf 401441) (lf 401441)) (node (lf 26941189365801) (lf 9150539909450900865052) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794139) (lf 12013142084) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 1153002877057957908) (lf 16712114357) (lf 16712114357))) (node (node (lf 155037179543570) (lf 1026913083346157608) (lf 155037179543570) (lf 155037179543570)) (node (lf 12416622745) (lf 109963646435372) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051153) (lf 8707529812508821061644) (lf 53332690051153) (lf 53332690051153)) (node (lf 115457138711701987074490430) (lf 8781695102167609573408) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 123705863938201) (lf 138551552852092) (lf 123705863938201) (lf 123705863938201)) (node (lf 581699) (lf 1144037463137697888) (lf 581699) (lf 581699)) (node (lf 131407277777063) (lf 1152998479011446796) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227925) (lf 990888681219424304) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3162463) (lf 1153051255569743952) (lf 1105927)) (node (lf 163834346455074) (lf 8265105198911463276568) (lf 163834346455074) (lf 163834346455074)) (node (lf 1513262256791076940) (lf 98416223453204) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 9372022478413690945710) (lf 8707908115977032499214) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83418980840616371656237074) (lf 1026904287253135384) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12953460905) (lf 837761900271173662) (lf 12953460905) (lf 12953460905)) (node (lf 53332555767837) (lf 12013207632) (lf 53332555767837) (lf 53332555767837)) (node (lf 2039929) (lf 8560027928508030550048) (lf 2039929) (lf 2039929))) (node (node (lf 1946329101) (lf 963877534184423468) (lf 1946329101) (lf 1946329101)) (node (lf 4362444829) (lf 1144024268058640428) (lf 4362444829) (lf 4362444829)) (node (lf 106390194929471083827036192) (lf 7305649320498383061004) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 70927023808577) (lf 1044925280483311652) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528088969251) (lf 125357748478052) (lf 55528088969251) (lf 55528088969251)) (node (lf 8486430125394151096454) (lf 1135023667752697940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361843598311464) (lf 5903624714399380570126) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3227941) (lf 108857020432452) (lf 3227941) (lf 3227941)))) (node (node (node (lf 3020136461) (lf 3408231) (lf 8781713149551467921500) (lf 3020136461)) (node (lf 59926672416781) (lf 7822176177757792567324) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400518164) (lf 1112510064977739808) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753327947952) (lf 8117306064141126238228) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 7822230218758660702340) (lf 963877533110681628) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 828761849185206420) (lf 900814494748737576) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139103053652125) (lf 1044957171353976926) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980599019) (lf 87966836359200) (lf 16980599019) (lf 16980599019))) (node (node (lf 6375612447) (lf 1026927929101942830) (lf 6375612447) (lf 6375612447)) (node (lf 8523341871) (lf 864793395116638260) (lf 8523341871) (lf 8523341871)) (node (lf 59930162520133) (lf 8707655913298387664908) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304224751841) (lf 1071946878650351652) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125906229469349) (lf 1144030866671910996) (lf 125906229469349) (lf 125906229469349)) (node (lf 12175328519692063703106) (lf 8265105231896812109908) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 136904835670185) (lf 8117288046444081840142) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522869) (lf 140746079010884) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1153030364848652358) (lf 1204357)) (node (lf 11745419399) (lf 1144039659006836836) (lf 11745419399) (lf 11745419399)) (node (lf 6241755205) (lf 990890333708189708) (lf 6241755205) (lf 6241755205)) (node (lf 13429788191944442740780) (lf 8191147080333092323342) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 270351) (lf 3359091) (lf 270351) (lf 270351)) (node (lf 97318524477583) (lf 1008908581582143516) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 135801497747504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 1153002877057794068) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929301) (lf 1144021518340046878) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515577) (lf 1144016571208810536) (lf 1515577) (lf 1515577)) (node (lf 140202833862863) (lf 8707502790911056789516) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664527069) (lf 990879885126467616) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346521) (lf 13423370426) (lf 4362346521) (lf 4362346521)) (node (lf 106115288670369) (lf 1026937275756085332) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062977070778040484) (lf 76971720179724) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211529) (lf 1044931877553078320) (lf 3211529) (lf 3211529)))) (node (node (node (lf 303109) (lf 3260753) (lf 1044956066809086032) (lf 303109)) (node (lf 128105521225897) (lf 9150395792063801491480) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449731143) (lf 98415820701710) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 1044913185855504398) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 172051) (lf 3506559) (lf 172051) (lf 172051)) (node (lf 4362477615) (lf 8412724189696705167388) (lf 4362477615) (lf 4362477615)) (node (lf 778331) (lf 120958292295748) (lf 778331) (lf 778331)) (node (lf 16443547861) (lf 8707863083279293595668) (lf 16443547861) (lf 16443547861))) (node (node (lf 270365) (lf 1116999921246863400) (lf 270365) (lf 270365)) (node (lf 16711688377) (lf 1116994973712973868) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329689) (lf 720652910756888588) (lf 70925010329689) (lf 70925010329689)) (node (lf 140204578824415) (lf 7305703376888051138596) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1008894837821505688) (lf 963877535526600768) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11953940565911115702338) (lf 1144039662160953444) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 9076870068535266394310) (lf 8781641047976964751372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375385) (lf 1071953475720052784) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 1153042459476590680) (lf 10134610055)) (node (lf 3288702989) (lf 6346391615862070296604) (lf 3288702989) (lf 3288702989)) (node (lf 14698602707) (lf 1112518860265586708) (lf 14698602707) (lf 14698602707)) (node (lf 17248936169) (lf 720657308803399700) (lf 17248936169) (lf 17248936169))) (node (node (lf 86321931657363) (lf 878288799225069596) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482931) (lf 954865386187816990) (lf 1482931) (lf 1482931)) (node (lf 105181121531399715726917660) (lf 122057803939920) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 113643749955258445950812216) (lf 792721499911225376) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88521223348365) (lf 1035935128222482476) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389042221) (lf 9298167914032467279916) (lf 8389042221) (lf 8389042221)) (node (lf 141302345490593) (lf 8191093036038052151308) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889394241) (lf 891802891542118436) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 55528894341157) (lf 136352865214584) (lf 55528894341157) (lf 55528894341157)) (node (lf 15570903238) (lf 1117010368754810966) (lf 15570903238) (lf 15570903238)) (node (lf 16712016103) (lf 666610815545278478) (lf 16712016103) (lf 16712016103)) (node (lf 3457321) (lf 1062958370958917700) (lf 3457321) (lf 3457321)))) (node (node (node (lf 918820095354028164) (lf 3211625) (lf 9445795937305731367006) (lf 918820095354028164)) (node (lf 7315234829) (lf 9150341751067296202780) (lf 7315234829) (lf 7315234829)) (node (lf 120960574963860) (lf 1062937480976498720) (lf 120960574963860) (lf 120960574963860)) (node (lf 811091) (lf 792714902841458708) (lf 811091) (lf 811091))) (node (node (lf 2080579607) (lf 1026927927893983260) (lf 2080579607) (lf 2080579607)) (node (lf 516147) (lf 900815594260381736) (lf 516147) (lf 516147)) (node (lf 9298167940976811278492) (lf 1153049059969204328) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816731) (lf 1062937480237973536) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326807) (lf 1144021519413788718) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575583) (lf 1135009372759359540) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 76971183210508) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224555201) (lf 8781641061171104284708) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6641602578041397330052) (lf 1117010368419266646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925325) (lf 9150593984532266614870) (lf 1925325) (lf 1925325)) (node (lf 893035) (lf 8781370833098833657870) (lf 893035) (lf 893035)) (node (lf 3506487) (lf 1071977664975962180) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3326269) (lf 1153049056546455620) (lf 155653)) (node (lf 8412526040113757855876) (lf 1035951072684589152) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794243) (lf 806234502648332300) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 738668410120208398) (lf 16040943843) (lf 16040943843))) (node (node (lf 3154370575) (lf 3244397) (lf 3154370575) (lf 3154370575)) (node (lf 96768634421388) (lf 900814493943431196) (lf 96768634421388) (lf 96768634421388)) (node (lf 1761367) (lf 135800692441124) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 8560081965106489327636) (lf 2007251) (lf 2007251))) (node (node (lf 10268893319) (lf 878294296917508126) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 7084360464600666636328) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 5460875833932270125068) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 8560181050895361425440) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592719) (lf 954870335466537012) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 1008911882130292800) (lf 12819226783) (lf 12819226783)) (node (lf 107598678058756990325784612) (lf 1062926485121695756) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162371) (lf 8707908128071660404772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3293511) (lf 8560289158177139441734) (lf 1335431)) (node (lf 3288670245) (lf 1135043458626453624) (lf 3288670245) (lf 3288670245)) (node (lf 7315496973) (lf 1112516660705427468) (lf 7315496973) (lf 7315496973)) (node (lf 16980484325) (lf 891790796243107854) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436219407) (lf 3408249) (lf 5436219407) (lf 5436219407)) (node (lf 855780697969049742) (lf 900825489059872796) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 53332287348761) (lf 135801497911344) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389566565) (lf 999880487445594132) (lf 8389566565) (lf 8389566565))) (node (node (lf 101165338640532) (lf 878307491728326696) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362543145) (lf 1117002670025932840) (lf 4362543145) (lf 4362543145)) (node (lf 8265145767599913156766) (lf 6493920523659648335884) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1139548161054703836) (lf 8560280130087163756576) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521357631641) (lf 123158390063200) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027620231119024) (lf 1008923976758198358) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616135) (lf 1071933684510752780) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244301) (lf 891809489148756016) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 1062971565098647632) (lf 2483200005)) (node (lf 1044936280432255142) (lf 1035937875659374616) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14966972615) (lf 1112516660839645198) (lf 14966972615) (lf 14966972615)) (node (lf 16040943791) (lf 1044913185855569934) (lf 16040943791) (lf 16040943791))) (node (node (lf 29138736029715) (lf 878300893584719896) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702701) (lf 9150611967044938924060) (lf 11879702701) (lf 11879702701)) (node (lf 16846135515) (lf 135805524607044) (lf 16846135515) (lf 16846135515)) (node (lf 1040503) (lf 6493992592248802672672) (lf 1040503) (lf 1040503))) (node (node (lf 237581) (lf 102266125246508) (lf 237581) (lf 237581)) (node (lf 12752216242) (lf 9298023798844391161900) (lf 12752216242) (lf 12752216242)) (node (lf 53332555800609) (lf 8191075021639542636556) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445881518900173848766) (lf 8560081973902582349860) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 303139) (lf 1116999922857476160) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1117002671636545600) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 9445732841830971326476) (lf 1908841) (lf 1908841)) (node (lf 3244315) (lf 1071953475720118320) (lf 3244315) (lf 3244315)))) (node (node (node (lf 204807) (lf 3490145) (lf 1071986461069115480) (lf 204807)) (node (lf 368653) (lf 9150296715071022415900) (lf 368653) (lf 368653)) (node (lf 51133264076869) (lf 806241101060374560) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248919729) (lf 8560009907512451268628) (lf 17248919729) (lf 17248919729))) (node (node (lf 117108525703317) (lf 102265051504668) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639445) (lf 1144016570537721886) (lf 3825639445) (lf 3825639445)) (node (lf 139103053766813) (lf 140749501890640) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410315284664) (lf 8191147090228696973344) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120957017759892) (lf 107214867382318) (lf 120957017759892) (lf 120957017759892)) (node (lf 1423205656265326620) (lf 9372062976718496792620) (lf 1423205656265326620) (lf 1423205656265326620)) (node (lf 140752589652128) (lf 792710504794947596) (lf 140752589652128) (lf 140752589652128)) (node (lf 17249067261) (lf 1044925280483409956) (lf 17249067261) (lf 17249067261))) (node (node (lf 88255274414894044227608580) (lf 963886881576763476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 876621) (lf 1035953272043389028) (lf 876621) (lf 876621)) (node (lf 15638241481) (lf 9445399576558056931342) (lf 15638241481) (lf 15638241481)) (node (lf 3260715) (lf 122052099571780) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 990900775847329862) (lf 548871)) (node (lf 6912598055) (lf 1144037463741677664) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 135799081828364) (lf 1925259) (lf 1925259)) (node (lf 68726792478821) (lf 8707601871202370748430) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 927837190347636870) (lf 3211631) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 129753983254668) (lf 8412499009715336232988) (lf 129753983254668) (lf 129753983254668)) (node (lf 122609976631495) (lf 90167940087844) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 891794094777991188) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 107214867251230) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 864793394311331880) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664186958) (lf 639588117464072204) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389501021) (lf 87966836457504) (lf 8389501021) (lf 8389501021))) (node (node (lf 1318945) (lf 1026927929504596020) (lf 1318945) (lf 1318945)) (node (lf 4362477601) (lf 123158725607520) (lf 4362477601) (lf 4362477601)) (node (lf 130307497681061) (lf 891789697939456012) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293443) (lf 9445795905419894161444) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3244363) (lf 120952453791824) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 837761899868520472) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 129757137707148) (lf 1153019920293822476) (lf 129757137707148) (lf 129757137707148)) (node (lf 16980484269) (lf 1044913185855406094) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604685) (lf 3506553) (lf 3288604685) (lf 3288604685)) (node (lf 8781505959783715618958) (lf 1135017067730141212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526426865689) (lf 108863664209988) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980582645) (lf 1153002877057892372) (lf 16980582645) (lf 16980582645))) (node (node (lf 155033153011730) (lf 963877533915988008) (lf 155033153011730) (lf 155033153011730)) (node (lf 8120639513) (lf 837768498280562732) (lf 8120639513) (lf 8120639513)) (node (lf 9371950412022486253726) (lf 8117234002149041668108) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634747998) (lf 8707863089876363362336) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 123705863954585) (lf 136351925231736) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027619828400288) (lf 1035951072080609376) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 108203214755541699262988326) (lf 1044912086343942156) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211535) (lf 8781541988576371720240) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3195229) (lf 1071984262045827152) (lf 11074117765)) (node (lf 1342130966160048162) (lf 7896161310237346398232) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14966972559) (lf 806234503185203220) (lf 14966972559) (lf 14966972559)) (node (lf 17114718383) (lf 8781641049076476379150) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 9372062967922403770396) (lf 106114751766697) (lf 106114751766697)) (node (lf 1810525) (lf 135802974240838) (lf 1810525) (lf 1810525)) (node (lf 2089207) (lf 738678305724858400) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521685) (lf 109962706640940) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362510381) (lf 1035937877001551916) (lf 4362510381) (lf 4362510381)) (node (lf 70925010280481) (lf 9445453618654073847820) (lf 70925010280481) (lf 70925010280481)) (node (lf 70927023841377) (lf 90165859614756) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15235063971) (lf 117661167542358) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 1008922878186094676) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 8781713105571002810380) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408159) (lf 8781641067768174051376) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1155211) (lf 3457381) (lf 8781650099156684619868) (lf 1155211)) (node (lf 59926672416805) (lf 6420223628153316507676) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632900) (lf 98417028759584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130857723297968) (lf 738671707312914452) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 6641530511650192507012) (lf 109964250284060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 1144024267119116318) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890863261) (lf 1112511168515915868) (lf 123709890863261) (lf 123709890863261)) (node (lf 8523849851) (lf 9445525687243228184608) (lf 8523849851) (lf 8523849851))) (node (node (lf 1302559) (lf 963877534318641198) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1026930677881012270) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 8117360102938608271372) (lf 15504007331) (lf 15504007331)) (node (lf 17249067233) (lf 990882084149723172) (lf 17249067233) (lf 17249067233))) (node (node (lf 99517413531813) (lf 1117009265149542484) (lf 99517413531813) (lf 99517413531813)) (node (lf 745539) (lf 1144040762612105318) (lf 745539) (lf 745539)) (node (lf 16712016073) (lf 7305631307199385174030) (lf 16712016073) (lf 16712016073)) (node (lf 3375413) (lf 140746078945348) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 9518817198302440767492) (lf 3227973) (lf 1071965570347958342) (lf 9518817198302440767492)) (node (lf 15503532199) (lf 1117018065000661092) (lf 15503532199) (lf 15503532199)) (node (lf 6241787981) (lf 135799081926668) (lf 6241787981) (lf 6241787981)) (node (lf 13429720636300764741676) (lf 792711605111881742) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2214715405) (lf 3309935) (lf 2214715405) (lf 2214715405)) (node (lf 7449485359) (lf 864793393506025500) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553951382) (lf 1071955128611618852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859763) (lf 999880487445495828) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 1026907585788018718) (lf 5972893717) (lf 5972893717)) (node (lf 1368215) (lf 1026922980896964648) (lf 1368215) (lf 1368215)) (node (lf 140202833862875) (lf 8117206980551277395980) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224719085) (lf 1062937480238071840) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53330676293663) (lf 1144021519816441908) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 138551888396412) (lf 106115691323553) (lf 106115691323553)) (node (lf 134706081079461) (lf 8707754992490189996044) (lf 134706081079461) (lf 134706081079461)) (node (lf 3547567) (lf 96762929381424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3178833) (lf 130849266401360) (lf 1089541)) (node (lf 101716705222821) (lf 7822194189957278826520) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449747535) (lf 806234502782550030) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 78071231807502) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 663585) (lf 3416479) (lf 663585) (lf 663585)) (node (lf 3288719405) (lf 9298113862040845713436) (lf 3288719405) (lf 3288719405)) (node (lf 6376104027) (lf 16576544836) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 8191345242015231868948) (lf 16980549861) (lf 16980549861))) (node (node (lf 155037179559954) (lf 1026927928699289640) (lf 155037179559954) (lf 155037179559954)) (node (lf 16711622837) (lf 954865387127341100) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329693) (lf 9445399575458545303564) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985951) (lf 8781713116566119088160) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123708011454621) (lf 139651064479870) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630403) (lf 1035953271103864932) (lf 1630403) (lf 1630403)) (node (lf 128108608413863) (lf 8191345237617185357836) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277077) (lf 999895880608383024) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122887) (lf 3211615) (lf 1153052355081388112) (lf 122887)) (node (lf 1417261) (lf 9150548914451132366872) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 135799618863124) (lf 5839167571) (lf 5839167571)) (node (lf 16040960233) (lf 8781713106670514438158) (lf 16040960233) (lf 16040960233))) (node (node (lf 83418980840614172431630340) (lf 1116999920173121560) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864788446912544936) (lf 7895981169550786134046) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725718556701) (lf 16576610384) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926621024345) (lf 8707601881097975398432) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 51129237020685) (lf 1008913530458210348) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389140525) (lf 9150539918246993887276) (lf 8389140525) (lf 8389140525)) (node (lf 106390194929469984315408416) (lf 738667310071709708) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 70927023611969) (lf 1062939679261229092) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 29140078370853) (lf 125357748936804) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 1144030867007455316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598295080) (lf 6051198666989325418510) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3309861) (lf 990900775847247940) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9887797121271134789636) (lf 3457383) (lf 9445795936206219739228) (lf 9887797121271134789636)) (node (lf 3020201997) (lf 8264898035527627112476) (lf 3020201997) (lf 3020201997)) (node (lf 121510330785941) (lf 1112511164489383968) (lf 121510330785941) (lf 121510330785941)) (node (lf 958563) (lf 8191093040436098662420) (lf 958563) (lf 958563))) (node (node (lf 7822230220957683957892) (lf 1008892087766876188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098979476296319140) (lf 8412490009113151242280) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811344076) (lf 1112516666208354398) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599003) (lf 990879885126303776) (lf 16980599003) (lf 16980599003))) (node (node (lf 6375596047) (lf 1035935128356700206) (lf 6375596047) (lf 6375596047)) (node (lf 8523341855) (lf 109963646500916) (lf 8523341855) (lf 8523341855)) (node (lf 55531981545509) (lf 8781442889593360089100) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304224751809) (lf 8191345250811324891172) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 99517413499013) (lf 1008923977362178134) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695949) (lf 9150548947436481200212) (lf 1695949) (lf 1695949)) (node (lf 9150634525732254580904) (lf 8191075022739054264334) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359031) (lf 999920069864292420) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 8191345269503022563398) (lf 1335429)) (node (lf 15503581351) (lf 1144039662764933220) (lf 15503581351) (lf 15503581351)) (node (lf 7315497029) (lf 1112510063635562508) (lf 7315497029) (lf 7315497029)) (node (lf 15906726117) (lf 8560081961807954444302) (lf 15906726117) (lf 15906726117))) (node (node (lf 401423) (lf 3391859) (lf 401423) (lf 401423)) (node (lf 105015240155279) (lf 1026922980091658268) (lf 105015240155279) (lf 105015240155279)) (node (lf 53332287348821) (lf 1112497971423395888) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389599349) (lf 891794095449096212) (lf 8389599349) (lf 8389599349))) (node (node (lf 101715631349909) (lf 878296496611885096) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543157) (lf 9298023796645367906344) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 8781289767206029213708) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131228) (lf 999887084515426336) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830169) (lf 116560715931732) (lf 6509830169) (lf 6509830169)) (node (lf 141300197695665) (lf 1035944475010842708) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099005867797004452) (lf 990868890010124300) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227913) (lf 1062946276330995760) (lf 3227913) (lf 3227913)))) (node (node (node (lf 565253) (lf 3293521) (lf 1062970465587003472) (lf 565253)) (node (lf 828759099802173604) (lf 109963646271512) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5302181903) (lf 98415820800014) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538450182222) (lf 1062927584633421838) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10134659219) (lf 3211649) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 9150593952646429409308) (lf 3288703017) (lf 3288703017)) (node (lf 745555) (lf 135804450734148) (lf 745555) (lf 745555)) (node (lf 16443547829) (lf 8781650059574266019860) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241394717) (lf 1135014319756378152) (lf 6241394717) (lf 6241394717)) (node (lf 12416524441) (lf 1135009372222488620) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329681) (lf 7305631306099873546252) (lf 70925010329681) (lf 70925010329681)) (node (lf 140203773386943) (lf 792723699739787300) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1008911880453079196) (lf 1008913531800387648) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11953868503918561476612) (lf 1135033562417823846) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266394278) (lf 9445723834631716569100) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490073) (lf 1153018270220681264) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3342687) (lf 1062971565098647640) (lf 11208351879)) (node (lf 7315267629) (lf 837756402578735132) (lf 7315267629) (lf 7315267629)) (node (lf 14430134419) (lf 1071955127537877012) (lf 14430134419) (lf 14430134419)) (node (lf 16040927409) (lf 720657309608706068) (lf 16040927409) (lf 16040927409))) (node (node (lf 99516071190675) (lf 756690508633669660) (lf 99516071190675) (lf 99516071190675)) (node (lf 1532083) (lf 963872585442574366) (lf 1532083) (lf 1532083)) (node (lf 105181121517887267174711324) (lf 127555362160720) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 113643491687329514818043960) (lf 7305703374689027883040) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121506840682645) (lf 1116999921515298860) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389042205) (lf 9371954890327439704108) (lf 8389042205) (lf 8389042205)) (node (lf 141302345474209) (lf 8560027917512914272268) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926620958785) (lf 8117459195324550135844) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88253503491431971867082756) (lf 138551888011388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15570903238) (lf 1144031966519083094) (lf 15570903238) (lf 15570903238)) (node (lf 15638257865) (lf 666610816082149390) (lf 15638257865) (lf 15638257865)) (node (lf 3522857) (lf 1071965570347876420) (lf 3522857) (lf 3522857)))) (node (node (node (lf 918828891447050372) (lf 3309929) (lf 9445795942803289505896) (lf 918828891447050372)) (node (lf 97318390243469) (lf 9297915703657241051164) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653364884) (lf 1112518861070893088) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111830139851395718072385586) (lf 7305703368091958116372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838675991) (lf 1116978478823964700) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 8412499016312405999656) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298154428528259072156) (lf 1071986465699643500) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816699) (lf 1071944679626932256) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014166282383) (lf 102266662117428) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 8265006135112823734324) (lf 17114341567) (lf 17114341567)) (node (lf 64328745918533) (lf 76971720081420) (lf 64328745918533) (lf 64328745918533)) (node (lf 17249018081) (lf 9445723847825856102436) (lf 17249018081) (lf 17249018081))) (node (node (lf 8412526040113757855906) (lf 1135024766928781398) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679499) (lf 98416223772692) (lf 1679499) (lf 1679499)) (node (lf 909419) (lf 9445453619753585475598) (lf 909419) (lf 909419)) (node (lf 3178813) (lf 1153042459476590660) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 1071986461069115460) (lf 286725)) (node (lf 1368103) (lf 1117015862219309152) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 806241099718197260) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 8117306060842591354894) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593105864873598982) (lf 3260781) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 129754184655012) (lf 7822194192156302082076) (lf 129754184655012) (lf 129754184655012)) (node (lf 52232775721031) (lf 891811143516471332) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 8707655917696434176020) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 878296495940796446) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 8264952085320225423400) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 5903597691702104670220) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492573) (lf 8707755003485306273824) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 999903581619609750) (lf 963877534721294388) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325167) (lf 1135012671696896064) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304034852) (lf 1071933684510654476) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195139) (lf 8781695104366632828964) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3342663) (lf 8781650087062056714310) (lf 1597575)) (node (lf 57727649128485) (lf 1144050657881211000) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906611405) (lf 1062947927746248716) (lf 15906611405) (lf 15906611405)) (node (lf 15906676941) (lf 78070694838286) (lf 15906676941) (lf 15906676941))) (node (node (lf 270349) (lf 3424633) (lf 270349) (lf 270349)) (node (lf 1071961176731410598) (lf 1008916278163537948) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 66526426882073) (lf 990890336124108848) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389566549) (lf 1044916484390387732) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165808427158) (lf 109964250382376) (lf 101165808427158) (lf 101165808427158)) (node (lf 4362543129) (lf 1135017068535447592) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161194654) (lf 666609715228344332) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1153060609204256988) (lf 8707854082677108604960) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 106113677910173) (lf 125356808953956) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231119008) (lf 1117010367815286870) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 61029808365639) (lf 1152998479011381260) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260685) (lf 8117459201921619902512) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 1071978764487606352) (lf 4630683653)) (node (lf 1044936280432255140) (lf 1117002668952191000) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 16040714439) (lf 1062947927880466446) (lf 16040714439) (lf 16040714439)) (node (lf 17114718439) (lf 1152999578523074574) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004497941) (lf 107214867202072) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 9298185919634883772444) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070931) (lf 130853897093188) (lf 14967070931) (lf 14967070931)) (node (lf 974951) (lf 738678304382681120) (lf 974951) (lf 974951))) (node (node (lf 6241361933) (lf 102266124656684) (lf 6241361933) (lf 6241361933)) (node (lf 137451705688242) (lf 9371810775139363586092) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010313297) (lf 8560009903114404757516) (lf 70925010313297) (lf 70925010313297)) (node (lf 9408965512754617893054) (lf 8707655926492527198244) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 319523) (lf 1135014321366990912) (lf 319523) (lf 319523)) (node (lf 12027736550504854511682) (lf 1135017070146060352) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500755045) (lf 8707908114877520871436) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277083) (lf 1153018270220746800) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2751668231) (lf 3514795) (lf 1153051255569743960) (lf 2751668231)) (node (lf 892973) (lf 9297870667660967264284) (lf 892973) (lf 892973)) (node (lf 51133264076821) (lf 1112485875721568288) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248886961) (lf 8707583860102396117012) (lf 17248886961) (lf 17248886961))) (node (node (lf 99516071190661) (lf 102265050914844) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557072917) (lf 954873082769211422) (lf 3557072917) (lf 3557072917)) (node (lf 139103322218709) (lf 135804584968280) (lf 139103322218709) (lf 139103322218709)) (node (lf 1121531563521933496) (lf 8560081971703559094304) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120957017759884) (lf 878307492130979886) (lf 120957017759884) (lf 120957017759884)) (node (lf 11658900736126092673052) (lf 9372080991117006307372) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 6913040483) (lf 7305703363693911605260) (lf 6913040483) (lf 6913040483)) (node (lf 141304359002337) (lf 1062939679261327396) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517145063587) (lf 1008922877850550356) (lf 99517145063587) (lf 99517145063587)) (node (lf 647235) (lf 1117018065336205412) (lf 647235) (lf 647235)) (node (lf 15638241449) (lf 6051252710184853962766) (lf 15638241449) (lf 15638241449)) (node (lf 3309867) (lf 127550328799300) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 999907975236288582) (lf 286739)) (node (lf 11342766243) (lf 1035953267949748324) (lf 11342766243) (lf 11342766243)) (node (lf 8634058124478226382986) (lf 891811141905858572) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68726792429613) (lf 8781388847497343172622) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 927837191354310794) (lf 3244399) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1062946280693858444) (lf 9150368772665060474908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 118211661586583) (lf 990890335318802468) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 81369229721620) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 878307491057238046) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 109963646402600) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 7305550241306580729868) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224768237) (lf 990879885126402080) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 35736342749209) (lf 1035935128759353396) (lf 35736342749209) (lf 35736342749209)) (node (lf 8657575985) (lf 125357748863076) (lf 8657575985) (lf 8657575985)) (node (lf 134706081112293) (lf 8117459182130410602508) (lf 134706081112293) (lf 134706081112293)) (node (lf 3318163) (lf 9445804912619148918820) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3260747) (lf 122052099637328) (lf 1597587)) (node (lf 97318121824421) (lf 900812294651707416) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 1153057303689166860) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 1062927584633323534) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088333) (lf 3539321) (lf 5436088333) (lf 5436088333)) (node (lf 1071961176664227982) (lf 1144024266984898588) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526963769369) (lf 135802974158916) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114405) (lf 1062930883168370708) (lf 16712114405) (lf 16712114405))) (node (node (lf 1270064574955225106) (lf 1008898684836642856) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 12953526453) (lf 8264952087519248678956) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 8191020978444014092300) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 8781650066171335786528) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123708011454623) (lf 136352529596536) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 1117015865373425760) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 1062926485121859596) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178773) (lf 9445624775231123537968) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3277149) (lf 1153049056546455632) (lf 11074183301)) (node (lf 163834346455084) (lf 8265096191712208519192) (lf 163834346455084) (lf 163834346455084)) (node (lf 16040714383) (lf 806241100255068180) (lf 16040714383) (lf 16040714383)) (node (lf 131407411994799) (lf 9445723835731228196878) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83417800140907063963435012) (lf 963877532842246168) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686313) (lf 9372080982320913285148) (lf 11879686313) (lf 11879686313)) (node (lf 53332555817045) (lf 1112516664597741638) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023655) (lf 8117306070738196004896) (lf 2023655) (lf 2023655))) (node (node (lf 2214830093) (lf 109964250415148) (lf 2214830093) (lf 2214830093)) (node (lf 4362510365) (lf 1117002670294368300) (lf 4362510365) (lf 4362510365)) (node (lf 106390194929471084095537232) (lf 6493992581253686394892) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023841345) (lf 990882084149559332) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1017911383462019235) (lf 123158724870211) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127007083520135) (lf 1026937276695609428) (lf 127007083520135) (lf 127007083520135)) (node (lf 1621361843598311524) (lf 9445795892225754628108) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211553) (lf 8707863098672456384560) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1171595) (lf 3539301) (lf 9445732885811436437596) (lf 1171595)) (node (lf 3288702989) (lf 837761900136955932) (lf 3288702989) (lf 3288702989)) (node (lf 102762089264516544363790356) (lf 135800424103968) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753462198448) (lf 738671708118220820) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 7822122132367603810436) (lf 954848892238331932) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 6420241649148895789096) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103322218653) (lf 1062970470351863900) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833435) (lf 891800691847757856) (lf 8523833435) (lf 8523833435))) (node (node (lf 2214846487) (lf 1008913530592428078) (lf 2214846487) (lf 2214846487)) (node (lf 8523358271) (lf 1117002670428586030) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 8191147079233580695564) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249067201) (lf 999889283538681892) (lf 17249067201) (lf 17249067201))) (node (node (lf 95119098552453) (lf 1117009268907638868) (lf 95119098552453) (lf 95119098552453)) (node (lf 876611) (lf 1144050658216755320) (lf 876611) (lf 876611)) (node (lf 16712016041) (lf 720654011073822734) (lf 16712016041) (lf 16712016041)) (node (lf 3391797) (lf 120952453791812) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1153030364848586822) (lf 1106053)) (node (lf 11745419427) (lf 1135032459752079460) (lf 11745419427) (lf 11745419427)) (node (lf 7315529805) (lf 98415686647820) (lf 7315529805) (lf 7315529805)) (node (lf 13429788191944845393964) (lf 792711605648752654) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 3288457229) (lf 3342703) (lf 3288457229) (lf 3288457229)) (node (lf 7449600047) (lf 109963646304284) (lf 7449600047) (lf 7449600047)) (node (lf 1108003719927611542) (lf 1153019921904435236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1728691) (lf 1062930883168206868) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 1035935127282958366) (lf 5972959257) (lf 5972959257)) (node (lf 2023591) (lf 1116994973444538408) (lf 2023591) (lf 2023591)) (node (lf 140202833862871) (lf 8190993956846249820172) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719069) (lf 1071944679627030560) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362346525) (lf 105565599653952) (lf 4362346525) (lf 4362346525)) (node (lf 141300197744817) (lf 139651400024190) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008067021611234) (lf 8781541968785162420236) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3383707) (lf 990888681219326000) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106501) (lf 3211601) (lf 140746079010896) (lf 106501)) (node (lf 128104984289445) (lf 9150359763266782461976) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465167) (lf 792711603165724686) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 990869989521752078) (lf 1957999) (lf 1957999))) (node (node (lf 663601) (lf 3359103) (lf 663601) (lf 663601)) (node (lf 35737416622121) (lf 8265105201110486532124) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869907) (lf 12013207620) (lf 6241869907) (lf 6241869907)) (node (lf 16980549845) (lf 8707854076080038838292) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 1035935127954047016) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 1008908582655885356) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051105) (lf 6051252709085342334988) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887647) (lf 9445795903220870905888) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123708011454617) (lf 109964250579008) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 1117018064396681316) (lf 1728707) (lf 1728707)) (node (lf 131407143526599) (lf 8560280119092047478796) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293461) (lf 1044931877553176624) (lf 3293461) (lf 3293461)))) (node (node (node (lf 581639) (lf 3277151) (lf 999920069864292440) (lf 581639)) (node (lf 3288703013) (lf 9150593950447406153752) (lf 3288703013) (lf 3288703013)) (node (lf 14430150867) (lf 990890334245060628) (lf 14430150867) (lf 14430150867)) (node (lf 17248936173) (lf 6051252713483388846100) (lf 17248936173) (lf 17248936173))) (node (node (lf 83418980840616371454885892) (lf 1135014318682636312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 105181121531399715726983244) (lf 120958292295760) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 113643749955258445950943320) (lf 8781388857392947822624) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6241361941) (lf 1026915282369413164) (lf 6241361941) (lf 6241361941)) (node (lf 8389140509) (lf 8265105209906579554348) (lf 8389140509) (lf 8389140509)) (node (lf 141302345490653) (lf 738667310608580620) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 1071946878650187812) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528357437477) (lf 126457260564582) (lf 55528357437477) (lf 55528357437477)) (node (lf 15570903238) (lf 1008923977697722454) (lf 15570903238) (lf 15570903238)) (node (lf 15638257893) (lf 6493920524759159963662) (lf 15638257893) (lf 15638257893)) (node (lf 3326245) (lf 999907975236206660) (lf 3326245) (lf 3326245)))) (node (node (node (lf 95118293049477) (lf 3539303) (lf 8707908159957497610334) (lf 95118293049477)) (node (lf 7315234853) (lf 8412471988117571960860) (lf 7315234853) (lf 7315234853)) (node (lf 134705007206549) (lf 1062937480237834272) (lf 134705007206549) (lf 134705007206549)) (node (lf 958547) (lf 8560027921910960783380) (lf 958547) (lf 958547))) (node (node (lf 7822230220957885309060) (lf 1008913529384468508) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098979476296319124) (lf 8486276985408123666472) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8265136760400524181660) (lf 1062971569863491678) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980598971) (lf 999887084515262496) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614550765582) (lf 1116999921649516590) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953575611) (lf 954865387664212020) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971973) (lf 9445525676248111906828) (lf 59930430971973) (lf 59930430971973)) (node (lf 17249050849) (lf 8560280132286187012132) (lf 17249050849) (lf 17249050849))) (node (node (lf 125906229502117) (lf 1026938372113596502) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679555) (lf 9150593983432754987092) (lf 1679555) (lf 1679555)) (node (lf 1925227) (lf 8560009904213916385294) (lf 1925227) (lf 1925227)) (node (lf 3408183) (lf 1044956066809086020) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 8560280150977884684358) (lf 1597573)) (node (lf 15503515783) (lf 1117019164512288870) (lf 15503515783) (lf 15503515783)) (node (lf 5167947789) (lf 999897532962947084) (lf 5167947789) (lf 5167947789)) (node (lf 16980484331) (lf 8707655914397899292686) (lf 16980484331) (lf 16980484331))) (node (node (lf 663567) (lf 3506547) (lf 663567) (lf 663567)) (node (lf 131403519221903) (lf 1116994972639232028) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526426882133) (lf 98418102501424) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131109) (lf 8781541973183208931348) (lf 8121131109) (lf 8121131109))) (node (node (lf 828750302635278484) (lf 878297596123529256) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825639465) (lf 954873083440300072) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612375) (lf 9445372553860781031436) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609606975724) (lf 1062937480238137376) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 53330676293657) (lf 116561320296532) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695649) (lf 1117009268303659092) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008066820260004) (lf 999876089399083020) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326217) (lf 1071953475719954480) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1071977664975962192) (lf 1409392645)) (node (lf 8560118009301034123428) (lf 954873082366558232) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449862223) (lf 135799216144398) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 1071934784022380558) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161191059) (lf 3309953) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 9298167905236374257692) (lf 4362477613) (lf 4362477613)) (node (lf 1007707) (lf 122057803939908) (lf 1007707) (lf 1007707)) (node (lf 16443416757) (lf 8781695095570539806740) (lf 16443416757) (lf 16443416757))) (node (node (lf 1946329101) (lf 1144021519011135528) (lf 1946329101) (lf 1946329101)) (node (lf 16711622825) (lf 900825490133614636) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 720652911562194956) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106334) (lf 792723700276658212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1008911880453079192) (lf 1026926277485690944) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953940561512599404548) (lf 1135043458022473848) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076843046387410583718) (lf 8560289126291302236172) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522841) (lf 990888681219489840) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 1153043558988234840) (lf 13355835527)) (node (lf 368677) (lf 7895918118056491204636) (lf 368677) (lf 368677)) (node (lf 8043744303020015894674) (lf 738678303241830432) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248936113) (lf 720657310145576980) (lf 17248936113) (lf 17248936113))) (node (node (lf 117108525670547) (lf 878296495806578716) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 1008908581716361246) (lf 1466531) (lf 1466531)) (node (lf 105181121531399715324264476) (lf 129754385449040) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 113643749955258445145505848) (lf 792721500716531744) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506840682637) (lf 1135014320024813612) (lf 121506840682637) (lf 121506840682637)) (node (lf 8388976669) (lf 8486529189186280128556) (lf 8388976669) (lf 8388976669)) (node (lf 140752589668572) (lf 8707601870102859120652) (lf 140752589668572) (lf 140752589668572)) (node (lf 14167680482238421467232) (lf 90165859713060) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 88255274378863047984037892) (lf 138551888470140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1900745) (lf 1117015866312949856) (lf 1900745) (lf 1900745)) (node (lf 15638257833) (lf 8117234003248553295886) (lf 15638257833) (lf 15638257833)) (node (lf 3162411) (lf 1153030364848504900) (lf 3162411) (lf 3162411)))) (node (node (node (lf 918828892453707914) (lf 3342697) (lf 9445804952201567518828) (lf 918828892453707914)) (node (lf 130304007577765) (lf 6420241642551826022428) (lf 130304007577765) (lf 130304007577765)) (node (lf 134154714497172) (lf 1071955128343183392) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023669) (lf 792714903646765076) (lf 2023669) (lf 2023669))) (node (node (lf 5838725143) (lf 1116999920441557020) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 8486285992607378423848) (lf 1515699) (lf 1515699)) (node (lf 9298167940976408625308) (lf 1112519965682810988) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846250171) (lf 1153009474127560736) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606352326799) (lf 107214867431476) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 1144024268595511348) (lf 12819325103) (lf 12819325103)) (node (lf 59930162274341) (lf 990868890010025996) (lf 59930162274341) (lf 59930162274341)) (node (lf 17249018049) (lf 8707863092075386617892) (lf 17249018049) (lf 17249018049))) (node (node (lf 8412490009117514285188) (lf 1144031966183538774) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 806222408020246540) (lf 1695939) (lf 1695939)) (node (lf 16040960235) (lf 6493992582353198022670) (lf 16040960235) (lf 16040960235)) (node (lf 3244349) (lf 1062971565098647620) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 1153051255569743940) (lf 155655)) (node (lf 3154452519) (lf 1117015865977405536) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 1112485874379390988) (lf 1925339) (lf 1925339)) (node (lf 1126030764565946594) (lf 8191093037137563779086) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 783713206178758790) (lf 3309933) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062946280693858444) (lf 9297933718055750565916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641470535) (lf 90165322604580) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056439) (lf 8781442893991406600212) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 878297595452440606) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 9150395800859894513704) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 6051171644292049518604) (lf 69825498701855) (lf 69825498701855)) (node (lf 8658067565) (lf 8781541979780278698016) (lf 8658067565) (lf 8658067565))) (node (node (lf 8191210140627843072142) (lf 1008913530995081268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 116561655840852) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132963) (lf 1152998479011282956) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227907) (lf 9445777891021384646692) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3162443) (lf 9445777909713082318918) (lf 1335435)) (node (lf 7046766629) (lf 1144052856904466556) (lf 7046766629) (lf 7046766629)) (node (lf 14832738445) (lf 1112518859728715788) (lf 14832738445) (lf 14832738445)) (node (lf 15906676909) (lf 78071231709198) (lf 15906676909) (lf 15906676909))) (node (node (lf 401421) (lf 3449251) (lf 401421) (lf 401421)) (node (lf 1071953480082833550) (lf 1035937875927810076) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 66526963769429) (lf 1112510066051481648) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852564565) (lf 1062930883168305172) (lf 7852564565) (lf 7852564565))) (node (node (lf 101165808427156) (lf 954855489308098600) (lf 101165808427156) (lf 101165808427156)) (node (lf 8120705081) (lf 1144024267790204968) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161129118) (lf 7305577262904345001996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 8781641058972081029152) (lf 2089087) (lf 2089087))) (node (node (lf 123705863954589) (lf 125357413318756) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231053472) (lf 1144031965579558998) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 61029808136231) (lf 990868890010189836) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293453) (lf 8191246178216592326704) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3211609) (lf 1153043558988234832) (lf 4630814725)) (node (lf 7181017123) (lf 1135017067461705752) (lf 7181017123) (lf 7181017123)) (node (lf 13893165199) (lf 1071955127135223822) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 8560280120191559106574) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 878307490654584856) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702697) (lf 9150620974244193681436) (lf 11879702697) (lf 11879702697)) (node (lf 16846151899) (lf 140749501890628) (lf 16846151899) (lf 16846151899)) (node (lf 974935) (lf 7305649331493499338784) (lf 974935) (lf 974935))) (node (node (lf 761885) (lf 107214867365932) (lf 761885) (lf 761885)) (node (lf 137451705688242) (lf 1008916279237279788) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010313249) (lf 8707583855704349605900) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105473) (lf 891802890871013412) (lf 2105473) (lf 2105473))) (node (node (lf 811043) (lf 1144021520621748288) (lf 811043) (lf 811043)) (node (lf 12027664488512300269574) (lf 1144024269400817728) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273498665) (lf 8781695091172493295628) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293467) (lf 8191345257408394657840) (lf 3293467) (lf 3293467)))) (node (node (node (lf 335897) (lf 3375461) (lf 8560289170271767347292) (lf 335897)) (node (lf 7315234829) (lf 9371657643955939688476) (lf 7315234829) (lf 7315234829)) (node (lf 48933972254741) (lf 98417028661280) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753462198504) (lf 8781370836397368541204) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 117110136316053) (lf 107214867234844) (lf 117110136316053) (lf 117110136316053)) (node (lf 7852171285) (lf 1026930676807270430) (lf 7852171285) (lf 7852171285)) (node (lf 123709890928797) (lf 135805256138840) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315186360) (lf 8707655924293503942688) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120956816359564) (lf 109964250431534) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564735) (lf 1008908582790103086) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 792710505600253964) (lf 15504023779) (lf 15504023779)) (node (lf 17249067257) (lf 1071946878650286116) (lf 17249067257) (lf 17249067257))) (node (node (lf 99517413499043) (lf 1026937272601968724) (lf 99517413499043) (lf 99517413499043)) (node (lf 745551) (lf 1144039663100477540) (lf 745551) (lf 745551)) (node (lf 136904835899593) (lf 6493974567954688507918) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326251) (lf 129749620490308) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 1044943972181082182) (lf 548883)) (node (lf 11745435815) (lf 1035953271707844708) (lf 11745435815) (lf 11745435815)) (node (lf 1679437) (lf 1112497969007476748) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 792711604306575374) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7600842271574514024582) (lf 3260783) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1433647) (lf 9297942725255005323292) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 999897534573559844) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 81369766592532) (lf 2056371) (lf 2056371))) (node (node (lf 2214797333) (lf 109964250300446) (lf 2214797333) (lf 2214797333)) (node (lf 1564823) (lf 954865386858905640) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664121374) (lf 639588118269378572) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768221) (lf 999887084515360800) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 4362346527) (lf 1116999922052169780) (lf 4362346527) (lf 4362346527)) (node (lf 8657575969) (lf 126457260490854) (lf 8657575969) (lf 8657575969)) (node (lf 130307766132901) (lf 8191246158425383026700) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326211) (lf 891809487940780080) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597603) (lf 3293515) (lf 127550328864848) (lf 1597603)) (node (lf 128104447402149) (lf 6641602569237720039448) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 806232303759261710) (lf 5436465223) (lf 5436465223)) (node (lf 139104127590573) (lf 1071934784022282254) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5436219405) (lf 3187075) (lf 5436219405) (lf 5436219405)) (node (lf 1450033) (lf 8412670146501176623132) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438565912) (lf 5369266227) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16712114389) (lf 1071938082557329428) (lf 16712114389) (lf 16712114389))) (node (node (lf 155037179559964) (lf 1008913530189774888) (lf 155037179559964) (lf 155037179559964)) (node (lf 12416622761) (lf 864793394579767340) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051161) (lf 8559955859918876213260) (lf 53332690051161) (lf 53332690051161)) (node (lf 115457138711704186634616894) (lf 8707908125872637149216) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 106113677893785) (lf 138550948487292) (lf 106113677893785) (lf 106113677893785)) (node (lf 565315) (lf 1135030263882940512) (lf 565315) (lf 565315)) (node (lf 131407277777095) (lf 1071933684510818316) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195157) (lf 96762929479728) (lf 3195157) (lf 3195157)))) (node (node (node (lf 90169886736517) (lf 3342685) (lf 1071986461069115472) (lf 90169886736517)) (node (lf 163834346438690) (lf 9150539907251877609496) (lf 163834346438690) (lf 163834346438690)) (node (lf 6510223439) (lf 98416223354900) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485231) (lf 8707863079980758712334) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980732527781374738436) (lf 1008913529116033048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460909) (lf 6641584558137745408030) (lf 12953460909) (lf 12953460909)) (node (lf 68725987057749) (lf 1062958375723958342) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023639) (lf 8191093047033168429088) (lf 2023639) (lf 2023639))) (node (node (lf 6241394717) (lf 954870334929666092) (lf 6241394717) (lf 6241394717)) (node (lf 8389140533) (lf 1135017068803883052) (lf 8389140533) (lf 8389140533)) (node (lf 106390194929471084095537184) (lf 738667309266403340) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70927023808609) (lf 999889283538518052) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1351717) (lf 123158725681248) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 1035944475950366804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621353597059760168) (lf 9445804899425009385484) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3178789) (lf 8781650074967428808752) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155085) (lf 3359079) (lf 8707908158857985982556) (lf 1155085)) (node (lf 7315267629) (lf 900812294920142876) (lf 7315267629) (lf 7315267629)) (node (lf 102762974726248130400632852) (lf 135800424169504) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753462165680) (lf 738671708655091732) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 7822230220957885309074) (lf 954870333855924252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 837764099965550632) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103053717661) (lf 1112518865097424988) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 87966299488288) (lf 17114833147) (lf 17114833147))) (node (node (lf 4228128799) (lf 1026916381881040942) (lf 4228128799) (lf 4228128799)) (node (lf 4228243487) (lf 1144024268192858158) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 8560081960708442816524) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 1062939679261392932) (lf 17249050873) (lf 17249050873))) (node (node (lf 125905692598437) (lf 1135023667417153620) (lf 125905692598437) (lf 125905692598437)) (node (lf 876635) (lf 1144052857240010876) (lf 876635) (lf 876635)) (node (lf 15638012073) (lf 720654011610693646) (lf 15638012073) (lf 15638012073)) (node (lf 3424565) (lf 129749620555844) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 990900775847395398) (lf 1138821)) (node (lf 15503515811) (lf 1135032463510175844) (lf 15503515811) (lf 15503515811)) (node (lf 5436448781) (lf 135799081992204) (lf 5436448781) (lf 5436448781)) (node (lf 110016824868412175078228012) (lf 8117360104038119899150) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5435940877) (lf 3482023) (lf 5435940877) (lf 5435940877)) (node (lf 7449468943) (lf 954865386053599260) (lf 7449468943) (lf 7449468943)) (node (lf 1108007568553853078) (lf 98418102403120) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056518695862450) (lf 1071938082557165588) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84628054252200188107210772) (lf 1135014319085289502) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9076653869361316282518) (lf 1135009371954053160) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 8559928838321111941132) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224653533) (lf 1153009474127659040) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509830173) (lf 107215270133824) (lf 6509830173) (lf 6509830173)) (node (lf 141300197744801) (lf 1008922877246570580) (lf 141300197744801) (lf 141300197744801)) (node (lf 9003074085041039229092) (lf 9445624755439914237964) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178761) (lf 999895880608284720) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3244369) (lf 999920069864292432) (lf 172037)) (node (lf 128105521160357) (lf 900818891721572376) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989319) (lf 806241099852414990) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 999877188910710798) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219425) (lf 3383707) (lf 5436219425) (lf 5436219425)) (node (lf 3288719401) (lf 9371909845535072895004) (lf 3288719401) (lf 3288719401)) (node (lf 761947) (lf 16576610372) (lf 761947) (lf 761947)) (node (lf 16980549813) (lf 8781641052375011262484) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214830101) (lf 1116985075893731368) (lf 2214830101) (lf 2214830101)) (node (lf 12953526425) (lf 1026922981165400108) (lf 12953526425) (lf 12953526425)) (node (lf 53332690018385) (lf 6493974566855176880140) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304358756543) (lf 792723698934480932) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 864779649745649816) (lf 954870336271843392) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1859779) (lf 1135032462906196068) (lf 1859779) (lf 1859779)) (node (lf 131407143526567) (lf 8707854071681992327180) (lf 131407143526567) (lf 131407143526567)) (node (lf 3326229) (lf 1062946276331094064) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764852231) (lf 3293535) (lf 1062970465587003480) (lf 4764852231)) (node (lf 401453) (lf 6198817663272125448220) (lf 401453) (lf 401453)) (node (lf 14295916691) (lf 1062947928283119636) (lf 14295916691) (lf 14295916691)) (node (lf 16040960177) (lf 6493974571253223391252) (lf 16040960177) (lf 16040960177))) (node (node (lf 83418980840616371656237060) (lf 1144021517937393688) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 434227) (lf 9371720695450234617886) (lf 434227) (lf 434227)) (node (lf 105180088500219139439820828) (lf 135804450734160) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 113643749955258445950943288) (lf 9445471644047699640352) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6241361933) (lf 1026927928967725100) (lf 6241361933) (lf 6241361933)) (node (lf 3557138461) (lf 9371909854331165917228) (lf 3557138461) (lf 3557138461)) (node (lf 123710025212065) (lf 8117306059743079727116) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590849) (lf 1153011673150816292) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528894308389) (lf 136352864755832) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646790) (lf 1035945575461994582) (lf 1646790) (lf 1646790)) (node (lf 128108608659657) (lf 666610814739972110) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424553) (lf 1044943972181000260) (lf 3424553) (lf 3424553)))) (node (node (node (lf 774704907278172292) (lf 3178857) (lf 8781713150650979549278) (lf 774704907278172292)) (node (lf 59926403915789) (lf 8486258964412544385052) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184283858) (lf 1062947929088426016) (lf 134155184283858) (lf 134155184283858)) (node (lf 958515) (lf 8781388850795878055956) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 1026906486276390940) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 7084333443002902364200) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9298167940976811344028) (lf 1071984266676387944) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816747) (lf 1044923081460056096) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357582479) (lf 1135014320159031342) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575599) (lf 1008908583192756276) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 891789696731480076) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249050817) (lf 8707854084876131860516) (lf 17249050817) (lf 17249050817))) (node (node (lf 125906229436549) (lf 1117010364661170262) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794253) (lf 9298185950421209350228) (lf 1794253) (lf 1794253)) (node (lf 7449976939) (lf 8707583856803861233678) (lf 7449976939) (lf 7449976939)) (node (lf 3473719) (lf 1062970465587003460) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 8707854103567829532742) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1135033563021803622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315628109) (lf 1112511163147206668) (lf 7315628109) (lf 7315628109)) (node (lf 15906726061) (lf 8781442890692871716878) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288604687) (lf 3252619) (lf 3288604687) (lf 3288604687)) (node (lf 131403384938639) (lf 1135009371148746780) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106603545) (lf 135801497845808) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121131093) (lf 81369766690836) (lf 8121131093) (lf 8121131093))) (node (node (lf 87971199107220) (lf 878300894658461736) (lf 87971199107220) (lf 87971199107220)) (node (lf 3825639449) (lf 1026930677478359080) (lf 3825639449) (lf 3825639449)) (node (lf 122610245099679) (lf 5903624713299868942348) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153060609606975708) (lf 1153009474127724576) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6510092321) (lf 117660831924310) (lf 6510092321) (lf 6510092321)) (node (lf 141300197630113) (lf 1135023666813173844) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008067021611172) (lf 1044912086343876620) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178765) (lf 1153018270220582960) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 1153042459476590672) (lf 2483134469)) (node (lf 1044931881915957412) (lf 963880281621315608) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6375989263) (lf 1112510063769780238) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538449985582) (lf 1152999578523009038) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 945853788350218387) (lf 878287699444989976) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362477609) (lf 9371954881531346681884) (lf 4362477609) (lf 4362477609)) (node (lf 14967087323) (lf 127555362160708) (lf 14967087323) (lf 14967087323)) (node (lf 9298276040562678857908) (lf 8781713109969049321492) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 237589) (lf 878297596391964716) (lf 237589) (lf 237589)) (node (lf 16711622809) (lf 8265006130714777223212) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800657) (lf 720652912099065868) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445881521099734106302) (lf 8117360116132747804708) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1008911880453062808) (lf 1026927930309902400) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11953940565910645915652) (lf 1144050657277231224) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 8707863078881247084556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162395) (lf 999895880608448560) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 1062977062656868440) (lf 13355901063)) (node (lf 3020201997) (lf 8264852999531353325596) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 806234503990509600) (lf 1744981) (lf 1744981)) (node (lf 17248919785) (lf 8117288049742616723476) (lf 17248919785) (lf 17248919785))) (node (node (lf 86321931657349) (lf 810733699330375708) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466515) (lf 1116994972773449758) (lf 1466515) (lf 1466515)) (node (lf 123709890978005) (lf 135805524607056) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315284712) (lf 792721501253402656) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572181645) (lf 1144021519279570988) (lf 121506572181645) (lf 121506572181645)) (node (lf 1423172670111186972) (lf 9150611975841031946284) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1153045214564941984) (lf 8781388846397831544844) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 14167680482238421270592) (lf 990882084149657636) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 88255274414891845003001860) (lf 139651399639166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 647245) (lf 1135030264822464608) (lf 647245) (lf 647245)) (node (lf 136904835915977) (lf 8707529813608332689422) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195179) (lf 5906235460) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7527046286980775231620) (lf 3178861) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 837764099160244252) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 806241101328810020) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056437) (lf 792714904183635988) (lf 2056437) (lf 2056437))) (node (node (lf 10268893331) (lf 1135014318951071772) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 9150368779262130241576) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1153057310131617900) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 891800692518862880) (lf 16846119099) (lf 16846119099))) (node (node (lf 122608365609119) (lf 878307492533633076) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 9298167918430513791028) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280612) (lf 999876089398984716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17248821441) (lf 8781650068370359042084) (lf 17248821441) (lf 17248821441))) (node (node (lf 8412526037914533249156) (lf 1026943869671735392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 806232303625043980) (lf 1794255) (lf 1794255)) (node (lf 15906726115) (lf 738668408778031118) (lf 15906726115) (lf 15906726115)) (node (lf 3277117) (lf 1071978764487606340) (lf 3277117) (lf 3277117)))))))
set_option maxRecDepth 524288 in
private def p34111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464605a91912377026c71851b982b613d28dbcd89012a38c28b7c55922dd1cee39d8526a36b138c206519d8dea0d128cdc3b70d2d46468d480b5233a02d48c8919b016a10b4036808d051e46441f483df236240428d9d1a506c61f7445787faa33705ac8cd51b18c2a21fc45787dd234946be29984d8a35b02c477f51ab87ce0f7c43f8887115e21643df87a7025a000c03951a9816a469e0538d88a34b0fa412651a3870a0a928d0d0b910fd467e05880a71a7546760368147027e402c8658e9aa27f0f9c89f519b87d20f9c1ef90112333185443f88af0f7e04ba8cbc11b062e1a5424a519580fa464e0258284a32309bc808518f91221ffa8c6c26f04da364a3d4c8050f51462e0578d8ea3131cd425f842702be155427a91890a41212e458884aa31311cc24a518780da45e400a8088a30b221485784d8a30712fc2935181897e1cd42aa8526a2ff155c213815d097e149c27a84f90e7245f635a871ca2f7053c26c5179884e01b48bbc15d00f145d61378614a2e71b3c3658520a2e30c2434985ba90f700ec2bc822710f60ef23e2c8910f8945be39a8526873b0e5c1ce8316a2db0fd41fd916b85be0b740185169a12618528b3cdb30a7e36a28b2c17d0a4541b68b291670a6e14fc8365167a2ca40fc2979046a2cb14e42a48541206d458e0bb817b062d4586104907ea2bf108c01e80732126184a294c859110d149629483ff0a4945760848492a2071b2c1c091028e831b2c3a0515b8dea1c728acc33d0485455e16c80e106620bd21a1c2db0685455669b81451dc1454e346867f08f9062618182ff031145462ab84f8906320c41f8514f902220d21a1c37f068545360a18d6a8dc71b24371512f80da44ba2f8c6c90be1452e1bd83a28f37227c3cd51498d9217ac86446e78d921b9a4a1c8e306ba250a8a3c8b11101428636490a0a28b0cfc85048b7900e22d645b88b4a28712e40b9812ca28306cc1d3513f817204b2408c8b11021295609690950f3d17c62f88a54a27b042c89dc4550929229e3d4880510311fbe45387eea273360489bce2b012e3f9289ac5dd042544ce19782428427084c2de512f86ee44ba898c30f0239161e2c38696a1ff1b2419e90fea25f083c16282a28bd31b242f486e0a25b1b2487f512b8d66188c38d42ad870a192c10782aca2531b2419e86ab0bda1b82885c6b32215449e19a837b05a20e8a892c0e709e9446e360869f0eca1b6c420d11b10811fc61c0908a8f271e4c3f851238d961bbc39e483d916620f2890cd9b223f0274689511d85b20cb435b82f4a23722dc45047d9912e1f62845c2db211544663158720a22f2024452c8a7114944563c888aa85ef0b6417b510585b64412889c6ef0e3944463ec88971151443e3158288a21b18ac38e510b8c461c723f6c7ed1145442635986230b2a1a2c38d51078d6e1c7a405c793101544161ba834290e7225c43948998d921ac419986e08f2b1e5444c867a8fdb22cc3f651038df61d023ebc809114e1f5a437c8b710dd440610d86470b7d43fe35586e0a1fb1a3c18b50fb982243e60488c3a8f7701b403590d68f231e443dd50f785b61b2c37d869685e70b6417950f380d643cc87ac25f04c235c2879c06b21e33d141338d4ca1af435c048809d0136359a2cfc59f012202746a950ef916e2102154c6ef0e7d0a9e153830d055143b61dd90eba1ce033a51aca35094e28ca874c1c9043d002e00580070002119c17283bb01a6439e40a87b391221eca392c45508f90bc616c82f08e431c9433f8720a1cb0b6c37a8348a1c71b3c08284550925438616d834294a31ad43914937926e02940598d0e926f3414496c0a91bd9249e4968937094e249a3f9c36907220bec3f988068b3f341c0548e008b331b2452843ab8d9a085c2b585ba824f1664340859e823f049c181811e874f0eac17f83a6a1bf1ae42ca50dd8676090a86dc125024643660ac839b80d6012403c439587360e5418b487b902e173c3c6c78d10f5435e86b80b50152342286bce13014e343a86ac06b050210a4025807aa1a7220c868c89f1025433e19a8243219b0c341d150cb884e01240af8078a1930ce437350c7902222c442343d187660f42862c6c914ab0cf43734481866a0cec0de447988f21a0c2404a538cfe1a3423b4a4f84f601ea122c2130b7d08fe11f8301048929365268a4f14a6126c52a50c381ce11f2860c33f0dcd294619f86e4949b292c528849d1499292e25084a7149542fe036808aa17b086c2b385baa1771ab436f50b9915e1f7285bc3af083615d401d83bca16b106c2ba8612a1670cb41d250b18f4a42be448884ca15b0ebc20d857d008e0ef23f2c78d0fc942ae2fe840ca153011c1d783bd03c2429e40b87d390b21f4a852c7190d2d1f7e45887dea14717ec149824aa1431aac371509f808e08942bc81dca13b22cc44d481b915e206a84dc5f90c251fae17d87eb0fe722dc3f950998fba22bc3cf50978b462d2a06fc3870dde037a84ac8af0f7d424e44388590f4d42463d187d1913e1f42847c5770c25218e43288628ecb114c24440df8d96146c3b2874081b3036406f8030a11b1b341098316a1171bec1a35089889a023a843c337035e0482842c36b03260e42841c21b0b8108e60828492846308e41188316a103017c1e9507f8aca16a236ac6c10da928e618d83251471) (ReplayFast.packedGroup 6 0xa3c09a807704a646148e683df07d2477430a888111621fa403c82af05420fdc8b791c907ae1c848d891d9058147760a3903aa3b3019c52381b5178946ce0a3903ca32f0d8439d918b086e10bc15783e907ce0f7c8cb816b02fa410c8ca8257206e46663859198a32f0d8439d806d231610dc217842d230e02341478257232e46161f483df2086461481b519780da10b41b0873b011a462c2178439232e095c1479187236246cc8e6d1d920761c248e651d98e0e1c2c8ee903ea36301b439d8361085a022404682a121c2462c2178257051e016402d918707d20f7c1c691cd057e47648d851dd80da022402c85590e6a45bc29284c523b71b3c24a51d987120d3c3858cd719aa40fc18b8559090206f41988b00a39b01b4044805919be41442ac873522de14942628494a32f01b4216808d051e461c1f483df209e40f413791858e1646c239dc361231610dc217873b02fa473239dd18b06c2461421b842f232e1cec8eac143028e366a39dc73b0286367239dc135055e10b42ab84bf23021cec8e4c1bb03720cdc1d15197a31610bc8ea918b06c2465c8e4842f04ae01b421680a7011a366c147870b236547262178437239a46142168557097e149c036842d0c9602328cbd18b085e10dc8e6918b230a47241c6838906c2462c217842d014e369403685590e6a14943678089011a06f40dd805b00b20a848cb8166a3ab029c6d051c9886e10bc8e491cd814e36728e4c38d085e10b48c080a71b49461621c842f014e368a876c19f09b1432e8c286149137226c33d4a8187ce477a1b0d18b06c210bc45dc0b11e250d860588360908f008c0fe4813804607e21b0c26f06c2462c21783e907be3c34385861510fe22bc3df87dd231610bc1b08f0d028e1d7e1f483e70c9f43b409843618c9e204c1b0856089d7432c6ec4361a316193c2758813016214b4217842d07d20f9c1ef8f131e2e09bc383838d0c2a21fc4408885115e22c444887bf0fba211c45d87ff0ebe1c9c1b18361150205ac09990ed801a093a540cf0b097e14ac24188871cb6032c06284ae910f01ac8654813a316193c21784370aaa4782275c43b085e47748ed8555085e221c8ec842f23b61554443838b097e0abc21683e907be09bc8e683a7233e04e4036866d05122524540864309d61032327d18b087610bc1f483df1026193c71d8ded1c7e09bc1c587070c2a221444887ff02720d8a327c437085e47848e4842f0c9e3c4c1c58257085e10e482784bf085a0f9c8ea816b027243b438191df86c604bc84a87faa1db04e4217842709f213cc0af845f1fce43b475351d58a4e192c8ea464f8162193a8eac06b011943b605c90ec8c9f09bc8e4806b087210bc21683e907be3c5c78a87070c2a21fc45787bf0c9e05ac86591e28c9f12fc213806b0a4e0234044864f23a9472621d842f23b6477421784bf110e47248ecc0ab1b41472621783e907be09bc8e491cd82d64734383861510fe22bc3df91dea39b02ac6d251c9885a467c293864b2399221e1f483df1e263c5c69e826f0e0e185444388590f4e050c1ef807300823bba409d18b087210ec21b842f085a204c66f90431c76413c7899181071605ac0c0813901563684213918923923a9c381913f0f7e22bc3fd825706c5204e8c58439087610dc217842d07d20f7c13788130c2a21fc45787bf23b2479461e8e371c7a37b425f8735230214840b5810b231237640a4913ea3cb4794217843723c147961ef83e904de185443f88af0f7e02c421c842f085a31b478a918102d606048c491e39cb604fc89f51d9a31647648edc437085e476a8ecd18b04de0f7c1f488130c2a473443f88af0f7e10bc216918102d647648efc3e7027204ba8eccd3d028646aa8e6c439085e4762409d18b087210ec21b842f085a1c0c4098427239a204c381918b086e10bc8ef91e181623c3a8efc427087210bc21691c901623c52876c04507ca0f7c08790eca39b30f471b8e3d097e4732409c813231547668ec8da2a3bb343c0558dec902710dc217881323b736740558f0e902709bc21c842f085a0fa41f383e507be476c69e8da31af246040b586591b3e04e42ba90b510fe220c457889f0f7e204c09680030779476e1378439085e476432c80ab1dde3c440a19092a3b302ac78a51d78a86135a8eac0250819474e44088b1106947268c0818123911e663cc87af91621eba8e8c10d0379424e1f483df008242d48498072a39f083c152513d8d9e44f28e1c6cf021612523d8c89f0f6121864528860a35b1efc8c8c8af101d462e8c88703055e462c05a901123861c1c8e7900d087e38c48d69195884e01ac0ae9194a39f405421384bf0aaa13e40ae91aca32b46548bc5151897e45428e6d1810e6a13cc89e8520a397463420651c9897e155439a84f30a4244ee367913aa31b18143018696a31746448c5918d015e470a8b7c17d22dd470e808870b2015467e036808ca31b364c3858d8ca31746448cf91c3231a462a8d2d1a5238f1f8c3e2812ea31b463438183e707be12fc2ab84f9026a056c05a8d891d36471601e80b900e61e7c45787bf0261470e8e1918ba34e10c48c551c3a33e469c8e180af1b25470e21a91c3015e34328e1d1910e0e10cc1fb842d02fa02bc6cb916f1b2947060ff82eb062d46fe8129013087a4032812c433086240928dec0b90199)) (q (ReplayFast.packedGroup 6 0x18f4445888d0fbe207c8518009079148ae23483baa4530e0437d87448b0f16342c352278ace16ea912d1630112467c02c829b062d488e0448059062d488622a8492a43f19842cd521d8f8a0fc23c7c3af00aa1e3c40c83baa4370d043318661217547ee25991faa4331e1c3e1812aa42f0f1c90a83baa42315e490852159036203a909c579077948461de85a3101e206c1e451dd83824772907c50d10aa20823cbc81b0f2d4836025827b00ed482e2be81c30c2e4684125445788ae02fa39ac7350a41482605c81410259481e2be80b908360ebc2fc81c307e220c441487c50faa434409681e101960f02902c6ff068d480e0ae842700f921c62d4857b10e148060248076a3ff070c12551fd901e12dc3fb51fb8a5e135a8fcc5f903861e3c41851f787e601e28fad1f1049547ce14b81c30afa092c8d08612a3e31f9c418458983961622438c85110e147be34691daa3db0a5c12551eb88c60eea8f4c1c90061479e25b812ea3cb054c01e8072a3c711a41e051e1809a47828d2c8930c79464684a84b7232204b28ced095096e04c48c8c00f0fed460625b916f817204c28b0c5a30791446e1e490c38c7a41fe4498822a04b1c9c241852494ab0a7485f48b1897222c22d6c11902360c5a2c4c5890b5a15b2527c29d089a467a525c44700ba023a45ec5f905220932459c44700ba0222046c44d01191cee343873a916300f452a48af893a446a44fc44d22dd227636291609137095487a48978d7a430a435c06b149d21a62568a4a8d8f1b1483f45ab8d8a16aa2d4c6c50b510eee1d783ba877f0ebc1df43c1875e0f021dcc3af07710ef61d783bc89131b1c24447658d8e1d9236cc6c10db11b7636086dc8daf1b0436b46db8d821b6a397c6c30e5d1cc636187308e571b0c395472d8d861cb21e2c3b107890f261d883c885d30b5c17443c787620f1a432c2db233920368c8842f2049201622491808fb720343ed47bd901a1ef23c7c8050f1d200e40288028fcf20143f347d5900a1f523e4c8050f911ede40287b6904f22c4413478591621e12422c865108920fe432883e90b3225c43548519166226a417c8b310d120b642c88bc900321644004787913e1e1a40fc89f103d1fde45787f68f0722bc3c1482b915e214233dc89d0cf50fc641683f0905320ac1f8482790520fc23fcc82f07e11fde41383f085f71fe417d47898fee0bea009c78900251e163c280128f1f1e3c009478b8f16004a3c3c78700251e0e3c18012a2e30ebc2ba803b22bb106c8d251458d9245128a4c77d2291084e3668212a26b1b3489a512988b64572154c6cb055117a619e85e8a2031b3488051278eda449a85dc6c92175432636490c8a17b1b3485e42458d9a09121e9c3b307a5021e0368086a11301b4844408f80da023a840c3b321011cf6365873c94730c9c51c434985b60d223a2c6cb0e891cfe365873e88bb0ed422e407d80d601f203fc06b00fd01de03580768dcb1b2437246e18d921b8236fc6c90dbd1d0e3658742817f0b7c05f42f585b20bd22dec6cd0b79420e36690828b831b342e045b98d9a16e22ddc6cd0b7516fe36685be879f0ecc1e7456d876e15b20e6c2dd03990226036808880f701ac03d407980d601e211cc6cf04711246367849089331b3c24c44938d9e124a24bc6cf092d022e226808a8d131a248b848918ede44a2447c63f0a1e223c42ac89110a9295609e80b914aa01ca8f0c31702360bac07551df888a10328cac4c3232947762b781fca3b312141f883c7105222c440e51cd87e60ffc27a51c985320c5a449c859112546fe394863ea367112c25f855722c946c602681fca2ef01ac2139176a35717dc31f51a5877a466686986128f3b20143ce509d8da62f723fac70b09b108de17d867b213a1fd2101c3e7234907ee11b83168037080c00d81fa811701b402d829f0115465e3598722a32b130434b5191a37e10dc21c9044a31b04e40a18d3ca31709348c4c7e50f8d1f0645887c0a30b051c09c8f0c8f4322c43d0517f83de08fa89fc3b50819432e0a3813f1bb90f964dd89c70e9e270a1efc04507ce0f941ef846909b60eec426c84d11222052860c143028e36ca849c6f90e811f76385861486ff46443ee434785b60dfc1a34c3d8272051c0a18d4091030fa41f387ff87be1c2c86547bf8d92430239dc68b0c0a16f4328408d811a192c29344eb8e0e1c2c726434585b60d1224ac697231a0edc20643618f7e033c45787ac82f30d848c58439087610dc217842d0e7630f471b8e3d1c761ffc0bc84eb026a050c09f81471a1e376471a9189084e155c25f84f509f21ad4239871d092a1ce429044eb885e10ec0b5826f07d20f9c1ef84eb233238d2275c42f087610dc71b84391c7a2204035816b04de0fa41ef842702ba4544381861510fe22bc3df913f09d522060b5826f07d20f7c68791ab0c2a1c1c71f86591c72424c71247ffa31610e421d842f0e7638f421b8e3706c210b43ff81431a1e22040a38e348fff462c21d842f0e7638ec13784391c7a10dc71b8361085a0fa41f383df014e343c4408e350e16185444288910ffe213426c84db0a5a45fc1c48362a2ff06ec0ac8dd908ca38ca440d18122fd1cee1b0918b086e10bc157873b232e22040be9195028e40da440c42d231610bc1b0873b230e10e48cb806d011200548d98437011a) (ReplayFast.packedGroup 6 0xb6459d8b2b06b629fa30ccb3b165e0d3c59544898a0a122207fc10301fe00c2308c61107c6186261bc0b5013a30da98dc03b0072320204ac09526354c764538072a637327461b80971809025698d8095015e30ea98dcc1101462ff2853cd790146342a0f1c3bd214e078a2dac5b507a521ee1d7887aa6331b343658650a61b4c346b88d1901463682986d30d1f6e025c70e530d815e025471d4f4584da09cc7a24d5b9ab615f46e252999f22026c7125169813a02d47074bd597aa367c2088d8097ab107420b8fe4948b026c05a8e38947f28fc5ea8a41094229125eac4a509462f7251fcbd5147e12b45ec485d916a21723f9c2b5040e1fca5c9c35b17252fe604a8e2497eb10c429b845097e701149884bf18d424a62526c5750aee3202434ca4d10d22fc4251849f17e92fc65f984a917f121a62558869094a2fc205dc04d01de03b416c80baa1db17dc21987f69f0b05ac241851089fb12cc218882689ef13dc1fb84fc9ceb39d476880b31ec5137685784dc9f071ca42874e759cea3d8a7bac42322d201ca7a1c057078d39d6986931b1cea3dd40ae8f431f063d8c04e8f851c113d0e73a8f7502ba495c98c4e759e86203c84a90ed1cea4c6c8c052098e16136a7a8c4b724113d0e7b1931b016a02747a18e091ea23dd40ae931c9ea343b473a922b1ea14cae23291faa643213426d50eda6423d8a400c7c7212a200442490ed06c54c86990931b016602d404e8ed11e8638240ac931d9f0a4c72994c8310fce0932993c79f00e54c9608d8399037d490628785fb24814c8e1dd884d09ad4c6e98d93219ab602a47b1531ba636221c0a38f74a63f114494f8834a63b495c7c1531b827e39d298ccf43016a3d8a98bc30102454c4e214839aa62310441dd530f8bf2093a916c055078d464601d922c9f0b4c4c988930d009239d400a8f51261e105414e8f850bf210cc161807d07e6109c04491911ee94c56161807ca32305ac9159191101d4c4e05a8f42a6234c3403b82c3261f4c4485f919f00ba0f64987531187e6111c03c83d9002a021c987c0b31da205ec8708a94a61b02a46ad530b84ca1852949c42925254c260fc81fd0bc22262983c69d0da94c16323821b0b751f5e018916b042a0c5a379c7d707211bc637886f308194c0e2e286c6a60300540118200a5ff0a840bd919ea5fb0a4c12652fb884e057427a52f98d421b6a97bc37506894bd60d983a4a5e740fc04e8e4ca4630174918472d8dd61cb2978c763070a192c15451158d3e12ac08b91150db14bbe24e8764a5db129c36c52eb8d6e455a5f2c0c9022d2c8e5f28b231642171458f4be597ca172c2e48be297cb2fa42e38be4a5d31bbc3a051af896646ba973c4bf08921032972c53108a1173e2e7878d10454b8e13d807ea5c3151422852df89ea13f4258870325bb1fdc43f861490d7012c43552db82fa06f2291c4bf0a454b6620384f4a5af155439a52d58092057c03f52d382ba495a39ac4490e694a461e392910946033a968c44b02fa0222967c17d03754b36147919ea597070c3c252c9a32220ca963c7f7106547e605c84b723f14b1613084150bf215dc30981dd0fab1f5444452c390661142960c71709e507760e181dca57f207c41b52bda57a2952291c44b0a454af602d92b6a57705f452752b9906e114295bca4f053a458c1cc823305a54ad62aa84f8a3970ecc8e552a18d764a8205dc0bb062d46968d287f8a56748740985277851e49da958c04900f54abe85381dca55b096c94652ab8076106423191d7109a0eea91fc439247d4aa68e4818183020222953c44b01110f06023857d07814a962fc87f6a547207c41452a183ea0bca94fc5f9104d472e22291caa53b17e412d824aa53717e4125529986421b5a8aec57522b949a605c804524d24a143d683e1212a04b294bc41b07754a5627c84f50d6a1bc434b5273817249ca1c0c6fb07021cfa915c04524554a4e13f807aa523126c1e351d788c6475a947c10b092d431e24284af8776431c257528d8bf242d2945c4b9251310f43fb51c98112472485f528786620bd2942c46724d2439c1dd5249a49201ca3dbc7b7109d4a0e1be8344a50324942e589d8853f0a7c1508316a4ff11cc923527d811e49ee0c0927983060c5a8e4c3832391116e22d91daa4ef05ac0475275817a122c22e527382e249c625c812ca2c317ec1254843889a022241fc05900b60c5a33dc43922c111be25d84bd08de20fc33d448988a61224237883d108549be01181fea4b30ecc92c526988ce49a2936c061062d49ae05c80cea4d3044406752678bee184a932c4250e3211d427d5263a4721a5a930c3310249497e29984d4a4bb1f943c5525b88520a04025807ea4b317f48ef5257885209fc03e52558f621f0a929c25f00e548ee358923a97af168c5eb525181d61af4076524f8dea0d1a926c55b09f1492e24185a107a529562268a54a493229c1de52478c0217fc34b5245890a0f1a8f6c5fb038647b2852c425081a13e430090a4a32b465434b86010819490e2b783bca483209c429523f8bf6209a91ec5bb0d22124a908c439242148ee19986e2a47302f422e51b1805607f207ad1b105e903be07a801901dd44fe38c8711232a44fc34b523786fa219291ac5fb0fed48ce3f287b4a45710649155231888e42fa917c469019d48b623383ba911b))) (q (q (ReplayFast.packedGroup 6 0x143203ac0751f3628b605a8fe68f37112c0be91868c830cc4178423180ba20ec320889307de18ea03acfe727161e6c41a8fe701663be45168ff700ea295496890051ffa17ec59284fd07623f6203ad1f71fce28b47fb84130462360c3cd8833164201d400a805d00ee0f6409a865b139a40128fbc2311b061e6c41a87df00ea094c161827b24623d4c1ec81c30cb640148cec5fb049d28b67f380b31df208c46c19203145a45da27ec41309f92c961188d83164a1e6c419882b1076224c7f38b212462111c459805d051e0b0c14e816b240640147fb85fb096e18f4925850c964b08c46c18fe7233a38b40598ef9164a48c474e82c31ffa480c9bd8ff6a33b02747f3500180ae19ea3cdcfe727161e6c5924a2d802a28b2592c3d700e91e6e7f382311b062c84918805d058602cc77c92d124061e6c7fe8ff726f61142590c433086a10bc8028e2d048e3f624e6c5fb233916fe095818d06bd0fb67ec9005048f0a74918423181523f9a03acfe700ea02a46c140759fce4e2c1188fe701663be403a89cd002a017402d91791fb2091c13d8f5307da199432e9001200a16fc11385a316410fb67fb90070e421c242a28bde848f3f9c11880b31df2273400a91791fee104c02e8fd9085e0ec4028807702b23a5425b80b9006e4dc43e187c50f0e20e41f88451048e0fb457849cd9fce02cc77c807514aa4b44802936b1ffa17ec51692030f363fdc9bd84b3139a291e9638450945b295480285fb04a60b0c13d9231217e3d4c7ec83f30072070c1d8805521b23a5405c87870fc2093a1f6cfe7145a3ff40be844b230e0fb2516cfe70a764dec8038ff70cca480c9c4900080eb28b48008665200e3f9c05480b31b063be4523804b1ea62c9403a815d0e423fdc12e8709169d2c9651690010cb6401433290071fce02cc77c809d1c5a291c00a92d11ffa1ca40548d83086614b4592807d24060fcc7fb85fb27092c967f3809d1c5a02a46c180b31df2291c00a8b25145a400432d90050cca401c9688ffd0e52012474a82cf036e4cec09f8aac964b4e340d581b107e64c540434a479fce08c40598ef90152360c04e8e2d145a4004332900722f21c847fb8709164a019c523938d036247da516cfe7145a4e2e04e8e2ca713089c13d8f52a6fb098c6c15377a4a211dc0764a2d9fce08c49c483f31fde4df477c80a91b06109c7fb938b271a28b41138f53241a04d40ac93771d294e360d581b1233e0224161801500ed4e2e7f380a91b0608c403381131d2a05640a38a6ea7133f9c9c4829d089a42fc8cf8015015202cc6c18ef9034e01e29c4cfef0b863f9c1188667015202cc6c18ef910d643642ad8f531d2a11e47fb822708ca2c729c3c43d0e524e16259888e97871d4c5e14847802a211a9c1c02307560f429c0c4390791430e21c90c307914dfe31e88958fce2252661c5670b7108c61188fe68f3301a43cc80cc8f2f1e5c0344231a6fa3be4166879b04610fb61f68ff68f37104c20b8ff72406360a118d37d1df20b4416682c704423304661809d1c5a48c47ec83b1085e01549bf9381106a20cc41b881b10561e6c1e485a1270614b49c281b702d605f40bb817b1ffa08c425c9001104e143c33d85f50e4e40142268650a70b48c47ec8055021a06ac034919f015200cc1f9807b1b054e0e1108cc1198606fc0dd810d0676458c034822d00723d4a9c0ccc119861144054852d1b0606fc0dd807d00ee040419d83f3002a47229bfc2c7013a38b49188fd900aa10bc9be8ef905a20b3411081350152360c90181591fee3a548c080370f861f143cd883900d21144086852d26f64b6c7fe537d81663f9a9bdc5311fcd4de63848362a6ef3f9c20784b7017214fc23284d7109242549b843ed8a7e3fba007c3eb001e0fb49b893758f8e4dce3f2824ea6e3051c098536f865e0bc29a7c5fb269d17462c9858b0d2d173636888990ba21734110856f0035223e04490bf02d60a3c4474641888e20ec41988931056143c285816b0906023c1e9828f0b4219029b6c1a711654dae21984311ffd4da638585f71ee94d9e21984112456453c97053658662039c0915363841216ae2b285aaa6c317e48b8520f8bf209941f887f90f8a1f94098800d261d0f1e02a8485241e0f1a9afc4b7027604b2966d095217204bc124816b25994d7601d9310a6b7107402083baa6b31094203861d09f50f2602a83c888e311c475453578776213426a535586ee0a929a9c089037a016402d839ca17b042c24945d58baa42f274ec17d116511c62178e9d086a37842188471116605f40598e66a6a30a3c12852c184a601ea33ac4bf0aaa4b02238cea308663aea236c4710cea11b25f2c31f17c91d9607e87648e571bac395526d86421b6202fc05f24d94d3e394863aa69b08ac9a5d1110db5477e1d991dea693017422383ce874b0cdc1d25347820a476a9a2c30f05fe04929a1c82f114549be00a926ea26344c41d247ed8fda0ba29a0c04d01e200ac0ff4f43a67e373221dc43b1e854cfe0549050a67b12ac34f86d88e37139435a871aa677146c1c387429c134cec6ff8e090aea382a99dd33b0af215f4728533b9c5a15dc71553398bde0f6a99bc49310d10d5e1a8835716e14cd61328d18a66702a471d5331883610446d04b2f94fe2cac1a68b2ea65f02d4644532d989a0b9463f4b3b85b6) (ReplayFast.packedGroup 6 0x50262fb9198a80f12dc0a3920ea80b12dc9f7540397ea453c5f952ada55a468494e540186fa0a929ffc1830542292a9f0c44727c14ff6294909aa45f04ec01d810f017248ba9fdc26f0fb94fe63838614a7ef44a4018509b84b6426a922c4b724894fd62fc81dd27e71f5430b53f1852618fa96ec5f725b9200e4018888a48b04ec26b50e9a1da20ca0fdc22f03f516c62d890e886c3043c922813701720d829f7c139241d4fb669e80b11acd4e562c88696a36322cc9ca9230803300648d853eb84660bac00d53e9a16201ca0c0c059030114ae36586cf02fa14aa9f3c04d27ce006c9808201045a08cc9eb82dd24454f9e16c82eb244b489418993e580b647229f1c05d116605dc8e453e18d9a1b3c02e83d2a7bf10949ac8632a7bb055c0a88e5ea7b710cc2a48450a7b3054423388a780e6229c1dd5377883a01040a1937700e54f5e14d817b010d3d4691591ad1ea14f56219843120d54f4e91588a723c94f462bc93cf838628628b0c1c322c146562129194a79b10cc22853cb887248b29e4c5fb25154f1e21893c589721fda9e1c01b26020b1c85f5289896617ec94453c180aa19ea810c433085e40829dfc4b902e204ba238c43308e11e9603987a506bd4ef61fb84070c654eee225817d233d4ee600e802f03f110061f984010c654ede1ba8864a76b1aec1795223a2c6488a9c2c6cf02160c5a8dfc43d237d2fce2338bf2891b04242464a19808e28624e6c14713994da613c93688fe70c8c3f9478f80761e3a942c0452509482e130920a811b01b4046534f84ae4e121e3c437078d471621e934e86af0d5c5975115827a4712876c41521d90cae1959114a5c310cc9705211808e4842934c13724d147ee20c91faa6e312dc9b853a7a1764e9a0bfc55902fd003e008800ea3d700ec8f5536184b64d8297ac32d25e94bb634f92eca42700e490948bd84b622f28f1c04523c528361bc8a0c93a3126c4e853ad86da4eb29b1c5c726c516d622285b4a663107499843c188360f0297cc32125f14bfe22692fea3cb10848f253b38282460244ec5c71139466620d919907794b5621392d48ee31dc48a253b1820a44ea2c4c6030b1144a636791288bd31ab42f440f581ea006a9bbc7a70bf64dca246c105091a4dda9d7c6bb0b294ea62ab84f480271ecc009539fa46603321e4c42f07914e668a78450a72b0e0c152538f8b1e07f29b2c33f0dc54cf625b91d78832475a962c46509ad4ace3e887e0a55f10f48d251fb88c647ea939c0db00611386270840ca4db10348cdc3b52335491609b9272a3f30a0431951e9826e49aa863c039218d457635786dea25f0ec425984370fed43ce28d8740a18f089c9624a19a55e0ef250ac113218d28461d7915c941b06a41d249ff8bf64aca030c3b300c247a24fac4372489279e0358c3c93a314143b240e78d7a039c94349bd81c24e3a4d2c69d0b96262619486d692f70cac99e49138d4247e2205c5ed218906ae3dd81ab08160fec48981ab04fa25ec50a82cf137a0d3c4d29399131125ee31581aa92df0cb44aac6b705e524c63b983392141244e9d8863291ef03840b041ab835623dc489806b00da26949ca896f010624da47bc343134923461308d46835706ac50889310bd627420d5c1ab13fe1eec47b914b095a234425089f5094e279c082936513122554879834b137923de035828b0f7606ac4ff8027002e23dc508897b03fe48ec3588665273d25ee11a893187ba274247bc7bb2296009c00b84ad0942129c46889f513ce04149b282cd03fd201e25682878d4249b20d5c1ab220a26920d5c8f7031626f49d7896f06d20ae4143893127520c8c8a5897b0e8e19943bd87750ed60e445088a1514322024403869b0dd6229445a86d70e5e17244e88a0d07b60f2c4fa8509094a244c0d588d092f724c44bd93b30106244c0d5912ea76701ac0368d1d015238fa4bdc9bd276228543ab874d1422286491d87f112f54ec687289a4a75713b4390428780d60b3414381eb27554ebe03582c3051122de45b872ca25f019c46848f78f7643cc4de8955225e06c447b512f937a44bc48981a711ef0d4447b53ad8e9a4cd6375872ea25f26f40b581b7266a44bc1a98721142944be276912ea66b1dd4897c353142943ce1688955225e01ac013801700da07f49d690f3035e06a416488f7122625bc038808326694eb6468806712614eae9d5806b004e005c1448200a75701ac879828712a94ea60358288a74f009c00b923b218a07fa897c2b3057a0aec4b789bd225e24c28fcd11724d925ee381897a932b010c8fc497b932a25ec1a789aea74b42e484a824d04920fbc0068130a12342440f047258d7a1c929d1c6b1273d1bce19186f304554e8619982f4a73f0ccc372539d86661ac417947a5a31e1e929cdc1c303b54e66870834905fe19fc17953978d1616529cac37d21c14e3e035816103624e3a9c9c26300e54e46133842300e54e3e0b380e108120fec19882f525d61af4279538d8d6e0bd29c4d0d11051452e035806d2296366404e8d10a29702a40488e328ed30ecc1da93468e6f0ce43b4914a82ff1cdc0bf8526a70b12dc9b8918924954dee18982a4a6874d0c36b53798386428a98ac4b726e2003496652fd880a1942963c38d26f1492e2fd92fca3ef17ec8614b2582d6467a590c44700ba22cc1e7816b0906)) (q (ReplayFast.packedGroup 6 0x51a4734450da32212bc40b8483090a1f942d7940b1e71135679e92071cfd0f9e20883e709aa10c441485370c1645e404592ff089a0ebc6538ca50972488c44f84af1d0205642d6947d02d6214c28644af822612ba44fc44d090612149048fa4905345e47de84b30a6210c498f44d5a2f210447e38fbf23d6118c29f84b728950f9e8bc841102fa3a741eb8829194247ac231853f102a4344857883709aa43641fb889f07cd13562088479179615641f3c45107ce10bc26a87051f5932868bc808b25fe11342088ca7194a3e94911842f0bf2521c094c03b075e11e474084670226464405c8ae5101e20543fb87b30252033a414c44d03023a740be917901164bfc20883af1f7a32846518fa3062e12dc21785f9105243449158e7f290f05642d6947c9f9b15642934fc1882202d47e09487002a01249688e8528063f32a43cfc1082245e47e4853f096e472c2318815215e051c26b5485875e3d047e790ad0afa17dc407919921da094c9018fc6a8f748ac426947aa90705ac4595481a81e3d02903c4b904c2481aa3fc15923c151f6044802101d60cb40db547b896e11a40a084d6a8f30bac07752c3a8f24b0c20883af25ca182c41990ed1f854b0e7df8fcf0a7e43b496154799f7a3f1c9ea8fcb0a6e12e487452c388664b0a988d14f26214c7e20883af263d51de0e194758af2097450c5415a82a2fd2a39d1d308a150f60ac943ca57314b495c54718d9e1b2c292546f81164bfc22682d9065a488aa35c5fb038647d29e7c57904aa4f3a6b8c29f016a35c421784311aca3a746b64d71816a35a414f8d7128d635b42088bf51ae251ac6b68411075e20d494fc4b9253d51ae208946b1ad614fc9cc91eaa8d705f422591b30aae12fc24185270e4e51ac6b9946f245a3a746b2546f9046224c8d5946d851e4eeaa35c17d0896155c25f85272366120c208946b1aea15242288833103648b46b2864b149551ae0be8804a8d317e425c9467a71242b2a32c70b028e1362305c4630a7e10441d78bf5106a182c27e52e588624b92a31c83717e9518607382f50d6e13da8b1c06d0766111c91888b302f6458c3eb821b22520f4a11ec20f047922ee25b920e8c870ddc1d1429f853e22ec32151bd8272043c17291bc917722ec76e94611f6212dc09d92ab1f5d518645d8fb708363b747d79285110e39f2a2fc41b077a516e8698616a8972054857943f8e161352a1dc05513e94ffe40a87b32629482602e85ae917702c445d8f0b08364ffc78691eb08c612dc40a90af230a48229ffc0b11176221c785841b0076396c8c88467102a1ecc7858e5b27db044c98ac0b9027e033a985c41b287e3a848f58e9ea52304540878e9ea45f17dc21c87f6a3d317dc21c8826a39710648f5516b88ce47a2873d22b21ce48ba897c77f074d3e9e84a93709483121424889ca8c874fb414fd44b016a0a7c321843301663ba2321c0b528b60a7c01d864301663ba4761848f8bee123a321c0b528b60a7c20883af0c8602cc7748ee10bee290422890ed10fe203c9ae84cf261529061d790ed1065190e025803b084e02cc76f888700f2395c09a80b902262fcc23390ea891f15f4a1d429fa8b602d414f848f00ba11342d7923111660a840858184891f3e9c0598edb1dc6123c76190ad101e10441d785f92789123e20885f9091e3b84897880f23d63b7a247c04b08220ebc2138079026a511214fd45b016a0a7c24780b328be3b0a247c44d08220ebc0598edb1d8610bc8568817101e1f94a0c90bf002a17e43fb84b71dc20f5c520429f889a516c05a84112522017405985af1dbe0a7c77091eb101e425413282ed828e4c5214fc5f904ca0a7c8b88ee4853f01b421383b300ba012c8b593e1091612fc8e5848f27fe11340fd8591053e0bb43219230a523012ca2d80b508220f5c0598edb1dbe10bc5208ee128c214fc41a845094833b6c02a842f1dbe00ec2088427110e01e472b811f026a46442338113147a203c40a84e70172206c3d99291148151861d784b7253d517e85688170fca5064918545d84ca080a26ec4dd10291bf637e8348a8b702d40598ee6a8b305c425c850e8b5f0f3c1e985af07b9515e09c93bea8ab11a42338f18a8a704fc8b7545187ba0f422b6c1cb0ad945d62fc9174a56b12fc95a544f8b5e0f4a425c5f70c29182e1f7881110960ee430584d4a89b109c0af84faa89702d40598d36a89321cc454544788364ff47b354458972483aa21c5f7284951061d983d4a87f0114915929708ce40aaa1ec28500ed50c60e19430a4f34ff46a945b18b421c9c328429f853e42242d89278a50b02e409b9284a6bf000c84a935ea1db12dc876543b84ea4662a1cce57286f05ac7a850e9a1d21142a1ac83317e94dee187937aa867205c29486108c8707fc0178643081950c62be8a18a85f0de41d0542d8afa15d4768542b897227faa14c4b723e9482e2fc920aa84f15f4a04518ba31604aa429d29f10a55096023857d04d64662a11c2d905ba07fa7d3c42f08623e9aa10c4b927dd4dbe0f5936ea83f1ec406644af808a119c257541d87ea01eaa0dc30d03095066147940aa82f096c84d90a30ade070414481fca82b4f1c4195413903619eaa08c727235549ae09a926aa81f42b4a06c8170fca502e2fc826123fd4ab62ba85f904b64ab40029198a7fb42b42be93fd102d) (q (ReplayFast.packedGroup 6 0x40947d9817d2776458c7d891cb22db051498e516382b6155c8f08377037507ee0268c9f193a107402092d11f6640947d088b302f605dc8b182eb023607ec40c87a91f9507ee64f8c9d083a010485b83bd26b63ed42b7845f03f64d02812c41d075e50ec21b929f10393f3620e804127b13f2e0a180729f83029c0154fbf9e2615f47644fad8aae460a7d5c13d00e53cf62fb90b488df12dc2374d71a7a639f2669c44d283242fa668c15b09ed328e21b93c494a70294788485d876e072c018484d8d661672414c72f10ba153a1f3c43307cd13561968316853f15e450c412989724aba046d231043646c2015c129053e0234015801500960124968884d14a6135420d83af288e328c41485f723225094407928b1ec1294e426829f011a00ac00a8049009604a42268089194605ac7a88fad10a70a14901484d853e0234015801525a20124025803302523edc8188f651d4e410c1118113109a413c429816b1166404402a879713e9214e7a8903b2406094c25c80b90bf60a4c429484da5a2410c25c80b9089a022485f816b051e095442683e310a747fc3f187c5026521360e190312322205c3f2824880570a7c046812922f2213401588b310a6294c7e584b7240e106c1d79447105217dc23194251eb210e4917825b052647d44078faa94a745e4226919f051e3eb46688faf1e7650345294cd1896e106c41485af88c616ba429c29f011a00ac459884d083645e409483af10a633447d78fb11f7240947d04cd190a604a414f808d005622cc426841b22f20ebc0bc8cd1096e051c7df4cd188360ebc81e85f704de0a4c92587e521721f7c3fc887f111612c425c91750c7e40dc383872708963f3481f485382520a7c046802b116621348bc844d25fe022c8cf8089051e008402c88531f5e3ec40a3826524f1214e20d83af02f209bca0388528b13118c2c4485399ae33542fc824d0fc24344a3f930a805700ac14f817d109a02348bc812910a63ebc7d88f3b1f6648248564853853e04a4046884d02d600ac8bc88531ea250f46514a53883647aa429c41b27fa3d7a414c41b27fa3d72015c29f02fa213404691790252294c429802b1f6220a47d94a5382520a7c046817702fa05ac426841b22f20ebc6b884b71ea2051c3858f3d21b23f0402e93e1236245b418091628057106c8bc88530056118c25b85af828e1c2c2c4d321239500ae045844d02ee05f40bd816b22f240dc66b8cd50972488c9b090390b1207ec2d781590b5a0bac07791e114a600ac05e939503fd16be98585af1d41214e0bd90e1011611340b58cd319a240ac9118f51028e1c2c74f81590b5a0bac0778a9f14a62942426c29f011a04a47db9031109a45e481d8853051e051c12b9279a74a48d640791ca909b05f44269042a4132054857814723f521368bc903b206220a60a391cb109a47ea046c129053e4cc46d08d671b32023400a93fd1aa601344148d292322203c40d92d111663674a1d8d88905305f46ce84b902d636640268d29232216be05c880f212a04b2046c1291b323684998829f075e02346d185af116636249048d9d1052366c812d1cb096e4092904cd99075e12e424291e9103a4f2a414c8b31b12112c2ab93bb051e20a22d7c1291b42359c0468da30bee50946a98c1318224cc414f83af02f605f40bb8d9d097210f49e2883110fe203c3f390b71b3e07eca0b450d82260504067408d8252359c6d0933124f204a46cc8d671b424cc41d785af116617e40468d9b096e47ac40781790fed0236094844d0b5e022402c829f25fe359c6d09331011a367425c850c811b155c25f808c8b5f11340948d99182630446b38da126620a7c0b5817b02fa05dc6ce84b9011614346cd8f510a5e34a48f583c7102a3624857805d0b5e47ec894813523c114366ce8d99075e17e4286805100ba362421b91d88a1b304c608844d0116366403690bf051e14346c483b30b5e44a401881c1253a1f8486891911a52056c8f0520788360ebc79d8fb91f4242b4812d22f101d3f2e7af903d28863ec27e0cfbf1f723e8421c920e9f7f05e49074fad88363d7c9fe8fb089ab106c1d78fb31e763ee421e84d49f5700141dd4f3d9cfa3a8c754826f087a4b726b8c41b075e3ec481b903d097217dc21e87f910621f943e48d711d42056403b8253249535c605c812d827e04b2651c41b1cfa4ff47364ca1a46a203a429c8b3202210649dd919f20860fcc22690d9209e3a9ca3d8f5124561414429489f889605f40474853a42a4f2a414c439236612fc241852727961c9c41188932355182e2fb922b21a64fea286c44d075e4b4404490bf1b3a05ac14784370bf2096c25c91f5106200343e4813287cf17dc31e4129853e35c4208803b1f8202d41f38129002a012c9689485086214342fc843108220ebc9e294348a1b0ebc7e18f3d09ab12e42fb946682533f0405a83e708220ebc8bc92c322f23f0405a83e708220ebc225817d1d3a4b440c093bb0042016c14784d5025247ac29f90d1106e1144219842f1f5504a61d78411051e13541eb803b1f96329c65290210bee04a486c815907ee01dc12991990afa3cfc8f0817f0cd913567e18fbd1f4612dc21985f721da47a4419881d11161144916863f0a5a40921f3c03b08220ebc22683e7002a012c02492d1011242fc0b5828f290210c426a85370a1a) (ReplayFast.packedGroup 6 0x1f403d8135002a16fc12e919d0fc61f1409793bf02d64a9c75145bf80aa011c1d885bea997221c02a80470762532a009c427110e015402383b12422535413f807d00260ef4a6dc81729b31f94a6bc25d2339004e09a801303a319847524013821e0b9405c879903a2004aa6ac887008e532e75385bf821e070ca65449785ca02e48ce87e10fc61ec43e2918f0b7e125aa69c25d0bf612dc41887e723395346a5f94cd946e53322e7c5790b46089c2e754cda992533402380a50cc2367c3cb81151b31533e087814905ca11a498f922aa99b34f4a1ac2732869532e05c80138026125aa64cf13298f02946d054bf946e3f9ca5f842904fe01ec02480391dde3a3408787970cc23f92a5fcfbf1ddd28de51b94bf298e106c21c83b11d923f046a98887280a3d7aa63d4a5297f52fc77754c5876212cca61d2a3287552fea5f8a36a9831c1ca455341883e4d02a5fc439076202946bc88871fc2511e20f9404a70342dc90a93c084a30034128532b8b46089c2bb85cf8b9e4e023cbc055044e1e5c33d4803900618424cac41f13293efe0528d78946f28dc7df8eeea50b0ca41154fbf883618247648fbf265528de51b928529563d72942d285295639b2995d0ad102e0984a23528588364a1251bcfdf023e0f0c7a48e8d07ae04441728a3705ee0bc433f82ff14770d1451d51e584ca184a0a9c15323ca42c49955253828600fe01f9252a97b46248b7537f884610546bc485b8f92216a8b0c5fb26fe4582a31c81f28c552ee13082671a9d52e64a081d712ad125e021814905ca0332082c105092d52de3f180b90f8a04aa8cec1c323394dd625c813f038617ec12e937522dd42460a882e5212201caa5ac26103b952ce0e1841928e91f5e036829b0fad52c61329408a95f0994a194c59a31204aa62bcc5918ae0c5a0c0c44b030152b61309430a95742b440b87e52953070c130930ea94f011ca1354a5808e123aa51cd2929434a146cc549f88224f42a4ec2e503c1526e20884191b35526668f91911a7d524e6a48d1f1a7e453c6a54cfd886610c46e04b5f8bf647d25aec1391a892bce5ae8af30b922d7a310c7110e3218849364cfb99f633f418b5153a926454c8e644e389c618caa2ac39f0ab606fa669c3bb28aa334aa4bc8930c75505ea0b9212a92b145c24950fd8d0e43f2a49c3ff07e647348be84f8817b11cc05e80eca37310948dc54918b862c8c1d580f4a91f04ac097800d07de093aa46c08323cd522e1c78362a913119c2318eb4a90f11a42339056845b08cc1168316a7bf0ef41dd856f08be4f7aa42c0970126396aa40c7d704320c5aa3fc11308ce28f2032c1db000e0194066546b812e024c78854678d561c7a9f4c09127d1498e212926509f61c44931543583864dda9f4d46728694ea625f815b275146be20e804102ae4fa438491aea8cf1984999c0912665512e12f8ed2a86b02a471c53339f824cca7c1c441097205cc7c154258e52142aa0cc2d905ba07e29fec56f28114a3611381dca383428437186af09f540960269423004601648e04fcda81e3b5226ac2d909a93f067e090b7102e14a4133928c9f8302a47e0904d14a53f0605280a9209a10747e68221046a3f047644fcd8cb64094054904d284a3bfc78a8fcd04ce10e4826841d075e50648cf844b27f93f36054904d286a396c133904d1f9950d6054904d04ce3c54020841d283250d42b783bd102e511e2949266a86b50d4054904d284a3bfc812843918d631b420e83af28864ff69fe8f0ea887013422590bf0046016c0ff82eb24f550f616193eaa86b02a482694350cb63c52a1ac41d015241341338ec9215a205c29486091f7e499aa12d025284a48c27e6cfcd1e1550ce987800d02554f4e0378091126d4826169839f0ccd41369e9865d2866482413385f9209950ce32d93d3a86a4094a19942524624eec054904b208a42dc407881b27a550d6a199025284a4eec9188267101a40949dd8041286210741d780a927fa4102a19d025284a4eec918880d0cca40949dd9209083a0ebc05493fd208d50c62fb8a10a09b01048cc857501524132a12c26728330a3c020841d1f55505e1bf9160a81b0db4379520984ce48229fec4b90286483a9a6c3292699434e86992c2a7b315f4a2f51eba3d64e528a7d3db229e46429e9d013287640ca9cac53b08a13e1e2be85751f0d4d862be8612a6831c144255327913207fa98fc8150f66035a98ec52910954a1e35d9286a61747f491552098bf24822961c5f70c1d4abe3838610a53f15f42ba8e74a53b184c1f48450a4f315f4a1990aca04b099c04880a90bf2409471f920980821c1c0a18f74a40f4f6c8f5c835228e45d6383884aa16b42d40df5025812240928b6d16d077942d608081baa04b099c32e9025015242d42fb8e3ca16b010420e8575077a205c29490b4a2c717dc8b850258152199471c4fc184ee50c27d5c143274a4c9a72ec05d079d334e72e84631cbd07ee25c946a80573f040158cd31f6d00ae0158fc103f602a47d741fb83f6334e054802a83f73f04015841d075e07ec79d90ad014a205c4078edd0fca206c669805d1f4250ec7d994192775334e66992d11f723ecc2fb928a83f73f04015841d008207ec73e919110321ea41338faa83f700ac1338fc1193e3274015841d0082029476e81fb0042016402d805d1f42))))) (q (q (q (ReplayFast.packedGroup 6 0x488427d45698ad216ea0b6c0b302d915ee0528d88899b11e4519416d82da118620d937e82db3efc7e094a2826314fc22840198b9a05b40249293110e004c21c83b10f0a00640988f2f1df23c949e084110bf6207440f8811104e20dc9ae84cd08a104c644385f7082a118409887cb0e16212c3078275285a3b12098c88708c210e41d8863b241900663c285cd02da012494988870026030421c83b102623be47928c7918ea00ec20880191da605bc171c9cd246900663c285cd02da012494980131df2104463d88871e4a10e431a920d10d609ec1f983f707f200644e6857a82631e142e6816d110e004c20a81310e860b8c3e5c8870e860ec442847439de65294766413184ca04c200cc235283201b49f5801b0032211c0fe91c905de03a442e808903920c3c9c290e10cca117439092a90d2e1d0c3804131876210e40b680130b9a221c02487850bee105413d82352832483409a886b07ea04c41f987cb0ade499c428d0ed10fd1f2e11a87af908e07f485f81c1051e50a2098cef318e200ec132920f233212e42b781311e411e162e6816d00924a4c443801308720ec477787af1e1a3c4c90684190c7704d445d45cd802605b41e187850f960f640548439078618d46a28d390b464f049c0841110f6208c40f8d471a6a224c3c68837009a09f40e893cd0bf6198c31d8d4b0b9a1d3c5f447cb8f961e1400980a90faf19846a347cb84ca004c3c280a9082a34fc90386651a951e16009816d078618d469e8eef1f823c4c3d7804d04fa1e1478883d903a2168ca4c47af802652c23c2c0131dde34f47e086611e2516fea188f3d0002504c43f41d1848a330c1d581fc802702cc0e8816d00924a4c443801308720ec47f094471fcd074605981d08ae709748ff4571a92e208a237c3ff09f507460098fbe82eb1074a4d40138166004c0b68049252605d40b68887146e533c7b2417588720ec486a920d10d609ec09a840f07ea0744a0281748263060409841758bf600ec21c83b119ba337c25b89cd02ea48fc4079043103a0ef40c093c10ade412411a813083a321ac1fa840f04f64354443803b08720ec466b8cd520764e0413293ef207212e411a903703024ff4098416f84ba10442fd803b02dd004e059801282df46743f087e521a21fe49ae83bd0d4e15cc2374131889601349f581fd108e00640e487d724f9004e00980a5299a354a009c01307c21074998918d02de367422585fb0cc2367c9e0881d0f821f7c097813102d600349a8919e82df10749df87c3103e50ec6cc401382de004c0b680a5078636841eb8d99022a198401d80550c6a367c9e0881d104a20443ce83bd00d215bc110801b27d60bbc9d1949082df09940b740138166004a0bac4b9243a4efa009c175298e09f400994dc82eb094c304828b016605be9c0841b1f8217ec01d816d08720ec46098c111b3e08d48c693ef09723674225816f051e467ca21856f233105be7e093811b3e106c9d2887f22ea19946d2416d82ea0744521816d02de15c42df8e651cb2104402a92110cc2398a2dfc16f02da290c0e881750ae20b9e02a803904ba0b9a2bdc80f248515c621c83b11caa3b4c2fd842904fe01ec03e8015026a3b1420880b9285619847678ed10896168c85f828f218505d60b681d1148605bc0ba94a51cb205d401c8055076209842df42e7876216fa0bace551d8a1054040857102ea0b9c7664175884e01f413281748ae3105412985711d9a48ac385931d102d15c6129841508720ec4040842702ea01e400a80b9027e50ac767844b052b0b0c85f4175899600dca04857b0ae23174630841508720ec409a80b9241e50ac25d84bd10a21f2c42f817510fe203c419917517e6153c2284175a12a42e440d93a528664f2c14a80fd02e913f620984fd106a4b92230cf2327023bca173d22b102e14a4171c70b04ca212a0e8c0b302db290ca5094bf03a2290ca498013021e00dc02a81490762322c6438f63278202e440e87af0f821e1406680cf22de04ac0e281c705ce0b8c23084bd02d952fe52194b180263b222dfc1c30b7d52860098e6c83a3290c0e89493a97e3d220e8ca43146e1984521816f03a23d9298fd3811e25294e2b794b0948705bc435842702c6483211bd31f077505bea498a5302de367c6948d3d021e168c1e18635023e0f6c6cc8a430b721a443408d7908fa51fa0b7d49314a619846bc93311af234a4a508d3c82db05bc0b68236a8c30cc4a30549984c62d2a529d4c92926526452993c1103a2044052841d1cb6464478554c9a932524c7e08661299152660528eef292753440549493016610446a293c1103a2044a4c54938166534405486350822524a954c44b2551534605994d0a9271994a4954df80ce076aa6ec0a51aa54b8620992e0a683105497091d32681518ea31943aa9ab224c8e254d3816634e2a68c0a91a71208621c848528761ca441088550a15004e51b94bf29a2004c0e880492526533e21c83b120761064a6941d18026074472d8f0d083211a40e180b90f1d074600994cf085209fc03e8135008e074420c8ea1021e1e5c330903883a3015490881d1008e043c17294d5102a1ecc33080d708d240e2a6ad22b232240aaa67c0471d4e533c81d401380aa011c1d888870026396ca65c1c304ba16fe05c87870fc24672009c427110e004c1f094cb04fe) (ReplayFast.packedGroup 6 0x49ca3fec2110ff943a620a90e88a1b00dc232850ca43b192c15252118c0a103250cc579044e2862900c13500f9464e8bb91932405183e3fc8a470fee14a4407860f099e0ee28f1c1eb16e131d619d85ef058e090a3fec20d00610d7e0e18a9106be0adc63a87fc8def1bdc39e51d7875e1064944516d808245b28d0c20f055542ae036844d215546762ad871709ed44f61fc92d8a1eb15f42bb8ff4a1e31f043ef9432a1db515c0e19189261d18f614b863ca1d7145c94744c98d221a2c264509b80724a32844c5f90386185c8d0824ea0f746248f3506d808e4f627e2c437298915ae2b58ed30af23be22b5c5750aee3b120e6c2170ad607327ddc1d71ce93e7e18682ff0475162620c858898ff17ec63f48898c9e22223ead4b50faa426a775c64f109d3a26388861d0e3249b2710c64f106135d67dd906d1aea02cc04e8eeb1c423f147448c4900563e7a836c0a91f75415e1bc83a29f8b3f147cf4cf5817212dc01b8cf4a00712e41e34fc5808a3f1423381131f764ffc5f9413d8172011409e90eb26b53fc615090889f7f17e49c44f87a3ce46241244b71865e25525add07b1f0e400a5abc2d9065e0c5a2ebc5d7244d2d56383870920ad2b5e1ac8b70900b13fc836880495ab43d48784ad395a62d5456a850916b52b4e5ab8ad30a062b5a5abc5050a0e2d5a5bcc35306962de27b1c223045239d260cc75118312cbe2128b2e8027062c00941538842054a651c3b11945212e20a884a9e8b1064a3d4f3d88264b92768c1a5285d0d8601b836096eb4f845ba4ced8aae33b2633c25526f11aa686a8c66863f1aa418f4eb1898a49d23afc4170ebd14ae225852a88b710648f141098212116a635c24b18d533760b78cdc911f10f44474801829e2002118c43d04611e6601b8798880f101c94a4e638bf64a8c9e04823a782168ca6a88229cbb1bdc2064d5b8a86118c20c84b723ae4c8c9af88488f2f00e43cb4bd7890a2f5a67ac46519ea1edc2864cf5882614fc9624ced897e4bea66ac44d199f022c97f922299830ec49174c9182b24832645c159240108961128419279d31fe2d18293218531de129943098d3117c96f45d58c8e175231ed00120fe168c2fb84390c79316e32583850e7d315e13c8f44989f1464152427184e201d2622cc451afa11946924c4588ce118c6954c25858e473a1c1c377070606f260cc7490e9e2f2260ad0591fe211a4758430b86161a5424942c5858a0cd4321464d9aee015c68542778c9a356a138c27704e23cda135c0751ac609ac6a74bfb8c9a01d42bb8d4e8c9b15d42bc8d5c847b0b1c11e45698c9a086c2b44b2f8e2e4932549c5f7083e4fea33ac4250ce92a469d287fb06bd0c7e18f80c905d109b613682731e6d0d5e597835715220d2c5494b898822500a081c10102060222402c80520b214c481a48058a6614ec8154457a0da4174816854520a9041e189931681bb041c06e84568e6b12fc39a913d1009146685f83830111144e28c851308192dd622393e296bf012c9714b338d5e1b8a327c7c90fce193a0b7c0a902dd1e3e1fe90be87a3017422383d082df0c2c0b78c4f013a2ff412586850d2a0b6c3c78c1d1d3a30548ed83d72366306423b8463170d1e3e0b7809d17fa309463e8c4f08220ebc21884b909fe1a5418582db182a124c3c7934917121214606478f85b20f741eb8c690cae48c46018c29051e070c12e8b5e88e3005452a42d598ee203a0b7c09d0d2a1a141258c870f1e311423f90d5189e0ebc16a82db016a2dd46268bfb1896315413f825d0cae2ccc62d847108c605ba5bad0d501722dd4646922b235a4dc25bac2db05b209741728b75165611a413f8ca4988b092c86a92d302ba31fc05a82db05b23134172813f15211e3e1258c87189e10441d78309060e0bf41858c450056319c64881c318ae02e43c78ced22ee1e6c00a8cf514aa04fc218942b19f51e3e05c84691ea21e3c0b588b3199d321e024888702b20b7a63fd32f18fd31f605a8c0498f302e40e187870f864dc263bd095291a4e92627ccc1049602d40548c971812312463b925725a6313c09a8657197202e46628413001e12dc21989fe98ef435412e8c8085bf1a1434a82d905be11dc0794c6984fa08d42c7801a98bf08949e74c49885243625ffc2dd05b2012c14081f8948704fc53640658bfa10949734009801201924e6c5bd0ca1209e1a68b00849702d4125809d1399092e41382fd06160b645ff8a43016631dc86a929304fe317c00a80330092070c52a8c49023a31f400c85fb18d248c4147825d05ca092c51787e100ce31d63e881da97ff02cc0548bfe948718244138a4318ce02cc62f4c678d261a1416e82d904f6012c42f85950401318e92e930e948702cca558c66946f070c85688170fca4c3a4e6c0b3185d217e13d804b10bd22ee0e18043293921ee1308c0290bf08d4a0c485180924a4a413c0b318c5177e2ef83d2903f0b6c40f8baf05b60b641a78b76903f0b6c5c147cb80821074131807326ee1e7c0068fa68f0b03b419880f28ebf108420e8fe08af7017422383b300da15ea3a1c05d088e0ecc03683dd0af739749c193f682db02cc00c816d0af518ee84a841f04ca1d7c4e6416d814a05b431d82651af252ac6a9803b182201749f085f7233215bc918943d255118ee6bc83af08c2367421e94208b9b)) (q (ReplayFast.packedGroup 6 0x5c00f923b072a23ce54b8a9d094e2a62476c8ed094e23ca0f2c23507b1005e4de81cf166e15ac0908087002e0abc073833103ca4a840f882c914d2178c1318daa83cb452c05f80e5166e15ac0908087002e441419882d9059e2ecc0f28a6f154929a65348a8511b629f2552caa514fd079611a81e52882489a5d9c847024a0e4c5d949bd817e0bbc1988bb5137a1b8a5dacb370242441454e4bb3846a339c1164aa5954a13541318c16966f06bc070816302c2190454dc42710d52836204946b1a2510266fa946b1a89048609083a587ba021a0e6c13528c206aa090c2cf081204d404380e7066219843328aa71536048407280db039a06d41c984f707ae1adc4aa871d00c243f20e6c135059e2a9c3328a0d1536198407383a506f60e5427b91cd0d6e1c7434684c30a4e08e40a181cd04ca2b4c09c8d4282430cc40904aa7a41a01dc072864095370cc43328a0d153630f41c984d5214e050c0a39120954b07240fe4a9b826a19f4179920d13ef050c0a38c1a937b0e7c09248e387ea100c27a41cd828607322b5d20d07361902204c2cf026a44142b5833101ce021c20483fb00d60f3409a84f5187a0e7c39085b38cc20f72043c087137a44144718087137a10241fd910501ce16cc0da839f09ea2a6c4d045b3859e021c4de806b002e441419889f70ad616cc4aa4a9b80d601b48a58143028e4bcc2a48d9a950f081c9a648db840e4a14194869f2695021e1988087024916ce90682c90cc2196c2d993d3015202949188eff00323c522d9c36524620f2c0598365298e05b46d143cb9a92006469d4365926e027404c8d3c810f0cc42d99105059e0b241799157241a0b4400b80e7036a0e4c0d4839f06ca021c1e588db1b9236d46d581470a822a9246dc14304c62a0a043c2f301ea211c0e4808709aa310c0488c2286cb0e7c91d839305e60b44167836501ea17cc0e486cd09a90d96330839f059e15bc1b288db150e373246dd33f209a02a47f543658cb619841c982c9059e0e2417088db06ca01d4998804127d20ef491790d109aa33ec41b8ce927b6337a1b2c70704f21844442918f02860d9246dc8db150e368246dca871b5a15245c545b38cfa1ac435d8a9b017e039416780e100ee19fc34182d1220a2a5446d84d5187a2a9c0da81a9073e196c2f985b30e7e085c9a38525218220144d14aa78cfa2a6c05f8017220a038407282cf00ee2a5446d84d5187a06a48538aa695370cc454d80e70d6e0cc40708b3696bb52ec03a4b37879a13da3b2c5090ec92ca613b8d80954f2a9c0a3809d1c8d2a9e0a390389537421c090d461036a0482543c265166127de0a18b5c93b7050c6c049af8e121c1c7fb4943a2224a1200bc5c32746170c1ee8016924f419482c8db1028e2a1a2b5c943135d007e1cf9260802f441449382d113ee29bc00f80e70b860e5400b85670d9a0cc435d82f522ae07dc0f482cf220a04941cf89db246a15ac0e849db8b860fec20484f52212250c4ed4a6f87264d12502ca6f0b922a9a4fbcb8f0b922c322b1c4fb0ac5117622e87010d2d0e560da9260802f441400f82cf124e0b4400b80e705b202fc07280e103fa48340e489eb17720e540da877f268a0e921cac2cf17521d3c54d8b99166e0e5425380711b610e561cf83950eee13dc55b49eb8d960dec26a49e786ee1b3410d84d4924f005c00f85c3220a039c198821f241a0b3c5da86bb16722a740388a9d173a0f341e58bad09a20d741328bbd0c4636da46dc393187915ae32b859487970f2c27b43cd836a04921e5c7772216188c9cb401785a2005a10fc0e1210d073609c8d46802f005c93041ab828604fc0a38d2a802f007c1c980170ade0cc416781ab0246211c2e180e503fa072426a86cf0d9a0f4c91f41ab803e0b3c42383930b860ff405f922707ba072426a86cd164502fe1988122804f0bd434180be802f15bc00f8017004e0b3c0fe401f81ce0cc416c8641276a0bcc9ce896f01c219f40e6801f004e0fec20481ab09f60f2c16883cd13ce0b241c9821f0b590f2e073896f039a0fec32080e1081213ec19893b503560bcc341939d05a2038407383cd13ce06d48a589270b9628144f589d709360f2c4fb43cd91f6172c46d41cd86620bcc340867d0c820384072896f273a4ed42e191051fea13540e68253079a15ac2dd865700ee098c5fd8bb68ad72eec5d98bb50b922c4a1e6c3310b8609020e6c3310b86090432080e106f20e4c1bb833105e61a044b7939d276a170c59485bd0b76292c1d980e101ca0b3c32b8077039a489c1e68b490b862fec2b580931c112ca61678b2915e548fe1ed8b229feb190407280e106624ed49ce80db220a25bc91f87fd042e0b3c7fa8bbb16532ce42e285cb16512b1e56385c714f1490e54c8a9d0e9e2a825ddcbbb06ba29b42e58a9c97772eec2e38b169feb0b3c5798bb795360d745db4217842e3fd291fc2d10766170c1ec928113a548d619882d90766017c9134ff5843a489a689c0a11b3d31c66da93331fe92ca653b8af506ba2ca2543c2790e162a1a55bcab71802053c60d4ab782ae05346384ab59ad6026c6894a5d94ba2adc55a8509157d2ade2838505156d297652f8a5d0a06299a853c05b0532021a5fcd235214e02bc5fc52359ac63e4404b8e0ea45f016c04343cb8796476a559c70b02aa11a4559522781ca) (q (ReplayFast.packedGroup 6 0x216441e85830cf211aa10bc06f014a087a108c0a701523ec2106c0ab015a327a0f4c8d11a69073612d8ad48353096456a41258112435a05bcc01180e02dc60940e5862a4f9206dcd6f044e3532030cd2b1d4202bc740402787ea1014319401f80b6022200bc331002e049418683a1036a06a40d7802700c2048c07384f7041e48bc10682110182039406d81cd003e051c0f487bb006107a61fa839b02862ad200fc01f0ffa1da447788d911fe23d447e88f10d4a133c25380fd091107369ce822f274501860928331002e0182013c331002e04940138061861a1ddc1d140278662005c092830d07461df41988017024a0c341d081af036a039c27b806107461d1c0d4818b220a07340138baf177a2b8458b84d1094e26f41cb88a1115643bc43189d10a9e154c27f8507042d009e0308331002e049418683a30e8e0e840d781a9036a062c88284d303d22eb44d689ab15be2c541cb82bb056e2ce45b4876d043208545df9227040a190417a849b03e61a0c5d28027047107a603084d30662005c092830d07461d1c1d081a9036a062c88281e916222b4425382050eda2c62102c6eb0a0e0dcc41441e989a60cc400b8125061a0e8c3a383a1035e06a40da818b040a44140f4821d134626841cb82bb056e2cd45b392a10eda279c10c821517522ec45d592270b9626941b9864105ea22840f9868310de22d401385ab266a0f0c284849917450e5e0a188051ad64c4c7ca8fb1013a00ac70b421da20a005c1988125061a0e8c1d0818b036a06a426981e90e8e129c4de88a1115643bc43189d10aa6153c27f85071f7a0cc400b8125061a0e8c1d081a9220a085e051876d174e04144598e4083d31d1c56e84a7137a22ac43185530a9e13fc3b68ae30a062b6c0828fbd1166028c72041cda20a039c5cf8331002e049418683a1036a039c8828b97220a039c5ce8331002e049418683a3074244140738b0f039a172c2e480e7066226744cd8b9917361aec10b82f4839b1a6c3a381a91312228445a8ad90eda2e8403fc50706e64cd2030c331002e049418683a1035e44140738a970662005c092830d074206bc0da81e900fe01841d181a9220a1db40e641f790c2153a0e6c7030d4a1d1c0738a5b15422a644798a9d06e607320f4c331002e049418683a1035e0e8c8828777153d01fe1988017024a0c343be83a280c3170c9d180610662005c092830d074206bc0d481b50746039c1cb89e7245e1ddc1e684f707f60e945358a7b14ae29c426784a701063902030c5c30662005c092830d07460e840d781b5062a441407386bb276a07a40fb82f501b64e8c00f80610eda1ddc03f821d07b623ea1d2c5cb158a2a2c5308aaf099e020c1d243fb95622b2454688ed14f2133c1d2c2b71c2d0e5e1cb8ac715850e5e1cb8a750b8a29da1cbc5c90b962b021cac3fd25f9087e10f80a701523b7210fcd37016a34f20e6c507072d049642e8395043e0e940e689eb220a490c09243978daa228454f88b52669049642e8395043e0fec00b8331024a0e5c6ba88f7014e36c247bc21f074a039c0e6910511e5217619883fb06220b6435889270dc51a9634f86a515910e960d788f6843f087c1d28427110e21724dec32925d90e9619883a525d6255492d87770e410e960e683fb06f20c441d289eb002e441407389bd074e06d40d789f7247623ca4fbc3a7035e039c54b83a7035e06d4502923b14ba2b245668a8f157a27dc3a7808320ba4eec7224a5da476297455f8a891576020c3a48e45182a51bc989866c94bb133c82c87550e962b2a502ca6714ca297c3a584cf20b127de55e8a650a0e2b324dec33105b20fec1888927873a049247dca05155123b65318083151921763208843809601e226ac5c30b7a2c8a237c1b5225d0f3655d8ab90b9629ca0e6c331079a073222ec3f308dd115e0a381391e4901fe17780db01ca0b64913885d080610143b4845c804f04d4a30864109aa009c0d5807f03ce00c41fe84030a4d07361fd8379074a005c22b813528c219040e6804b00f20fcc8cf8147100a432c09f80a31d41201609f8e8088af0fec1bc83a5002e0cc422b8147100a453405380b51b35201686d83f3233e16ce2d9867d813602d471a45b39c2e02747d8456b894e1d5482c44d587e60fdc2934457826a039c8e6919f0857221c86b43fb8662005c1d084d5220a06a40d781b5074627ac073842b0cfa0bd4a388143028e115c2b583fb194e026c61f456b8d9e221c27b8717184e301c144826f15a5115e60f888719d510aea3886c90d9e10aa1d2c9eb002e4414073833106ee190c1d084d5036a06a40d786cf0cfa1b24a3882f505460e941fd842b94ba23cc67243fb93ee4c4c015814719750e963bb84f683930a8c42182a4817f098c7d5408786ee086426a4017810e2cdc00b8395017e039c19882cf05a22a9c1ee83a50bc613dc4238954817f02fc0438395002e0fd41fd8b3701ce0cc4913842b05e648340e483a509ee10943bb871d21fa0e4c092442b966e10ac1678aa688572cdc1ca80e70d6e13dc00b8087074b16cc21540278662036c0134121900a115a00bc0170749007e47d88ed2295005e59b801712de039c198910502420b3c33283cd09ee196c33082f30cfe4e742b5812507261cfc54c8a9d003e1d543a78acc803f2a5c2538926802f039c8828121166e) (ReplayFast.packedGroup 6 0x1b5434983090c3a170433c803d043a05bc106820506120bf466e8c89003219843318cdb0482338c11388230b46336457a82c32775187610e820d00da00f4347868505b60b641d9844724620b24161861906ae3374331861d0c5246d438f4679843a184e0b78cc88913112c2ab817d23050876244803d043a199410682050d4a1aa400c86e51962331c309934119721e6c33c46e580321b94644931b284d1b9682686090d1e1a1416d94a7192a300c9a08c87191a1c74625815d0e0e04fc54f46a99956529c64246a5807a083410e866524620b2416186090d1e1a1416d82d90e3a186231dc44700ba4d242ed83d2891300f4102820d043a0b6442f8235091218ec35292310586006c2ea85e307a11a96309904d181918ee01e821d10be1184102820d091208d433285f705b210e4309904d182200ec8cc856f003630ac16193bb23d63072309c6131961087630486d50cce083401e86a5058648c434482050d261a3c34283070b2a08741ec824b0c764eec13d8745103e2f9c5f1863916d51a96304803d040a1b54347868505b60b64333821d0c76092c901839f0e46186231dc5f70c263f048b88c208c2702a4604421d843a32c2244c16d18d50e2e2e38fba841b083487d820d040a00f41c5866110be30ec6588cdd191217dc20d91f2871732c436a8689007a1a4c342830905fa0874370838b039e1224120861304fe336c2bc8af28c27087436a86668717087436a866704774354644421d840a00f43318cdb22c63372106c205007a20a4354820d013a30e2106c16f0bee08742be820c843b00ec8cc816e841b027461942058daa338410280a91851081636a8ce102de105401e86a9192617e486381c319ee4c3c33290b91a0221fc9fc40958e92271a01ec205193a025401e820506120bf411d855321aa1a92102c16f0c1208140158c36840b02d464b403d840a02d401e4205807a08141118c89196202540158bff0419025604d8c3a807b00f46268c9d02de18241258c970056321c04a403d8daa32740b786090cda32a434786850d2a030410e803d194a1c8c64b847f156500f6060816f0bee1054125843305b2156c05c813f007a109c01b838b1096220c3d88613265a237c63480d48c2705bc4308c970ade517a1c5c037084e04fc05c80c102de17dc20a870309ee13e422f84b1071621fc3d6861301aa15bc430932c871704fc84a916e807b04fc0b78609180a00f47ba870305122cea10ec0c10daa32740b78ca90bee092c34282fd05ba0b6c16c8135071632940ae821d180a457c2b780f5265a2caa1c5c13502de1c2c425887f058342e431d4205840a32740b7860911a21a3c342838b0dca087465287230e161fa210ecc9d02de1824125815d0511081646887470daa1a3c34282d9043a092c0b7818b0c120e2c16081cf0dca0a340ae81590e4623b43f488f30e161db43be877f035e069462a82e516122c1c5828a29159e12b410247e991da23dc58d46e585b62bba160c16f0c120b04662802b0146311a160c16f0c12105412585f7015e0a4c16080a30dc90b06304868f0d0a057439188ed05821fa48a393fb0c2632342b788608dcb2ff40158c0887170b6c4138b0b11ee0b6c16c8b0106b629b210ec6d519c21b9466e85f7043a23641c588fb104f0b6c16c882705b629b247dccdd0d1e1a1409a88ed0e46056c0ae8c1118a200f47ba438b843a0e2c63548d991b2087646886e519ba1b54335821d05b62c2c47bc2db0eee2c5a10ec5c30e8e0c1c17e82db0e1623cc3be877f074208742f18b0c843b0b6c16c8b0103160d6c5898b11162a29b410e81af095a28aa479c2db16151b9636a8ce111a2197c3728cda91db0b6c58b88d985b60b641a78b008dcb1b5432f86890d0a0c2418382fd05260a945768afd0c4e2bec2e286e515fd234636a8309060e0bf4336860902de338464e8ce3054a0a4c1d1838d15ed21760b78c9c903f4a7c5268cbe900b14c452346d5900a197432a86d4900b207c157855305fa0c24402881f055e090c42e88611ec62344058816f055e0c1c17e82d9074623646718c6b191231241c68c5105ca2c0a46cc2fd060e0e8c347868505b60b6438e88d891a3234440f48d9850a1862468c805055e1824338485d855e0bf4184824310ba1a4c3428bff0b35217634286930b29207e40f885d19392186025942290bb207c402865719b633742fc91711961207e40286930d1e0c24183824b02de1824338881f10524aec2268a55053a1d0402e85bd0ca217d40b78415015230ac60e8c0d08624e546518832905302740548bfc903f20140b786090ce21aa440f816f013a31048638c32903f05bc30486850d1e19c4125871d0d261aa418483072576113452a8a4f053a1d0400a805d0b7a19441fc807b00f20b3c0d3881f02de20a48638cf90a7633c2414cc8f0a763252402c65b0ca61b5636a87fd993a30dc0158c968dab02d404d8c3b0d4b00ac6584679882a32ac6638cbd076210bc2fc853b0b5712e452345538aa630140548c9c8aa708340578c7c841b029c60840b7841a02da269c4d31a3e52146e844d389a6340c0508d2889a752140568dd88913487c2ce446b86f61d021b2d3d306c90fee225801e879b35f40a08d24874b00ac86b420d841a31940578c6c873715f469a4397813a385a10ed30710c2154a10cc8a91146)))) (q (q (ReplayFast.packedGroup 6 0x38220eecf511d7d02560ee809485471d143c041e58b4615c49e041dd83ba2d0c3a48b4083bb1d443a68b60812b2d945a2875716c500fe01f8df707ea00740ee80950c42217a0eec03f1bee379c1378005074e10141db83fd076607741d0830d06ea0ddc0f28df90526258a0eecde703ba00fc6fb80051bd20ecc6f58405076e0ff418082ff054607946fc85bf052637d42f1896683cb19642de876d0ca1077601f8df7000a07740f28de50f4a09d44ab86211bce0e8419a822312651e960ee800506ea269a0eec03f1bee00146f4802f003a15f42ba8de51bea07743d281fd03fe21041968de707420dd41bb8963052621823d2cde9007e37dc2ba8df50afa37940028335046a0e841ba86178bde26620eecde9007e37dc2ba8df50afa379400281dd046a0e9a0eec005005e00740fe8841074d00fe49b80051bd2220c13f82811bce0e9c6f28ded0822317c3d240059bda37a40028de5007e52ac6fb403f83ba379c00e803f2526341201fc0051bca070c30b8de9008e10441de88190f5200fc12f8073069a42a20eecde9007e185c0028de5008e10441de82bf102e1f4c13481dc8c2f37a40028de5007e15f42bc8df71bea197c3308dfb071a379a002c03f03ca21544208de7000a029c682400584a615bc6f482811bee17e48cc8253050237dc4208de7071a37ec30b8de9186230bc002919b0b2222e46fa40059bd201146e880051bee106c2b78403076e19fc2ca8def11a21f8486883b908be118ca268df091a3428c430c6591bf1185e6f4841b0bf215bc1db83b5186230bc38186b328be185c34b800310fe1c3c84a93711be1210613e827b012a34120f2c92d1a0a21840f2884091730ae4956488387ea007403d41e5805e00741d9827b129a07940fe4861925a34141fa801d2581215600e892d283a341204ad3331bd100fe01f8df7012a1884420cde7016a37b2310c8411bd1025601f8df707ea00744308948807f00fc4a4809504ae379a04ac0950cc237d204ac6570b860ecc6f583b7012a37e201fc621007d02562dc80948c43100c1fa83b500520ff46188c2f0c4237c442a89b710f71ad423b48559bd2118c6f7470d8e1a1c4c8cd47a58cbe37d201fc03f076637ac1db86550cbe37e42dc8df5012b168c4e0403f9bf6215438387091bee37c401f8de7074e0e3443d809506b623a43d2828102be37941728dd08f4b34140538de6812b37ec01f8de7071a0e9c4cb8dfb007e379c1c683a712fe21ec12988550e1237c43838df71bd2100c1fa83b7076a21746828041083a1e9409a815109f6374423a923b21ee025242ec281273a217243dcdfb007e379c1c683a710aa1c246f8894904b20d64682897f132e4b541f4885d8fe2025604a89c2807f37ec42a87071bee37a41d98deb076e00fc32b86611bf216e46fa85a312b20d4c1ac89c1131a26a41ba90b2807f094c13f827d1a0a379420e93e92426070c2bc881921521ea41ad803e90ab37a420183b710aa217412988411bee09fc13e8d051bca010420e93e92426070c2e185791032424450b916d0f5237442cd8df1007e04d4932485d87ea00744ae885d1bee218613c885f80f6341242ec3b31bd60edc32b86611bf237d42dc85a3143d21566fd8de7074e0e344e248419f823414129827b146e379241cc4b30e0a497a414d22b101e42548c048278de245f2411c30d05fe090a410ca59103f0d0c53f47fd8af2077228fc51f21791fa610586390d8d190607086408fbb081c15a822a8c1f0ebc209860e8f73104c3b2c5310966291a286c0b90a191a9610f82170166359a0f4c6a503d11b961578ef90dca00ac6fb46e581463c4a370d3b3235a116a36ac5a317d11aa614892ac89bb106c38591cb08c61372067c5f904ca1f72003c467022600e48c88237102a20640e987b30f3a033c00380688d4b099ca2544e9a73242da270c4e909c11a4e34f849d0eca210436c468986721b8207ac3330d6203d49ce46858d5e4d9231bc19d06da1d4c08b872f116a1ee2284c50906e61d9499a884511710fa635893a0878b12141f783e307d214dc34288550a1618dc5fa92bf07891a161f1883917e919e629c88208c3b10d42198d1a8b2f139423b43e78bf610e441843df8972398a16ec23500350b6e09f841b075e1c2c1ef930a8483107412f93d0847716841f3421d993a05bc30487fc841b06b4044403d807a087412c8241041a182442e421d84820874304816f0476304210ec20d007a1874304816f04aa3272106c03d041a0874304816f04ba322210ec20d007a337416d867905ba1a14349859719ba094c34786950496480c40f821d190e11fc391826118963234385846917ed19e61068cdd007a18741338c028c3b00f41308cdc85b73374106803d05b6199432d8cdd041a00f4129861d0496480c10e8c8704ea324c64a8c4b26ce323230eccdd041a00f416ec26119110b6e13c887a843b09d4640420d807a094c16e82d9041a196c332866110be08d466e81f9003600cc2b78461043a30a46048c2b077a1c1c869421d9f820872106c2410cae1a24106424199ba099401e421d84ce3022106c1cf05b6182432b816f19c2336c11d8c11041a33241ee83d121f108361e185a307b22e3a102c05d088e514201ec61d0cf21b5418486930b82083401e821d02de081466e866104fa336c1ec9096841b) (ReplayFast.packedGroup 6 0x293635d90f6948329044ad4a05940a24ea520ca2306a6270a326c62707660edc2dc801d004a0ff41649293217e22e43268a2893d70edc017801d26121ab42cd4633876619841db86570b7227ac31983b314570f544ea464d84c619324f5c01d252622e66c08fe50766098c4f589bd07b22532319c657080a0fd452088b90c6626f451548b98cc229043158a4d117129461ea89d2949b00bc00e83b303fa0f6487f8a4993a617144ec4a41803a4a4a45cca4112ae098c45c4a41876617142e383d913b222444924a35812235e2515c3b30c9a28ac2d18fd1012e388a515cfe9012e38ba4fbc9f7143d19361d98d771b0a19346854a2992b625642e4891a8c9b19342fd82970b46133a502c9230eae24e24fbca1d0eae27024f5c0971c55279e04f83b30bd20b441ec89df936a27643ab89dc925b027468548b984ba353a1efc9870ea6264a04fc09f07be24b445c49d18d6e07fa4dec02507fa0a52496c0a90166352a45cc09f07be36940528f16813f22e44de9051125a0fd400e807b04a6027c4358a371ed1027e45c89bd07be3c5c4968d750056027c71f49bd91720f7c78b801d252602c46ba499b803a4a4c1d349958d7a0bda4bdc4e712ab038c23c492d9fd622e600e80b51aea4a4c05a8d7507be0fd400e807b10d6094c45c80b31e6a28dc76b48b981663bf21efc3df1fd622e41d983df1fba01547f5842f12aa35d41fa83ad003a45dc86c886b25263fec74c8f57132a401a1efc9551aea0fd400e83b3125a0f7c8bb807b10d64a4c390825313360f6409389dd13a61c2c5ad85791f150f7e496897b082225546ba83ad004a0ecc4de8dc91b2e10bc04e8d1d25a229546e183df1b9d26f6054897a933741cc51b8f7a925b25ec1fa89bd21b200748bb899b013a24b24dec5c312aa35d44bd899b27d226ae04e8d1c93431af423e499b92aa00f46ba83f5005e007401283fd011242fc0bb828f13360b0c163807b134247244d593b903fa0cc42f188c900ce24924d5cf43209a503c6b049a199fe3f04616499b92aa19846ba497ba06a25ec6d283b3202a0ed401289a10b860f54048899b1c7d26861d9901512f636944aa8d75076a00949f483d713374b44520904692f725546ba83f5003a45dc86c886b252640fc7558f6920a21b862be86e092ab0fd400e80a7016a36947f5917721b240fc4148eaa86bf070c1af82bf0572076c9d287ce925b378c7268829827e20a2493c9e513da23ee1da83b3095a1284465934713c523de359859491e7112c03684c7242123b613093f48993113497f808b2776424c26489cc91bf13cc07484f891b302d46b748d1a782363a45cc0a91b0d226e218939490bf3aac2998ea282a305440a28e9086ab10649ab414d86aa05340a781491a551fce0538fb08fb3029c7c8445b88324c8422d47738ee61a223c8c53f17951e0626285d08ec3119c7504677813a345a317cf9d05230a4471745d5a73a03c22b5c3af082220c22b3c62b0ede1c82267c439223511ee37786ab0ec21c7222ac777065a0df6164864286ab4f7468f81551a8107ce37a872283cf28d425484ad16a506764bb875712e9064e3b182a8831b0de41bb919e823b127c07d8be4822f042ca4a40e181ce2f1c5f680e117de045c556834d172a2df437a86b70eea443208bcbed178e039c0708bef09da1dd488c40ff8c5e465a07cc74722310386193875706aa0d3c5568b7d172a038452480ff164e0cbc9b781eb01d20bcc5e9867f12f60d1c4558aeb0f2203e207fc32701fe2f9c35d81f505ee03a45e9897b11561e441a18aeb01f303e40c6811681ff03fc17f90e081ff2694456880b11561e4445487d90b960c9c07f8b6f06d20ad43ee8391039e06341798aeb0cfe0d1a07fc32706860df4575834501f2063433f847a81c327844ef81b10662038432081f303ce03fc08e40e797da2f1c193819316fa039c45487d9033a0cc422a8b5125422f9c2678bef06aa2ab45ca80e122ae4dbc320867f164e073c2e587dd25062dba267c33125422f9c19391e312aa2c9c0e785cb10bd11560ce819316fa2f1c1a9835117de4bac556419d833a2c9c0338a48833b2f845e38a49033a2fb40c98b7d01ce22ac3c8832f08aa07ac5a8832706a60d4444d8bef155a2bac35b80f908f7045c17a445583262df41978be1178e29240ce8bed095a1d6c17882f312aa1af45f7878117a6133c2b58cd11e3d039e5e38be10eb60c9c9768bd301ce2924256819d0db21a6c34e8bef17ce1154593832f03e2255222ac3270db21a745f3869b17de1b7433b86bd05b21b042e48beb0d9a17542b38b6f0fe603ec5ed845511721a5a073cbc7064e2f843ad92ed01ce2f4a0c9cbed178e2f843ad8327069a0d3c5568bef172a48dc9278b6f15d6064c23d88ad10162182403c4ef14a111ee40392ed050e29245e984a101c613bc35a847a91370d4c44d8bee822f0304074811709562f4a461c43321d122e637a8b949137493c5ca486185720da41c842cb866a0b2c1d1447b88f611545ed485f8fba2e5491b8b6e80bf017c1e9483f907e023a42ac0cb018e230a0fbc1f70db116a6a2485a890830cb41d141198232005a3d2c5e307a91256239847509291d167fb90f51e9919ce02a811300d1161602385f904c228422c0c5810ce61612310c0470ff907360e681a98352226c6ae45718106)) (q (ReplayFast.packedGroup 6 0x194c53a82a7132e50041a1801e804f0bf406f823d0c66027c7cc858d10f6009c3298f9114e2073c53789c5137e075c4bf939d150a2a846b1885d90ba265a550c02507fa2ab2537c633047a3e643298aa106ee0dd422a8a6e95431634319823d1f3229c406f865310820e8c18082a508aa18bc4b881d712c129c6319858d07ea21ec2028f3723f2297a43dc58d0c660bf406f887b0c5626fc110802f003a07f44a481d51e6d21ee2c680df044218cc017801d0c5607f479b896f03a752e40e981d5131516363118633047a3e642c6809f076e0ed443d85e1148243dc4cc487b8c6608f42f18f9885fb08f4319809f07120bf443d8f9914e22a2e2f185e113bd29c6319887b05fa10141fa8f9114e247e452e4a718c66027c17e802701be08845388aa1273a2a9c5118a8b0fe226c2556c0970112383a553c09f0eae2a3c552c7f113592a8604f89910e9a29ce4c987f112f91d663ac875b1445279e4f38a230eb6282243dc2bf01bd0bf611e8633013e0bf41c68f9885fb18cc04f82fd10f60b6435b8a7323361bbc37a89ad151b1d444d94a73871a326243dc633013e29cc06f82210b1e0bf4319809f080a0fd41db802907fa29641c68c991e6e44fc7ca83b51f261504546887b003a0ed401683b301e203cc9a381b1140e249c54fc49d13e52a367c98f9508f22a3473c42fd81be0884319809f080a0fd41db801d076a00a41fe802d0d921aac850923b228a0bf42c7913f08ee03c41c68f951f2639e479b8a8d88ca0b944c1458f805e00742c781fe84db09b44974a73871a325a136c75325e224f206fca7301be428417e833d151a248206fca7301be4bc404f878f04da2a7c49c85ef13b12a7e3a8893d153b17bc4f0426d84da1e3c4918a998bde26d22cbc6b50b2d29ce136878f013e29cc2f68a978bde277a547ca250e9a288a539c26d0f1e027c50283078bd6249206fc26d0f1e18cc04f802507fa0c1c491891d01be24ec5398759125e194c99d8a8e81bf027c319878f04da0c1c49180df005e18ac311891b01ea0d2c48f40df923a248c01283fd140a24e43ad8751125e24f406f8653151f023c3174a8d8d9210141fa83b700520ff437a913f28cd2a2e3ab87510c56289a544c38705512a1604f89c513861d243aa89c7267626ea183c26d0f1e18cc04f83070ca617b432684550c5d29d601283fd12ca42fc317c62f052e0a4c70743078c660c1c53a8f9f10c929d6183826d14e929f6315807a94eb2dc43158a7494f3020c7074a75928e265c1a5897c860f18cc1fa801d060e0a0403d4a6f9c1e3e7414b896294b30e341c78ed8860f115486b426d8f1e18cc202840307ea0ed4136833514b20e8c3218311060e0dec1ba84550e02161c7cf91f921ad296613683350c660e8c319802507fa0ddc1bc808f0c560fd400e829180f6435a136c78f0c660edc017801d0766296413686530c56188c48d893303fa25bc48f81d91e6e0e8c18685c1052109b652c8633065a0fd400e862b12364ee41364a598f1e027c49d865314b224e43a4893d06f61cfc37d892094b31e3c31986530bb20ce449a83a30c861cdc148891d127a18e47ce49e78eae1d64503478f847a18cc7cc80b51fc91156012878e856325dc4bc874912e90a4649a802507fa0ddc1bd8379123a24f41ca808f0c720a4211ec6330b86279c5378a590c56188c11e83b7005e00741d98a1d1426256c2dc82130c8e24e40fe897503aa0ac479b423d94b2188c315803d13ce170c319840507ea0edc017801d00520ff41d98a750b9608f436586ef227e441c100845514ef19142dc445587ea00741368958847b188c315809f14f21d4453b8a7d126a08f41ca866e847b0cd4017801d08aa080411e4a7d876e0ecc2de8a7b8602433253cc3b707662884109893c94ef0edc1d989c10426248a53ac623013e0edc1d98a0f0b7216f43228301061a286c1d18751137d29661d985c3076e279c5378a7514ee16e43228a59013d29de1d98a1d0b96283c3d289d494eb29bc4f385c3013e29d450e89f7143e24d43a49127144129d61db83b30b720edc1d982130c8a24e449d8749127929be2e183b7076629bc2de83010dcd29ce49d874d127929c61c6834f1e6e285c0eb893a94df170c44c89e7131a29bc31586ab12b21dcc1a589c094df170c4f3809f143e29bc510874d21922702537c9e7143e170c3198a6f0e6e2702537c899069e2632536c515092129ae3658a698dde466a531c9c30b8a26fa4f3c9e70b860ecc53183d51491299e1a7898094cb0b14893839494c7102c4f385c30766298c2e38a5094c7170c52dd4411249279e2e18633013e0fd400e802507fa189c31189e713d601ec52d893b12721d2449e866f17f2298632590be94b7170c1d983d51499295e0648e6a949b17244ec49e794ae279c2f486230c6600941fe90d5149a192c52d4a5f9f2229760548d6294b7170c04f83b314b30f645204a578c66279c2f486230c4e168404f840507ea00741fe8a570ca20b1404a826d80f609b46b182691a9d295e1fa801d004a0ff4325807b149b42fc5fc4a4193b227743a489e093cf170c319866e8c9b06744b246338cc218cc31189e70c66188c31386610cae027c4f5864d148229344a4875712b929361db83b514ae26c44e2834b0ea226445268a2694af0edc1da835906a61d244bf8997138e) (q (ReplayFast.packedGroup 6 0xba4236c2fd13b9040610c8187058a064c013809f08da04042af858f0815157e502855f142e1d5c509455f8bca049a236c3b709da11b44268a010eb6284a236c58f14021d4c23d8a1a8203086404f8101142e1d5c509840b93a60bf61d985eb07a90406013809f0b1e01d408082718e0e288a080c09f004e08642c78221058a1d5c4c881010696257210cc193004e027c1db82710432167409386b315150866138818709960b140c983b7076626fc17489c509da13bc4dd89b70d4e102c4919135112227044e18a63094e0bf44bf92f91146086441e82e508d9102e0c989bf03260b140c382e9138a13bc4db86a709da26ec13884cb05fa25fc0eb840b1386129c2e5855e8817064c17489c5004e1aac38e86f5132d0bf60c98027013e1adc9ce871d13861bbc3a789c684e3064c013809f05fa09c44e242fd85fa061c26582c5032613b427789bb136e064c4df81cf005e00742058587138643fc99345878d4e064c013809f0e9e129c4e386ef079a1c744e086b70b8a25fc2afc21925f1102e0c989bf0d4e073c013809f0b86102c4e1874f094e271c10c86ef25f21c7435b897e881717ac4da42fd830e0b140c98027013e0edc17e84ed0d661c744dd85950dde271c3a785e113850bf60c989c505d3009c04f82718e0e01d20c3c193004e061c2c387211389061e013809f135e061a0d8c3b5076629b20c3c0270e42102c1628193013e061c22a82e90362296413d816483631d6450481b104e10ba60e78a23064e1d6450483b7076607ac0f79135059a264450b89f70d4217142b2858310da20bc3c988a305d229641c680c103623e5423c82fd13dd1156013807504ca25720c3c02707ea00740c382ab88aa25720c3c09f14461d445138759141200941fe8101059a061c1c2864b041e4cec04482aa830f027c08082cd14461d445138759141200941fe819d030e069c85f8917057229e20c3c1930c66001448b851b0abd040604f8a230ea2289c3ac8a090326009c2ea88d5036218cc336819d000a245c1c381010a36061a336c2c3050918ce01283fd011242fc325933a8bab019c49d458d8c821634138c271127516361fa936f059a0a3486c8a5888171634205939d081617542f889dc8bab2644013858f142e24ec0eb85d5067e1b9c317c5eb13b917561da85d50be71abc23b45d591aa007401689ef0baa295a2c7c3b70b1d102e01383b70816178e35685e10b29164687b89b0881700bc00e923b081607fa2c7c6ad0b391636013872088ab01ec5ae42c588aa0b122c3c027135e027a002c18f0106001222ac19311d2027c22a88fd0ea2160648087f111cd11560c988e908aa009c04f858111ea1d4c23d89008b03064c47484550ee222fc27288ef005a0074076840307ea0ed41d991c124760c0c47091db019223c424f8e8e88ab027c20183f5003a0ed401688ff09f61d5c47e868524761abc1bbc0eb08f90b16013809f0e4226bc47f42b1805e007435989d084e3019c46a41938326084c0c98271074d0a16325866c84e300941fe82c904d742fc1b2421387ea007403d820d859e0e9a0c9c20d004e064c19c85d904260b3c39b8643072a19b2109c20d032617ac013888303ea25320c9c26b1106009c04f827108aa037c1648377058a190c19693b90426256c4a9874f0326192c4af427184d6220c1068027013e09c4168865b072607d44ad891b0326254c0da80671181064e3a7875512be064c4ae427184d6220c5fc426b804e0074167826b0e4245dc144426b859e00f41068027013e0fd4017801d076a19b413581ad0d960dec89383a310820c0c19b828921b245dc14281ff0b22466c23f8739266e04845aa8a0884d70fd400e81b301be01e45fc421384e209aa106c027013e0fd400e807504260b3c03d81f5041a0ce4896870712b9083610983f5003a0b3c03d82c9004a0ff485f802703ea44e4106895b14520ac44af83cd876e0ecc53b42b1804e083410982cf07ea007403d81f51236027c1db87490e9e25744a993ab11ba276c2e588f712ad08f61d3809f07ea007403c917722821c840d64213804e19c2106c3b70766084c53282d10cd107d6132937c82a305441e64027804e1e3a0d6c1ad03ea282c3a48a0883eb1d3c3aa8a26835b288c512874b140d037e01283fd0419009e0d685810ca607d4319809f004e0cb41d1864306f6115431782b0804f18cc0fa8a7b035a194c01e80270bc6037c11e82ab0c5e259a11ec40508060ed4188837b06ea1c042c340df8c6607d453d86530b19009e06f82210b1e194c31981f514f6009c11e858da6aa115211ec2a70c5e25c44b081d71e92028c6ff41ad8ca600f40fa802701be0884319809f08060fd401483fd0c56188c11e896f03a6320c7a48f551d120e9c53d8f4d0a8a009412b829312a624fc0d68377039116060fa83390ca618cc1d1864306ea1154317896285fb032423286db11a50a0615d8948847b00bc00e938e83eb0bf401381f504ae25220fac63305020a0c17e802701be07d415b896483eb08f40e7860905fa16340fa89bf0b02219c43780df0c6621744e0889d0c6a19bc2c681f501be08841d9923b07ae17ca42ec3b70766191c841458d81be0884017801d0b1a189c0ff458d850218cc141428185fa037c11e8633013e18ac4e2828110ba25fa140c627137e0a041fe81d71cea) (ReplayFast.packedGroup 6 0x155439a42d782861f2a0b6c18b02d90ad6208914e856300e48de42ab808a45aa103c3b123d103f6131937681eb03f407a802507fa084c103426b87660f5a109c2c9042609aa103c0fd01ea0e9a0e9c2c9074d06c603388c8830f074c499891f03b2246a080c207041225ca07ec38b013e086407a89c30eaa26ec2b08219013e270c3aa89bb020225fc19082d7023a271c27f85150a3626e4486899701fa08644e186c1013e04744e383b7076a1bec87b838118b618d4322864d13ee0dbc105878905f621cc422930325de26fc35c89b68203047410c89c7076e0ed4155821901ea48ec4e1869b013e1d544dd810108060fd435e85628203086404f811d138e0ecc08089b713be06c44dc82b10cfe1aec0c389bf121a03f41ea82191386127404f811d138e170c2f78a0506521b6c45788a109fe21bc27a873c85630edc1da82aba1ee265a080c3b501d2139c080422b867e26d42f586e681eb086407a81ad823a0ac44e340f5835a047420183f501ea0ad40d984fb036600b400e81b501da0fd403c81ab0b0103d608e80f506f60dd44d940f581ea06b419c83a281eb06b419c811d08060fd4017801d005a0d1c16782d1110603d411582ab166603c4279816685570df43f8895f06ba2402115c2cf072606bc1e641ad813e0dcc3aa822b05560e4c16781ad03660f36870837d928e0d7447341ad835a1fc44d142ab8556027a115c09f0556027c1b98755079a08ac4d183f5003a06cc03c837c8457047420581b304562402205c09f0fe206b21e6d105023a26cc1bd884106b625f21bec0df21ad0dce08e8aa514490c7603388d284570dec845411d823a027c39383b307ae290208ec38b229227741a3840b0716452404f874b023a273c15a89c8823b027c3a5838b06721b0c1da83b3139e43242e185d90bda275449282092476260416b831d03ae04744e591db0ed243ac07b88c9121e0c7c1b987ea823b075c18e8209013e1d2c4e7837d0fb6047411588c9055e11ba1bec8750fd20df44b3411d8f7a0d6408e894d031608321c5c21905fa26d210cc09f04321c9c3a6846d087508661c4809f0432289c1c58a2309ca285c2c785c30b8a0f344fb458f8432289c04f838b13ce0e24511832709ca285c4ef81b113f61a741da83b30b1e192c27a864d10ea21bc3ed88a10db6129424e83d511aa27bc2f78897140a26440eb87dc8b1f08645138381136113d631a864b0c8a19344fb820b0d8d139604f83890716277c1d987a4871708641c589dd0bce510215ac01d076a00b434286af16660ad41998376871708643178219144e139450f889913ba17c44c88a17005e007449d81ff071513962ec83cc868f0b142f485e113d50b163138270856b0ed427385f284332a9c17e89e105fa06763f8899883270edc1d989d5226a24920c3c38721e5040635e847e818b21544c180c51195009e0138101026a0fd400e8079027e050c6924027830e009c0808135003a00b4079868501d5061e91d8027804e26b40c38193013e1d5c01389b08327009c0c98996830f0d1c1624027820204d40c98027013e007401687f107ca0ad421d86f5030e1c6c079821903390ad604f81930fe20f940808135004e007401689c3138e1d244e286f5030e1c6c4bf80f305690f962c783e488772a3c3ab8751144d0d1e01381870326027c4cb82d90d6e29ac54642c5820204d40c9809f003a00b41d982c501e603ac35a93b1068e139421d858f08ef1b2c3778455807a466a21dc9b9137612843a78cb5196e29a44e34347820204d400e802d01e60ba635a83b508ed0b160c98027043225fc15ac721013e064c08082b1138e1d3c4dd84e5136e032c4cb92370dea00941fe8347027224340478e591bae155c0b98e9285631fc44cb4219813e0ed43a882190d6a11f210cc0270e42040409a809f08060fd427a8219071e0d3472c899312fa155c881421983de1fc44be80cb133907be4f880cb132506761a6898e830f1adc8ad41018326009c04f8403005e007416281870432040417482b5033a07bc27684ef0b1e1b2c377803d2336442c1588201046a17520f7c02f003a2a5c54581fe833b0ad41748219004e0edc2c885950d6606744c7834f14450676013809f05d2064c2c883b70b2a1acc03a821913ce19fc34c90df0ade04040e783b30eae1d4422a89ef144e094c0f783cd18b61844502863313ee067443f82bf0b922a1c40d8fd71c56127421d45d594b24bec14445918202007415a802f03fe080401382cd0ce116361db93ae856b009c04f82e903260b140c38219056a0aae1d983d713bd09c61db85e2820304049ce81010432061c1628027013e0fd400e82710eae0ad42c682aa856b0ad404f4271820208640c382c5004e027c13882b589da1adc889858e84e3027c013827100e90406013809f05d20ad403a827105d204042b782b5058a061c04f821913ce139c35f83b7076a1d5c3a88591144d0ad604f821905d20b140c384ed09de040415a875b154a163a15ac03d013e163c36586ef23361a64978898713ca281c4b685d5125e075c2e582b5150e12ac24e88cf0ed227ca2eac3b32672273a2c7c58f14161d44503458f8eb61d4c5124587925e1d6c49c455f925e1d4c49e42e985d21aac162818709da0864013809f0abe1a3c38e455f8d561b248cd847b0dea268c3a989b285d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc4ea85bd13320c341a242db8202160c2cd865904d6175401582db1f720a9c22989668bab0fd400e802507fa3e448b481b1015202cc0448d63055a3b6216dc3f5003a040486b809d0166387c01f85f722ee436470b82db1ba9166e7cc8fb50056027470d43a186f20074016832d05e60bc41d08ed10d7a0464076458d81663b822c1cf9b1f6e00ac04e8e1c8ac700ac70f451f8082492228dc6a10641142679b8f3f1e8a39a2256c3b70b3643542ca44ab816a026c71d44a581623bba229c2970526384a1bac0991c25066604e8e108143066405089dc86e30c0c1898242800b26ec4b6800512210da64938369095612a45034369919e146c469419b86d223340cd88ca86d30da40cd84a313c90da64f984a913c506b61b481ad13e612b44fc4369919e234c25088cc86cf100c1da83fd076612448ed810b0a4d0c8619087ed050d08be1da83b3021612620d6c4a50946281a0cdc49f0936233a050c0a107660f540cd822f020202844da8727035a0cbc53342ad834601e2117c1010142066c3938335035906be52489d4835b0edc1d99135080a00941fe823f0486083c85f865121ae4354335419b801202841d9819b0eda06ba0cdc0090142066c0d6876b288226d40cf89ce835b0ecc0d7419b833602841d981ad035f0f544f041ad81420ecc1ea82ad00121d9c3a380a1044204041fa801d21ae064c4da896713b201ec15c836922fe29242ea419b820200941fe90bf041e066428f89e083330284a2040e181c206640cd89ba81c3231c0cf88ce814302840d680e100121db454e40e1814206b430b85ef066a17b408080e100121db43bf90d706ea0e84004874708060fd400e83b507fa0ecc03c90d922ee3b440d792f70a4e19fc23f8491147e0dc2070c1ad0012197c08080e0835b17bc4ee40e1804a0ff485f8519239e19640158026814317942f685c302020fd400e802507fa06b43a3865f0cb208bc050807b039a255c4ad89490d3a0c9c36b88ad101603841078c4f054d038600e83f500f600941fe90bf127e2fe4986857d0ac502860d68659020200941fe80a1217e14648e740a181422a6408082b9035a19642f7858c8143160c54c822f035a196432f87470bca17b42f785c3044204040c989dd13b2274c3628509064e159436b88a1115a202c1b3819f031e06540cc89cf121e23ac464876b12f617642c780e1139202844e586eb08a630d43ca45d99f2215f47db4367864e175443083672342259a2eac3270722202445286d70d361a7450b4591a22e0e422c7c3b50766470a2c1c22f035a197c2f781010b1e160c4da458f80563d2405a8f368b07160c11781ad0cb2197c3a385ed0bde04044ec85ed0a12170c19386d7115a202c2f785630b1b0a9c4b34583845e06b432c865f0e8e17942f685c3076e0ecc89a8101143e288c50b8565064e1a7436b88a9115a216440585830056158c15389768ac70ae44308f3b014237f2117c1ad0cb21d1c2f285ed0b860edc1d99135020208bc2c681eb0ac6163c2c885d5143e288c4c88bf111420a9c4d8886f12ee1fc43f48a268bab1a8c1a7898d131e0c9c36b82a71142258443787e914e516460d687470202270c4e0897f17e22284153899710de25943f887e9138d163e080802507fa313c85f458d839e06b432f85e50bda17bc2e183b7076644d408083f5003a01ec86b802b00ea274c0d687470b1a25644ad895d1292159434d83272686160a2c6c60d13b9040608082d1035a199408082d1059a0ecc1ec894d136a0d4c4ee421987660f644a689d316ba4ccc13b41ad843206b208ec009023a289a2b1ca17137e0d3c4c54409813a38ba056ca0d081238e40568d168a130edc34c86a30d361674509437193962724284890e86670ecc1eb81b082031584004866502010c8e1d9827187ae2492080ca5b0ac2002433182710202073c09383b3137a0b0c1ec89d312ce3824041890f0686266217ac3b307b2049c4e982f516524a7c89b42718202073c09381d587660f644e981d5129904061fa858f10d6158400483b70cc604042c690df277226f413882f50e160c8c6be8fe1012e38a2191d33322410bd603a93331a3202746d0427188060fd417a84f2820309c41d983b70ac2002432e85b90b1e1d1c157802f003a07f416181010646283c509869b0ac50c8e2b080090b1e00bc00e81fd137a07fc33183f510d6100c1da858111720dc43858c7105ea13cc46f89a085eb156c1b2427187660edc2b080090cba16e433183f50b1e21ac201802f003a1dec3be876704e207fc0fe83330d6226f416182f511be0c8c2c088b918e21c2c1b8d3331b890c8e0048747140226fc50d8a0f12e2067c191837110c218e445b458f8ac200241d98e750b02198c0938a508b03171c1db83b30cba16e451545638b92250c4c44561876615561eb89dc8583051c160451f870a487228dc4a711f5145612b924a89eb107c41c40cf883e033a1f3c3b107cd139e21491f885570d4c56b4141828233d2088c1110555139620d920a80ff1d2c03f449d841e31d224bc779275511be355877281eb116428f40098e0603d2000c001001111b609b849688771064985440b882a4a72203c11b28f90f3621e942a85db42541764237808a08da1c9c41926450e2e20a92068703016c812437d883e182a1b9c3f9080d0dbe09d8d5a85f7) (ReplayFast.packedGroup 6 0x3840df8c6b00120edc1da88f5156e032e0818696818f005c0c380e1037e002404f80c7137623d406581d3112224bc15f9154819723d400b81bf003a00b4928814c818f027c00b8187037e0384004801d005a031c07180ed03de1aac35b80cb07c907be3a98c6b0012074c53583e9120227c40f78212818f005c0c381bf01c2002417488c711d2007401680ed136e13440638e5e8427134472f40cb803a00b4079875b25e227b447e898f12ea134406582b91d01083634e85c50dad06d600b8009013e06d48a2800883a7005c00481b588ee0f920d5c6c90d960f920c3c017030e30f447488f5033e087a0c3c009002e06ec9278403003a0ff4016818703560b7c3b482e901e61adc53585212182268c4cf8503136506ce4dc8503138d065e0cb893c8233002438f87230caa04620c3c009002e06ec92788e682331c3418a82a482071c3c61e401780121ddc004803d002e1ad453593b71366040c004809f0e9e24c400493b71359040e00493b7134600241da8597002f00249db80171339038e1748008818b038c06240df91ae019c49e40c58d6a009a030c0671251009e1da84ef08fd005e11e80270012005c9758332802f0024013911d08be0fd400e83fd005a01e407680170232040c1b24027818a08f422f800907ea007401680df00f2238c0798061036605343bb802708d20884017801d030d06ce030801d08be00b406f80f307ea01e4004877703a6134a030c0090eee009c22f80c501be238c1fa801d00f208f4110802f00c211a40d98187a23207e40c388dd04c6355a0d9c01d08be00b406f80f3018a238c1fa80790355018600e845f005a037c07980c511c60fd403c8061035623d2030c009003a117c01680df01e6031447183f500f208f40d980090eee027c01283fd217e4b4416480610a8a217a06fc0090eee00941fe80df04260e9a06fc00907ea00740d280df00f645dc88c40df87fa0094044823d04420074004802f01bd06ce110802f003a037e86b82cf03f2061c2cf40c580121de406281b309da125c4cd8164818b117c004801d005a031488e827101da0c3c00b40c587ea007403c823d08be002401680f3036a037c0c380c481bf1de410680df059e435a0dac0090ef20cdc0da9130818b007422f802d01e60fd403c80c500ce22fa062c221005e00740fc80c51a42019c03888c0830f0884017801d03f20edc0c386b30523188c2ce4271a23a1de400e802d25ea42cc0da80ec847b09c419182ad007a0024535889105a20cd43a383f5003a00941fe8643217e0a4411e8008855b002444882d10e8e00bc00e86b30d6e449c1568201047b18ac11e8288855b0b443a383351f3e0e8a0e9c02507fa074c85f428585fa2492138c0090eee027a0cbc2f90a0e240a08eca01140e261c34e832082030afc0cf8ee08143284c2e48a0e80ff068c04440098142040413882ad00fe002408e893b056e0a144bb407f84e202841d9807f0b86296c1ec82bf056e26d44b3877d10ba29344ea407f814201fc0cb89350142296c2ed8924832f028403f893b055a09c4080801d032e0b6c86b870b0cfa02c405a809b22ee1554777419787fa00940448101014209c4156807f1276065c16d8a5b0056196418382bb12461db449e82f906524b441d0c0b509490ca605a8fe285f313fc281822f12550aee3a382bb05f10c1e050830685f3067c49d89390b1e1a6c193892b0dae128445588630e16153a15dc4ff045e24ac281893d245224820cbc747076a0ecc497877b0efe1dac49c8923127a1a6c15c83270dd60db436b891d114222d49d6872d09fe18d4153937b093224ac01580b50d8a0ecc7e88caf0b4a121c3ca407f84e20afc15b819700fe0aec42e89c10efe280a15dc96d0efe259203fc271056e065c15d82bf0e8e00941fe82f9217e25943b6877d074225e44ba869b1312228445a807f016a241c19484ff0a0608bc4b54329856e1d1c1d9872b0bee026c8618e3085f31d1c42e89c10eda1df45108a1d0d36262445088b500fe24541a189a8857725dc42e8a1e832f09c415f8561138a1db43bf877d14460aec05a819685772824250836713f5065e2b08271057e27143b68a270efe282425a877d14460ca41d082bb0e8e0eb436e88a11156218c2a6819705f2200a25ac4ff0a0e140c48b822f13f5065e2a8819706c50be620f88b510de1b142b2869d26c6227421c92dd0dda140425a872f05f21e522bfc3b307b226d22b0c3a10e1609c41568101003a02c405380b5013615546bc8fe11c4a45e47774555874a00ac6f691770cf90e86156827102020b6e03a82c5805612aa156c271014204041db83b30c120b143a3865f0caa296c1ec85b9057e0aec4ea89dd136a25343b6877f0efa189c4f089cf13b22c8c4e9869b134a159445088a9116a216403f857f121e073c0eb83a1130109c61d9827100121552138c0a104e20b6c08083b70766197c32a83d90b7227541568fb51f42168c7dc42ad83620ecc1db85b913aa00941fe80b3015202742b08089055a089c2cd8f3921aa3592156c3f5003a3b941568d6e8b370ecc1db85b913aa171c52685a313a61ab42568d728ac3386c70885a31c3d0b6e49d8a5b0cbe0022138c271058b00242b0427181420ecc13882db0b8604041fa83b7003a0ecc2c183d90baa00ac2ba90d713a601ec1628595149a)) (q (ReplayFast.packedGroup 6 0x48dc0d48907226a421415f891c800b00fc00483b70766001401786b30d56028404f865d0cca1d8c01240a18442005c004874707ca4bc488c82d2805f001401e803f001229ac01780e3002e027c36f83e4805f00f40048a6b076e0ecc32e86630cca1dbc2ca80258b7200942c080a0804b0ecc1db865d0cca16e40178025041228aa017c221005e00744de81fd03aa39d2012c6650cc61d1c1578017076602b40c5857f07b20bd44f081cf2819001601e803f002e00240028a6b004a248c2af80aa804b00f40048a6b002e0edc01283fd07660b1c4489135217e0f9404f86630cca16541ca83b307b206bc4f0819312ce44e49f486391b8d001601f801700120edc017801d07661acc35586b7000a26fc491897f059a44d44a48201138207645318e750cca038e3308720800b0024355803f000a161c055c09f0cca296a002c00500121adc355803f059a02ac080809e815700bc01f82cd058e0ff401290bf00121acc35b801d0402198c3328218800b0024055800481971bd44d14005802e00fc004802507fa02244d180cb246e0012065c0090dea005c4dd891107fa0094044802f003a06ec0de92eb130e0d2c4a982cd0586446431580ff03fe25b433285711401031e1b382e9133e126c4ce40b7919e019c497403f816e027c01f80c700120edc1d9803d0ede1d8c06581ef01c644d407b811901d20494076818b064e0e4440488a503e20ba41b481cc83e3031404181cd850e1b6434f898281d3005c0048403076a0ff492781bd0a4e031411c821d0696263c4c98983121203a44c24119802e002420183b507fa046492781bd0a4e031411c82bd0439046615e894681ef062c00b80090d6e4bac1978b71004e06f49c681f1249e030409281cd01ee0af415c83110d0e046449f41cd935a269c4d483270b220832092c36d136503de0c582bd0572256c4a788c1127e0cac107838301ee0c5a071c1ef019602dc04f80090ede00fc0c580c7005e007407186b725d6009c1b4812503fa188c1d28f931af602bc7ef412580121adc04f87630ede00f41db83b505e6049418283190e1a1a5c0e686e912b6246c4af895312ae084c4d2421d92b6257c4a7890512a203a6193869281c7038c0748167018d03a601f80c7003a00b407480f0824b0edc14840e9804a0ff40d18124804f03a4013421386da228445688b510161cbc0cbc391057e065a0d4c3fd076a100c2938239064e020c36c88a1115a22d440581b5035221844bc41a9864e0db428181a90e6227a431c8968836b21844b541a98a061a4c39889150c72241a065c009221e005c05b809f0196197c2bf40cb816e027c0658017001207cc4cb40cb802e2524004802f003a1acc35b8713137e25fc10081a918ae07641378d4c816f005c004802f003a1d1c05b83e50dde441c88c92f12256080406589bf129225fc4b281d90566098c6a640cb819604063ad80ed931e0d2c4ad40cb92a60d2c4c340b7801222440048747016e08ac88c80ca816f0024355821d14d602da065c0170502248a05bc0090d56005c0d58747016e248c0da80ca816f1aac1db83b5043a1a5c37a8747047a44649ce83df0696251a01fc017001200fc05b8747007a29ac1f280ed228a0382076c0090e8e005c01e8a6b07ca08f444882130abe0d1c117822b01da0402117c009140208ac117423d912200bc00e9119261108be76181d7273a261a115c2b9057e09b448e42138012224400b81878456053649180cb80ce231a05bc09f016e002401e876f0196061c887895a816f00fc0b4809f029a31ac00483b7076a061c0f789470dea02dc34b41efa21e00220e9c22f133d061e0c38c651a6e1c3413c8ee6830f0964600870d04de1b920b4c6d103a505360048017029a067c0c8890d249e265a0a6c009002e26ec0c7811d922202ae92789a2807f031c00b80090d321ad435986ab0d6e00fc07080cb010602ac3a3871302d203040a6819f1402261c08e81cf03b20a344a9414d937e25fc19081cf03b20a344a440cb802e270c0cf8a068157027c01f80090d6a1aac00b80e10106032c2a38fbd0156369a065c017071e26ea01fc0090d561ad4065814d007e03ee1b48083924e1da407d403f80121aac065814d002e027c1f2803f13764bc44b682b91dbd00fe04f80090d6e1acc00b802507fa1d6c4df897f25e242fc4b2803f0106243454486350c8a27042e2820b25f25124981414d802e027c1f280091386281c978897505723b84076c5411dbd032e00486b70d561ad4063801d005a05a407880ed0196249c3b480fb0207281c24d89f881f7129c54f40ed80121c4c35b86b3002e00bc00e897f01f608044a082bd18ae34da065cef1001205a438986b70d561acc00b802f003a03b44e18a13019603ec100895b057a3b0a07dc713051103b606080090e261d1c3598699002e0c840e7828d0196255c1a589be819715f478e40c7802e002400e802d030e03840df80c70e8e032c34c86b50d661aac35b92510e260da40a688bf11de23e447e88e101923964732857d0641032e0768017030e03840df8c6b001229ac1db83b5019623a445f890102061a5c3748367064a240420183fd0a4223c425180fb0a0618dc77a88291e41040e20183fd0d9e45cc639850311e1032e0638017030e03840df8c6b001202dc1db83b5019503b60638017030e) (ReplayFast.packedGroup 6 0xec42c680d71dc617ec3dc40d788523ba406b80e180f601e4129813501bf17ec25b864f07cd035e00a804928724a9a068c09d01a224dc6f290d51bed034605480d1043e196c1e540d1816a032401f865b01973b5486a8f3281933b9c86a8ec2818f52ac6f440c5949e221c0b58e65038604fc05c9218816f097445d40ad8bf2479204fc4bf25ad025e20984151e49019e01a803b1a71018604b8f03013e019c0308ec7013a02a46f58d3b14aa005486392931e0902ae0ab87f481431c2c20a8615110251ca04fc0671e0e00fc04e8dea80c3018477680971e06019c86a8f05216e205c294886b084e033c780409780ce02746f5803f0cb63c1a033c0b51db501860548d3a807f006403080670bf600fc78180971d8e435477691711e09025e00c803f1e0601840e182271dda020e208829e807f0064776806100ce006401d803f04f609fc76394a71e0900fe01f80190cc23c14a0494a70ade3b1c435823507e6211c85f406180ce006403040678c6a02a41e5403f803217ec1478eed0076018401f8ec721aa21ac782842714223c0478193410cca3c22030c06104ba3b1a030d0d504ca3c1201fceed0822529ca0b8f050cc23c0a017cf9700563862016c0d700060342014c005212639743a04027876212cc8ec4025812e384200ec05d2462111c147823b07a5005ea4394891d5900260a38eb4800b0024002801705fa1dc444881b10509005e00b801d013e09ac012826b033900964ec875113c1005e1d983d7002e26d200ec0090eea001600b8009003a009404f876f1386005c00e8025013e0024002870f0e2a26ec20183b7076a0ff401e87630d2e1b3c8b989b903660182012c025002e00740048747007a009c1f289c30dde29ac978910b0d6a1adc4b289bf136e03ec4bf89b5005200b449185cb03ae236a016c01d002e1d1c004803d004e0f9453586b5076e1bbc88589bf136a1adc4bf89c301f64bc44b28025076644d42f789c114c6082c97c88a110de4c0c31a8666805326fc4e183b707660abc15b8923226a17bc4e0866914c6159410586350b524be2013c0090d56005c00e816913861d1c0048891030d00960028017001210141fa83b700520ff438b809f035600f489f401d80520edc2028005002e00740d583fd07ea002401e913f21ca268c3a9875b136611ec4d6401d800a00241db83b5013e1c543878025007a29ac34b801d09de009c20183fd22e61b2436784cb005a00fc1a68985131e00bc030c4a119c900fe47e88e1120223c419386a10a0612840fb402f9326140c4c2402d930e0d3447a4027832a067c47a401d800a238c04f801d004a002436786c90d96009c016898713ca282c4f98a0706361a4c08e402d813e1b2c36486cf003a009400284cb0012067c016832703e222ac45688631016153c01789fd036a272c1b6849d032d00be0cf88610a0614144bc89e112321274927893d024a0afc1c8402d8d920c4443289ac804f1b2436780830206249a00ec027005e1b3c3648869004e100c1fe9173003a00b401280f1002e038400280090e2e31bc6298ce519d232dc0de92fb083605ac60b8279116100be00480050e1e1c5422a4027804a00140048715003a0ed401684ef06ed009600480050e1e1c5400b83b7076a0b6434b86cf060a1b249c6802501c206b401384ef037e31ba013c6c90d9e06b4471815b18dd009620183f525d64492002c00907ea0074002807900f6009416c86b725d6478c53580df004a002400e83f5000a01ec03c92eb23c602dc004801d07ea001403d8079004a1adc01f81f325d6478c01388c500c2002400e83f5000a01ec03c80250d6e00bc050803f0e461ba416c8a6b25d6005c07091e3064a084c9768067001200941fa801d000a01ec8f1856712710286004802507ea0074002807925d6005c03d91e30299009600b8025132e43940044025801200741fa800500f601e40128987063600bc01f8567140e1a84050880701f61b64456880b1346493c91b891112da063c43040a1804a032c004402f801200741fa800501f201ea012c009003a0fd4002807b01f2002404f8763000a0024012802f0cfe1ba437a8125015602b451c89ad0142228445a89b30e5e13fc283850303a6242a056c009003a0fd4002856700f502ae1b382e90335028636c82870dba1a742e184ad131500be012803f001200741fa800500f601e440380ff0e461a64355802f14720da40cf80a1246e04941c88809114a1b644d640a19472007401680f1015a20243f788a501561b6405089ed131e284c46982cd01920c7c73c857d1d0902b61c8886106da25e2055ca39114a1b6418e40a1923a247c49c891310c100be05a8025013e00fc1fa801d000a01e400488070e461aac1b4802d01e240c401786591d3e40cc815837d1fbd00be002803f001200741fa807b00f2009440387230d560da415f80ff076e0ecc52d83d9226a2754524902e804b00fc0178024807f002400e83f514fa0012017c009003a0fd4002807b0ace1bd409286e9076a26b44be80c713660a1c45088b50e5e13fc2818239133d009600487230d56009487289ac804b0024355869907ea00740028079018a067c19380fb0db222b44058861004a04941c882bf12c6248424e8998804b0c9c0cf800907ea00740028079018a03ec36c88ad101621841db83b3249e))) (q (q (ReplayFast.packedGroup 6 0x7641388b0c83b302d4624860904d639a479b813f105207640ae8a9484d7312412e83b103860a0c2088a1904d63a0a141c3b104d639e206dc65307860f6411f828301b609c4578826304ae359a06dc0b5050602a411f8d4d01b6097457840c3852202d406142ad8ce63662148cc13014e327a061c0a9180d020e329865721ae10a486c82bd0106195c32990d70852436415e860905660a44156825d0572055406142bda2d2104404e80b51c3637f41139476853f010405f4269896e0e4a0ebc41d0a3d030e1d880570186028c0eb8413053e09a473c8e6905aa484a14fc2691d05075e74081d7008a3e52061c3b105e60a7c06182bd1cf9030e1d8829f0832030c62f82bd1cd9030e73a80c31d490bce7af8fb101863a82174c6d3090a2f6216fc2c700e50b6e05382631ae10b663f98d9a85a307546ee411d823a441a167c0b3007d0b360588dec8593087c05886a4858f0bb43cf42bf816a375212ac0b504a909a60ea81d910523cda033c26905ca010c03342bd905207547af426b80aa075212ac0a91a45030e12a80c2810738046ec826b0086380470980831bb1075602181c304ba071c05c81d483af075c0ec42bb8136026476e429f9d1a3d24021829e857319f47d84291885243640358057076217f408c917700660ab414882b381363cea148c09b05223eca156c09b1cf90a7e7f08f4918f23a32148c4b9038d0a3620e9114800721240018fa685130f645864287a74e275a142c46307250a06116838084f3106414f42719ec63ed41138f3a84db0534002878084d7095c709425984a64af2127c169107d092e23a927e847b118c2ba83b884771ce439d4239816a35a2117c4b728c908ae20884131af906ce30081b2843b17fc2b642199b520ad469642138bf64fc2106c4112425035605c813f01a9082e68892bb1b5d064e0c98834841310542098db68403196c6e741f79c32019470f41f39c2a118c70b41f18bea0402076c5f904c203b20f7d4d70fce0f9a07dc5a301f5077e09f83cc83b33f2486a8f3e83af02e40e181c703ab1e2c1f7937283a7010c96541cd885221aa0e3c13f0172070c3c387c322dd07162fa811882bf155c0af40bba8f202ea0dad4ab1c0d06ce2638100836352ac70640df828e037a0d7c4291fed06b63e087df291d057e22484bf22e6109c03581190c0a057c24a913c8357109c03581a9897e112c080419d8086532a0cdc895237d065e0e182610fbe4c3a0cac70b22f503fe02b80fe83271f7ca054005800a23ca0c7c005104d061e00284e082d30014a40414d800a42aa098c0050a2501960028064824b00148ca411d800a1bc208cc00525cd040e00290a48203001420640d9800a0362018c0050061031606291d3019d03fe14b85fb099d03ee12b82930bf6223207cc25d23d903de2319311018903b620a908e812f17e412e809681d34c841dc40e38c9e15aa06bc0b92315034637f8348818f003ca0340c5882604c2061c04305ca0d7a050c4630a7e0e4a041c2e500cf04fc1af40618f9e42e4127403f807e087c1b280a90796020c03380a91a72087c2fc82651422196c6a2403f810600fc0304097a7e622ea030c09d016a379c030842710d60282030c09d1bd2025c03040a1818e379204bc03b013a02d46f385f904ca196c5088df480c302746f88df900c201e6a528de480c302746fc85f7016a379c906813504ca028429f8dee807f01e404b8061010600fc06190c72956196c77b4079812e0184041803f0186293c0b58a55002a105402a842f07620314213888710d601ec03c8e5518ba31841298135006e02e490784bd097643c42fc8c63025620740e281c70f860f248688ec5082a284443883bc818b025c0308083007e030c2fc80c504a609ec762803b1422032e32d8e74818b01840418097007e030c32d83d9018a1824132870b169e197439040c58cb610bc20a8ef31e4613a432e8f290a923c62061c0c31daa52ac77d40c38bf21054217886b04f6012c1f984271df63c9c01d82650186284411a8f30818700ec2fc83b10e160994a2f856f0f5d025e0418609016a00ac76c40838152020c10f83651a8e195c1e5408381a2027405a806100aa0ec40418de71bee37d486a92931bca00cc0248de9044e374420892130af2205c40788190fa61e7403481c30f06030c0ef408381a202d403080550762020c04b8427110e032c52a886b002a4a4c7328ed3006e0312065c005110e109c2268ee701923b9472b90ab0072089c258825d05ca070c0ed813f259a1f3a04bc08301a201840658a55002a4a4c792809701ae3cbc7698227038651d477c40d794aa00549498c7b00b2008c527829d089a10bc125886b04f60fe477c865d00763cd42a28451106a20cc408881b077a0f242b785a103fa19441c3822c8197034405a806100aa0ec477380c91dca163421484131db2089c01c9213102e203c40c87d30f3a01a42bc81c30c42077c3c18253018601ec0248e568107034406b803f1e62032c11381c304ba020c77d40d781a202d40308ee901923b942e78ed881a302a406887d7043d0346068809d00c2035c6fb80e30ca637e2071c09d016a379c949804905ce374206bc0b501ae196c3298ee681af034403080d7007e198479940d7816a3b9c05a8ee9007201541d88ed901ae221ca658e5681af104405a8ee9085e) (ReplayFast.packedGroup 6 0x3fc20b3c06721aa059a073c0e7061a30645e141678cae019c2c586250c4e0664150806704720f6404185fd004a030c164844d029a063404582ab28de132419a8289034a059c0e4804d10250a8632b8239010617f401282a10299066631286570642192432590d700da06648cf43218c4e189404182390cae019c19083d90b1617f401280c3059211340a692ff05560a840648095812a0bac0b3430d97c22f7c3a48bdc8543113488186ff068a0c3415089cc85eb0bd46c8432180ce435432b86270c4a019c2c98239010600940a680d111321a2406442398ca608e218fc4f311be1c9218ec899218a006a107c82306e2090c846820f0ca10c6e18d85330a8a3eca18dcfc70a763ec211cc06721aa08e208ec62b0c52047400d4289952a2e4c5b941b98372415c0df4199870e00a204ac199051202541ae835117890c6602088a6862314ec2a28db3014e3f1a11cc65721ae111402e8239217d0af66ba80b505790bf65d78b77069e2e0a15ecfeb02ea3fac14f8da48557022c91142898286051c6dd422b882e08aa139c0a913550326064861905562e120cccaab15060d4c55140db81b606645bf834b179106661ac835316f5036e5968b59069e2cfa064c38916f21862033c0c9010606647ac80db0cae3e8405880671dfe312474d41998ca6036c035842924b20344064865704e208fc1ee8b0c8193194c06480830622020c06480db04e60a2412480b503310a2606d82730192092415e822701b610a40a680d1047e032414442bd81b610a40a6827301a2020c0648249047e3ea4111828884934b4c16740c98ca6036c035842924b209cc06882490c12195c05a80c9110e0574734813f07ba2a52124c657057a036c1398657047e01ac2149259088a017406880b50166221c85f8089051e05ac124822704ba527c76c8e7902ba290a124ce830386097412480b9027e3162139c08304e60bf4188c657016a3ce217ec2fd0cae09cc18342fd85fa036c74e86090cae09cc064c0b50166032217ec2730cae0bf405a8f3e860f02d404e8dfc85fb036c13986570c1202d40598f41019214c4624850884e7036c32b8273010602d40598fa51f1e00fc62488291cf509ce32b827301b610a404e80b50166385c6f3814721b20afc14880b904ba4dc400787c70f860754179c7d30f620002148c2e51ba909ce91886530473191c102420d82aa076206dc20d01b6354c11c80a71e7508e606d859f041a036c04182471eb1036e106808301b6362432b80a71f41036e329820d0472036c6bc42398472083406d87d88473036c10682470471036e10680db1b3e089c12e806107c6087a030c047038601843fe40db841a036c20e824704e6024471c81430af2147a10fd213102e1f4c2bc909a81b709c405380da841b020c106821f0152354210fc20d01520bcc10682470b3d08363298291010602a410f8d911aee104410690d1013a20dc686806d00ca363c44d86551b2d0a46329829105fa0be6054892c85230be427f821f088a109402e814d048e130405a86a5246222cc0bb829085fb02a417e841105f202a412388d9041a434441b889b016a19546ba42f985f209aa17ec0390cee089c10688170fa609743fe42f98152087c036824700ca02d46b642f5814e3ea210fc21f0b3e087c04180a91aa2091c179c0b51a990b660b591d0843f02a410f911f043e0b6412380b51ad50b7e241850a843f0b64135805d14aa087c32988d8843f02d4059821f1d3a35b42988431096e170c52e820d101e20ac1ee8b2085b7051c7c342d98152020c32b82d5816a3592148c4930b6a4c141e94279815e3e3a112cd9f1b321b4c6d240c19e9a3d2c0a08e6a814711a422d40a18cba3472012c025236e3e82012c0251a1a028c6b24025815e0092041c0830142435432b82c88143030404186530786028432b82c9047e09c4214814d07b208942618349161908961648225016209c479d8fb51f623e4401c81c30832015413c921304a6206403d879d009201a40878e7c84f33cec7da8fb104f23e42112cec91e223c3476e82251ddd08a611394b28143020c05040c18106028432b80bb85760b3470940a187860b3a041c6530786020c86a80a1052201b422692ff0116195c2a980c324460c0c06084250caa01940a683d9098613041a2849904520a340ad85ad0176029c26f915d147e3eba146c425029a12c40538e7d1f22098c14642299ace367c6d28229071a2c3419a8b8081830304148844d0106435432b80a10ebe0b6401a814704c60b7a156c0a705b20b6c7c840c18142020c86a8d790ca60f0c1ec8d9f0522195c6b382291b3611342a9808b25fe030c91181cf04ae0ab406082eb21c2051c1768b0d16e61fec4079159258e472c28d8b90855b00ec1148d9b1a5248ac40c879d055908e651a8e24814302a4050416f8f42098c7e540a185221134304816f01164bfc04190d50cae030c911830300da194c1e182d5084a1954032814d07b20acc25884c10822126405082550b5a056c11c80bb09be457451f40a1816a35d40508d6c85ab020c86a8657056608ac05a8d6b028e000c6b442b3816a358a148c08305074354135c65721ad028644d88350f82514a001c4b708c614fc050800309ad076623480450725036e7c88d671e7609047da40838cae020c97f8653078608fc1ec80db21c2)) (q (ReplayFast.packedGroup 6 0x39f41298f3b2322119c17281130bb2034e40a90a90f66003406942cb89660b2a162c11501c90ace1d28a5c855b02bc1d28a5e81cb3b7c0878e7e815f02d407280af0949080e09f8e8a815f080c8c980e5055a0acc05782ac857b4f8465640e5816a00ac255802b0176080c01590d72406094c0ae84271086221c20d809b1bb23804172857d0446039215cc4372985080e1018a2d058a080e05a820284df1114a27420385723f8415e826f028e031c0bc923111660a3c0b58202857b4a6415cc02b057200bc259802b057a00ec71982cb88c614bc3858354857b00bc20d83af087e12cc2fc87f90fca22f2156c3a5014e35e2117c203018d03ae89480eb01e508ae259841f0a5e50fa075d0e301d500be11782ad005e08aa156c0b5045d00be040802e845f3ecc7f1802b045d0aae05a80a91ae50a8600f9222853f00e40e3428d8152371a141c16b078d07b605481ec84f302a40598d4884db098ca47426ba8ae4624a6b42578dee1cf437c8100848702746f34231888e017439484310a7620cc11d823110560a3c2d08a4b1f0a0f4a120c7e50a2908f63f08063283d079614981e48477111c02e853b087a1ca441d88330462224c41585a1237e0f4c1f782de847320cc44d41c785ca097425c81c7027e45bc3e382f30f8508be04d8e3683cb17ec0f28c668457027470c421d81720f32107d06b10523aea104c09d1bfd07b604e8d1a83d7089c12041e5912a18fa0f1c0f71a21072614b8d0e82eb1d7c0ba822b1af100163298004835f107c11e41a5889208ea0cac41f032902ae20f80aa818f107c0634199883e501a0c6c43903c9061e20884e881b710e406d4167a1760c720a6c41d063104c620f822e80cf0c24033411d882e0822078c427035d03a62c5821c81cf00f474440e5808e078a06dc3b11cc5025612e846c811f0ebc21d408384c2422203fc0370ce5019e18980e4805309848764025883203a2002c65500ce435430480830472184c014800508de195c06d86230c560f6486780f1169a2d242e58af0800b019c86a808f0c12020c11c861300520014032865701b60f54315894a800b195c047844900fe182404182390c2600a403385fd07b20094036800505ea18ac31481b30202131404a83711046039c08e86970ada16dc8808b57260242fa08ec62b0d0244d406d8b49169a17145a540e7860a0c54121409587b22c8c42382c92202227a002c89921fe1aac00d871f0c620012047c06721aa182404182390c2600a431586570c12020c11c86130052023c07380db21fe0f644118b4d167a4ba43a88b50811f019c86a806704d61134036807f0c12020c11c8613005218ac00d88990cae17f406d811d01ce061c1ec8b47169a1d6c59e407f8c12020c11c86130c4600a632a807f005208e403380830bfa43241ed8657011e139c86783a703da4eec86b408f811e195c014813102cd023e033823907b601fc8648029010610a4312814d0cae18b4164865702fa023c04a414d885209aa098c23900ce020c0c6407f8caa08e41ed80670bfa0664273865700fe0b22090c03f1dfd01fe32b81a51046019c2fe81990052059c03680650892048431681eb0262072403f4131800a0d140a6817d00da01942248239010617f4365864b0262147441f833d067628fc17e9017203215148044121805205f432b8823089217f49de852b041e0484197864b107d083e033930125a1069632b80670bfa066427382c90052059c0cc80670bfa139c11c8083034a22649dd81ed851e44045918d9117aa0a7c7eb41a582ce00a40cc806724de4b420ccc0670052059c11c80830cae18940c6c26d193602d466541678506019a014c6550051036e12b82631ac900a604182390052195c1ec80db004a113406182c904f2333c0c6815b02cd06360338425029a034414482eb02cf02a414640f1a01e02a46c840e7a02a365c0578d7481b74354033402984720f6c01440899b1e14ec6c440298542019c2fe816709ce195c11c8083005202241bd846b0d16036c12982cb14f61354186902681b7019c2fe84e70472020c06d8024811300a415080670bfa059c27382390cae020c0128095089a06341658841074e06649378089034a0a2204ac5fd0802025419a832d003502560c6820f07520aac3668b231999023e1bd86cb089a192c047883f066a211a014c0670bfa059c2738657012a435c036844d01b60b2497f862d0051036e045844d0c9642fc9809133108d025603382a10bfa059c27382390cae020c04a807f004a030c1648279089a333c17582ac80ff019c12985fd09ce08e4041802501860b24226808b0332333c144813500fe07b486e80db004209e4073845f01e20ab605482ac84f30b546c440e78ebe0c6413c8fd081b70b2485f8089051e069c07382bc80ff49bc03f8340812b020c11c865700ce059c15085fd09ce100406d802501860b2404a8cce861b364480e9023235e3f5a090c32f041d036e2ae812101b50a8611c83db1132019c2fe816709ce08e432b808305420094226808b22b249bc53042a180ce22642fe816709ce08e432b808305420ce486783a324de0de47f880248543019c44c85fd02ce139c11c865701060094164844d063a07240cc926f217e0224144828f034e0af417e831b0622469a0e4c33d041d0666316814d0dfe48141a2882324de) (q (ReplayFast.packedGroup 6 0x39647628ef104fe09740898a30876f109c435888706f64b4c3cd815d1ea63a547fe813f11ca071a1dac3a9024a00f401383ad084e21ac44388b302d648c414780b3076a3964762813f296e502a1dad2310586480a1d9d40b22c242e42d0887f07a6212c07a87030b990eb602e84470a320eb40788ff710d609fc9498f4d0066012474880b31de63a747f990e1038e09744a243ad9ff21054918828f1fda02cc7798e9d03ea3fcc5fa823b0cca3fea1d4c125004e0cb4443809d1c5e389c6eb80370226375c213886b1bfe04fc05c82e5273e535a1bdc039006e39aa196c09d1c510be6113836883e302cc04e8df0824b02a4092892d29a600146c18415048e4aec6bb8d7f28c635ea08ec005023a091c95d8d8d06f636ca092c027007a0be405481f082071094223806d097e122c08085ff0ad2292c28b812502060cae125816083eb0f741d341f19afa534c6c281f51b020ea46c1842503e235fc6bd83dd06560f841d38d770cf20cb21d3cb7507a24d241818301247907c6036844b097e07c41d343a99b0210542fb83a71afe0cae2198d7b07ba14dc5fa9463106635dc415832b07d62c821d3ce9d091235dc393818c83eb19846c28d831af607d41c586651b0d0e8e84c94d6872f39d40ce8d2e872b36ac1bb9002872336bca318dc08713044c3cb438789720ae21c1cc1f28c6305a1bed3c71b510deea318da686f30c4ca0d43779b5614dc6de4125897e122c28b812506eb1c64279436da81635621b4c0b9027e0b943cc435fa0be14dc83a432f9b5a14dc6df4207a2ce14dc6d34027804e0d7c10380051f1e0cbc7cd420786d20d7c013841314ba3e3c7ce83b1085e02cc01f84b706463e6c2fb8207118613f440e888b0a5a3e5c9e593bb02fa120c14794110a490c8e7c780b3007e01541d890d518920c8a0a0ce7b02823e8a1afc02706d20db41af4195827612dc132819486bf009c1af8371800a02ba1b6ce9d00ed0d7e013836906da01dc7c9844700ba00f474e92310a32050473c804906bd0db60138a5c86d3009c8b442c59ae608c46b640e5858a03940898e5686bf4dec223805d27c201b4152830104360d7a1b3cfc302823a1a1afc3d3225205a21aec145096e17ec131800f1c410d4e19e8f6e86a30cf4705434f882609840e19428869b17ec1d8841309960d3419384fd22cd0d366de8fc51b550d2e1e282b8868f41848638f70818b365421780c51b5d0cce6c88dbd096e14c41e38daa81431c1405041959dd606520a8c2650c9d03066fb80051bf1009e0a88027066610cc20984cb066a0ce419e8f531892030219ec4b70bf6535c12e87e5001e1fe219cd0d500e90cd62198192866705442198027099602cc15e81931df10af613f8429252601f4024816282a300f401381510812009c01e8151000a4e2c01382bd007a054404e865b218e38aa15ec03d004e05441198151057a054404e84cb1bfe324425b85f90326432c132844f0ffd0af615e800527150af67aa90d5200908ce059809d1bd1064e13280c682a3064c0a8841304664aec74e92d11fb601441d8842f280e0cd2119c15104660af419983b100aa0cd40028a4f1ffa05ac25b8531078e3fba19ad0051892075474b43339fb600141f642bd84660af4197c3b1085e066215ecfd504c210c406342338786091c7ff936b0a6208cc1f68261018d08ce459827f24ae0d0c9b6825d166905460a8819381663bec123803e82a3104c0a883b1085e064c7aa8005257612dc7a98f4f0bf220120c9d0d504f621ac1f983f90326501c8024193a57a0a7498c415182a23d541238f4682a30af486a827b07da4af47ed8e9d04ca4dac063402782a202a4119892d1a9e02cc69c80271afe4eec1478d7b0a7e17ec0c988350fbe15ca0c9c43308261142013c1931aee104c02a84330bf6009c6bd4327a7824afc9e641938a6202cc69c8d4f082648c414783270cc2360c0c993cc864f17ec2988d81218e0c9c6c1832d8cc6361a195ce9d1afe0ca62fd93c6846702a46c2892d01660cac69c4151807a02a44968c0b016634e41958d850bf60cb43308d81065205441198d76865b0cac6c284331b0603146bd432b8826001412392bb1b0635dc6bf85f9076210bc3b2423384fa111c5ba93e7073208cc08d82eb24350c9e74e805d088e4e1c6bf41518866132c1948d7702a20c9a194c3b100aa168c27e84cf28da35fa193c4131d3a22cc6bf816b25923cf2192c56f08010c8e79b819d1cf10c8609f817301723e0c42d927085ef41fc8df42a385ee4e74178832d0cfe0a8a18ecdc31a662e246d843199bb60c64915431b88c61e4218cc8170a52033a0f2c72903c90c5621a84311a290c4620a842f273242b217ac2f50ec240aa186c57d0fa9028e2ba80a2861320a46f042fd88be46e217ac2f508ca11a47ef42f59d3e118c746400388263a5c0018eae85e702e49a742d58832037a120c241102d0b2e8eb880e855b485480040af815e160c01780af055a02bc01782cb048702cc12142cb86ea3b72156c02b1f2201de0598ed8805f00bc05782ad059601dc16a91931f290b56165807700560b5404e804b10a6385a03bc43105e63e4c0a08e7902b2012403b8253018d0bce259841508620ebc015809d1c2a3efc8e542df890a12ba16ad177072d0b2e7c88faf0076106c1658fb1084e057444392031086) (ReplayFast.packedGroup 6 0x3a7415e8f24833322cc0b59231051e06640a381e1a8ba064a0ccd231051e01749f092a91d3a3c9ca078ecd241a058c0cac27b0076294c9f5417ba41a4354648813520d241c410e8eb4825741a47bb93751d6904766248c8b20d23ddc12981fa81e33d4473340cd8bf20652063d40f1ced02b6968801527760a6c0be844b21b205641fb84070a560a82031c0a1004e10440318635000a02cc04e80ad1c92030432d8e51018e0472056c09d0166104432d80cd1bea15d485b88170a5202b2076c3dd08f22f32066c65b019a027400280ed01e20c62076c09d007610446458c9104a638241de881721a214a441b812b1c8603b4701412b8a7e102a092d4ab1ba503c6865853f09b9033604e803b0bf20994508865b1c8d031e6458c9104a6087c70540c5811e39ba031c0a1004e018c059809d018e37e40668e53018a0c22063c09d0166031c07890d5013a10cc20885fb096e0ebc04787f929b2374a078c0b3013a031c078811d9052377a078c433007603dc18c40c7886610441d780492526031ca038df6818f10cc2088c8b1922094c0638350819b312418440c5992206c2031c0a1004e07c40628411013a392c0318e47019a392486a8e0529b6484a066c03b0822529485b85752862061c7028817101e20542968c91241a14a484a87b31bba04d496180b906b213ac066812b073e0b62031c09d08220ebc0788e4921aa31247028ddd05a2018c0058e4081e3027401d83af294a3814025827b192208d49068ddd026a02e413294090ade0b740fe82e103824c3c11e8c62818b10d42198e4a814302a401380c5000a00ec208803d01420a7422680b314aa091c8cf803f02d605ec0be811d0cb603c46138d931b7e10bc29884b31ea234c409283bd101e206c4158ca30792143c2fa85b0824b01642b7828104ed03c6226829d233e05f412380f1216e15d486888371e7a363c21785f9096e183a078c65b089a0a748cf817d02d6091c19940a186ca0314013809d223e028418a8d15000a34642598411075e4a9440791cb1a210286002809d1a32447c31a80a1041600ec29f8463096e0d52062c027007a031409280a9033207846dc803b1b5e14fc23180f083c302cc0548411075e10cc0f08661041200fc918828f0bf608142d084b72349082610485fb086610441d784b70fee203c8e5834d02d108269dd828f086610442fd83af096e20c43f382078bf612dc0a3825113fd078e1bf857283c310441d78d410cc236d40f085fb1b6610cc25c8207148d078674e93bb1b1a0a3c2d191f6833336dc6e585fb086610441d784b70fee203c8e58dac82d30f746c58e9d074d049601380a903c103c625b8147072503160138fc101e208240f180b3018a009c2198125075e0662092c0271f8236349c08db5046a00f401f8c1b0bee01b40e7841107ae369ca318db302fa4b440c093bb00420054147829b02d2430c1cc85a7046634ac23c8c45056a2c745e0812515c908ce60d803b14a60e02104c0271f820ebc10480b3046636e413c8e9d19fa0662119cfc100760ebc21985f7046603dc69f8e9d09fa36a2119c5f708663f0420883af1a8208cc74e8833040e1142119cd411d3a4a2c6d94209804e078e7e081e18076187404e81e3223d03c60138fc101e20784062c0c51b7107867e0803b086652946ab80f71aa903c60138fc101e202cc918828f03c2503c6af41e1a4620a3c7e083af0bee0784a078d5709fa35620f0c5f7086648c41478e9d1a820d3c69a40f1804e167ca5281ec80ef0d6c0f0402781e20c8c00280af046603c40138f9504121e6c03b409f884e01ac08c8603088a0574676855722a20dcc0c7848b013d0c8e10480f1004e3e541198323009645e403b4323846603c47ce80271f2a08241968f8f06463e6c0598415007e1e6c7cb94631f250cb60788f3704663e7410480271f2a017422380b3246222cc76c828f02ee05743cd92031f2e094c1968f9b0866109c1d9432d98924dd473c423381e245a2104c0f114b9080e1328a30820708141ee81032691065e1d19252824b0dac37940f1804e04940788005032e080c7fb80b3013a00fc716847122ed080e119832d084e080c1d8805501660274435803f22ee005452a8dd703aa0822101c4271d1600dc4358f47040609841da432d882a3f4c1968e91076210bc0598ef325763fcc173c13f288908ce4438005065a293c0598ef30cb632441a183d9024e1d145c641df9eb6431c80e419781e20014123938b024a009c0788197048e08cc213824722ee480c86c886b0066094c04e8dff0796375a0cbc247065903c6092802707520eb40cb80f110d6077c167888725a63f647a9900505ce3a520efc0f110d63fe47e98ff71e9a0ec402a801918920f120cbc197059e109c4358887082a1e6c1dc8f551e8e39ac7a783b10172077a1dcd203110e17e4129936b06f610541dc83cb827e0ed21dcce971d163a4c1d894d7097247c20cbc4151ff23f4c81083b10032065c7a6920d04f604d4907826509723fcc9dd83d7053643845984197803201541d885f7082a065c40e8835245a1144241852d07720f160ea8e90877343641f983f729ae1f943fc84b922ca3fca1dbd23329ad0ed617281c301724c3c3f087b10fa2537c06643ad824a0ea4013803d075a0ed4223842700ba146487083b710d6221c08f80b31df2))))) (q (q (q (ReplayFast.packedGroup 6 0x91c02f8d4903d2502203cc4bf236605f474e85570a56056c9dd818125a204240dd913b002a021c079405f9f820e6a004c003004e002402f809d00f202cc213886b25a637cc13f92d51ba200ec1d781c71bc901e604e805f0012000c01380b3084e00ec20883af00f209ec05090d90182031421882e7038e382a062c1b51c9d03060928dde80f3109c43592030141017e0018009004e00f402f809d00f209fc96a80b30c12109c01d80c11ba237bc5f9846702260ad440a8dfb0f661c5c93592b480f3027401e80270006002402f807904f602cc050cdf72956379203cc03d004e000c004809d00f24b5402f811f01664b5425f842700d600fc6f78df91bee37448ef81130dfa080a03cc05f0166109c6fb886b00f1027e1dd90ad1caa119c765408f877642b473b84671ee1017e21392d302ba33b403e920d22a2117c129870326ba205c29487e5013a018c02f884b29ae382a031c42702ba45446768557097e01ac2249173031e027c17d405f8362394a004c0a90012000c013809d06ca345402f8d190cc2345c68880051a3600ec208853717ea2e2441a883b1a062044416815b2426341c13e866327be347438186d30e521d7202fcd15062a017c68b81870a6e344202fc05f0cb6346a030c4b92651017e68a8d110bee10441d78bf5251620ca004c0a90012000c013809d06ca346402f80051a2e155c68d85fb00c2167c13e8d171a220f74331827302ce152484e4061844e0974030405f8cc23462004c009004e3f0404e805f1a2e17e4056405f8cb607b2004c009004d005e2338113046d00267e0809d00760994a188d171a220e2c3328d1c8007009c01e80a100c602cc0018017007e017c063808f018a038c29884b301e20014527865b07b20d0c1068009152a069c5c540f18a6210447a28ebf21aa39dc0e1825d1432198475e40e3841e001452794371d71031686c8c8b07e6094c06282ed10663cf2062cc4902b241dc527865b028e0d0c1ec8a94811f02cc01f8411075e10cc2fd80e309fa17ec19e80c521aa023c75c40e3886610446248c91023a475c40791cb06a5031e059803f075e17e427e80c70bf20cd401d80e30116196c13294ab142239d4679812881c720340478eba818f17e419a803b075e322c64882531422031c065d4ab01963dfa062c08f1ce5017e0598017007e000c01d8411075e017c06280e301e20014045865b19de41bc07b8eb5038e3ddc094c27b256d03de6458c9104a6087c7bb40f182f603c2071d06b000a41a2062c0b30006005c01f805f08220ebc31a817b018a038c2fd80b3007e031421984b907e220c43e287e7018a12e40959257026a535c8b78e7081c7312480f8f77097207ba062d06920363dcc6248055033a3aca02fc05f018a10c42fc80f7241a04d413284b901c503de2fc803b082203dc32d81df253e0ef4651880e81ef52ac7bc40c5a0d6196c2fc9067015b09948b8405f88220ebc02f80c5015a483409a8433288902b6a5280ac818b017c01d83af1d66406c05c80552702419ca528f73009609ec11a826528124774631405f8822322c6488253294e3dcc7ad94631ed5005e0598003048e48c4147801700be031407b8f331e5a10a413f92930a6212cc03e8049026a076473340f78006017c1239231051e031401d8411075e10cc2fd80f70252475c4078cd282533cac73090d52456078c76740f7916605ac918828f03f503162088f251e4e4354766825d282e1984791405f848e000c1d7805f018a3cb4063c5f909f9031601d83af086617dc07b84fd1e35017e9188299051e111c02e851911664f8412380031e423c9c02f8e5f17123c6202fd40f1d9a17dc20883af032a4e1402f85a10251005e459816b048e02cc0018017018e06640d180c503b9068e459816b24620a3c1238c49191632447c4825303860b6a0ccc0c708220ebc21985fb09fa22cc0b5811d033243547a88eb883333d4419e8e72823b3124648833d1ef9031e123803b08220ebc0bd80c720d603c68388f791892071c75b40c7875e104412393d524620a3c0bd811d0256031633081f4802f48c414782470166000c1d78017018a031c2fc84fd041d031e648940f1efe10c40c940c5866a005e459816b24620a3c1238411075e4f5400b906b0bf2503c25c8f7907e220c490687c50fce04d4a5740ad9ce22e247b54017a7c2111c02e851924620a645ba8399002e091c9ea88b302ee0a3c056804b241a09ec11681a304ca17dc01d8411075e50242b7801b03fa0fa40e0929b23ea1f843f287df21a220ec44583bb08a246ac22f81e70a024152056c411075e503c7b982e71ce1005e1d785ad191632440ac8253037e529c2968f730972230a001c003048e4aec01f400381e200fc9dd92d1015a0a6c1eb8479002a4a4c8708003002e2e1a001d3bb053643840568479051e066406280c7241a04d40018469170d031e41480c6818b4b449dd829b015a060401d84330bee03dca5280c510d609ec1fb852b045a294c4234199a0424eec14d92d1002a4384011828f015a05f40c0844b007610440cc886b04f60fdc29582a1045a0e6442381f90ade4a1c1de81bd21a24ae20ccc479281e3dac7388467170d03c674e923111660a3c0b5819903e2081c799885101e1081e7a88411075e10cc0fd82bd1cc907ee024929308ae41ec10341f18332) (ReplayFast.packedGroup 6 0x385c0158c4921aa4b447408f3f00a2075202fc0090006009c02f80af08524364002801d21aa10444148e87067a39a202fc003004e017c2c1802b013a07cc70a853f26ba2054857813080bf000c004842921b243540028027082201e402f92d106ce00540704079800602740138411060e0a446ea8e1502aa005a02fcc491d3a0502004c0030592000c0048d75004e02a46b58d692396434441b809d25c234246b98005005500260018009000a02a41558d6b00be35b46b480270596472a02fc0a90006030c86b803d089605f42ac81811d3a4d4c1fd839d037635ac0138d6907ae255418d401d886610c47e740098566000e013803d0006002402f801d049200f401380030012017c00e807d059e01e400e8887084e21ac8bb815d240600541298a55010e203420883af0142022c04485fb051e42fc8a9852d0b55022e20880c52052418c75f853b05bd022620883af0bf60182043c01d00f245dc00a8a55101a021c8bb801514aa480c129815d110e109c43591530a5a02240c3808f018902262088451106a20cc8a39175013d021e8bb8015052a480a03ec03d004e000c004805f003a0b3c01e80270006002402f8079003a221c213886b22ee0574901855b073e0054a2a90b504a6295414a83ff239a13e422f86b50e064d748688837101a10441eb8107024611f419d833f0d2217042ce86651646114473a927906bd01e600e879b059d0076213806d048e017422392311166146414c801d04fe4b4c03e8079030a042c84093490bae19842b484e3020101e691881ab0cc201e200ec0b3084e21ac4438247088e48c414780870116017428c88b3007610441d780890b860074918828f048e221c213886b0822480c12980c1018a023c8318f891d7e0b9409f8016811f00ec208808f21a220dc44d80ca818b41f4a558f8c8183104406080c5014210cc20883af294a45d41c585f710fe4f147b640c18182028476093751f1503062198411075e52942fb80611f01027e2198411075e52942fb93c51f01022e01d84110f36027c045883501824f6c78e94a51d95030679a94a51dad027e7e68f3281171f7c408809f29ae3b4a043c44700ba14644598247010e1994044c1f507ba06140859348803b06140858089013e205c449801d1f9902267698e65038e3caa043d2310356199403cc5690409017e0048003004e00f402f80b3015201e40028087082202241c88d948113001403c8087007e1984331808908220c7410c853b018e0c9c0b48b891a4d022600283af082220343308663007603ac04483bb08be022c29684511066206c19480c0818f3644a318daa818323446de408b82b64c948e692248113203c868881b106e11441bb93c10112365a043c0a900f2198400284110cc603046a18d491a9608c444d4079816612fc212800500f200fc8d984890aae4eec0c0913b09e60a6c33a82a880f34f8474e86610205017e0048003004e00f403c80b300be021c06380a91b2634c46df803b082236b4197808a818f017c01f80e3018e3f0420883af01e6293c0b580f7072a42dc078880f0bf20df207bc4311b22362c29b8186818f3f0401d8dbd1b1e307c9c08dc10bf2161450882591ab1022e2338a14810f017c20883af010e02a46df8d93011636b419784b90506293a045cdbf1b26372c25c834b1b59021e02f803f02b610447e080e3010e031c0798a5501164bfc010805901d64782079c41101e63654a318dae81e703c46c593811b5503c621884110a6e518c07940eb8706303a063cdbd1b1e307c9c08dc114aa022c97f802100b24782043cfc10076104413b83bd101e206c0758431018e03c452a8051010e14dc4fa80f3830e3642078cd9528760d1a075c41100760ef4407881b102e1e346ac8dbd1b1e36a4113842f245a174c250831081c73f0420883af0cb6038c0758d950bf20e1c6d740eb8972230c29b853b0cca36c2071c65b1b8236a4132838b0cca370a063c5f708220ebc25c93c7148e203c29b90ad1aa90286063907680bf028402f80c10152351a050c05f0141031e75c905b056a41e2050c411015236fc1238665246236b46e58dcd051e08ec5fa405f88220ebc7e0805f014203046a18d45086242dc0c382472462205c4078279051e224c95285012355030612381f4814348c4147824701823f0420883af018e0282060cfc108220ebc0608d43048e02842fb94151a7d03060268235088e01745ba815b02360e6417580eb0682177c9a440a18bf2370433293c70472080202fcfc10182017c12380a103ea48c414780c78cca104418e8219018b08ec44d40c19f8210441d7805f048e48c45ba815b023633f4050828f073217dc0df852d08a220d441987df25160db2050c411075e33f46af94691b8101e60598078810f36ac2c28d5480f300240018027007600f403c80a9010e00fc6008d4700ba091c91888b3255209e42fb80a10586347c1a1816104ca04fc53f40a185864fac2b782652331021e0c0844b097e4aec8d9817d1d3a12242ab852b27764b448ed90a70536005401186830d1a1a44911822d0e7e4d4c19881ff0cca165203cc0090896000c25f8027075e00f4054818100be4aec8d9817d1d3a12242ab852b277601e496891db214e0f5c14d80510d061a3434883170b3a1cfc24093530cca166426a83970519017e01d803f1a8e)) (q (ReplayFast.packedGroup 6 0xc788418f8006404a0c3c003201906160018e9a82f7000c7ac41778006403a0b4c0031b110586001900a8283000c804413d80063e82098c003199504b600190148257000c7ae412980063d22092c0031ec1048e0018f3a823b000c7b4411b80063b2208bc0031ebd042e0018e6c8213000c6a9410780063d9a081c003191103fe0018d6681f7000c6cf40f98006304a07bc0031bb103ce0018e3c81e3000c6f640eb800638da072c0031c71038e0018e0081c3000c71940c7800638d2059c0031875023e0018d0e8113000c71d4085800638fa03ec0031c25015e02380031a1e435c33080031af2368499885f70cca369414b8265011e45d2023c00300fa015c023867d1b3640e47868fb1189232446458fe120763d7c1298088808f000c44390d71a7a304c6878d991b3e056c6bc80471aa60f74042842504fa198c6d2822502ce0a1c0598d9d088612fc0739150816718d4394853902e62fb45ee933b15d1027622184bf020102160018053075e368499885f7216e203c408928b1b3a110c14b80b2808f000c4438d991b3e35e422080470af2021421286631b4a089402982270ba621e443b887d102220ac3ce9213077e01a41f0845f093e12a49d494251b3902160018047110e52b46d0407d800601f4157867d21ae02ec00182af0c6a45dc1ee804b047e09c4153845315f101f602b807d000640ac6cd90391c6a3a8404290d51ebe044c02982f8810b000c7508fe1008a40ac17a903b252e20543d993ec803b106c00e407d8006021421380e11dba396c6f68f1110d63b2403e8f13013a031a03ec003084e21ac764857700f9038600191770096038496980cb1cfa384c7da809d1e750386001920304a6038471d8e3922c63892070c0032406094c8bb804b0066022c0708e8d28623a9a045c00301163f92070c0032406094c8bb803301c23f7ca18903081c3000c901825322ee012c019805302260384a18809d1ec9038600182f91e9102160018d291ace343c22080e100a6038c6ce82970109038e0018d9f1b32044c6878053084a110c14b82f91aa609f4331816707ba08944eb8b6d172206cc94140e18006359c0018d991a5203846ce80e30006343c2208053010b02e425c8173010a1eac3e0812c81c7000c0e440e18006367c01b81131a1e014c6d085f71a7a18d4221809f216e45c440c881104a61e740598069051e088490440b388821eac4458085235605ac3938fac80af015c059867d055e10aa02bc00300ae3c3402b80b30006366c81c900b1892322c7f0903b04a616fa02bc0b30006221c31a8d671b3e36242d180571af20f542e78d5304fa013433181d1044a059c5f440578006221c6c48d9f1a1e015c33d881d1022368485b8003110e35e2059c0b301c210e407d8a4481c3000c8dd40b3800602cc070900b01c2031486a8003205640e475083891ebd038600180e101c63e84969812081c7000c6c480e1800603840718fb501c643540018e7d1f5e0e2479d40e3800643549698f110006396c78583891d9103860018d9f0006168c07f8d0e8197000c7c880c780064b4c77740b38006031c8058003018e40e405980c70c6a168c001847920760f5417a8575179a330c5e740c78166000c06580c70242403c74d90112406011463b40c78006031c7da93811f6d031e001842710d6031c045c08b2091031e001931f0006109c43583af22ee480c0198253286238ec75380c71ec9032e0018d0f1a5236649988d9f1b120ab48c840c780ae0672062c0031b3503060898368816f000c7f040b5806e0ed2059c0a1000638947f2863d1fcd02a60018fea8143000c7e8409f800635e204ec57900f9023e43f90b90499022ea558e748113011ca184087835a1f3203ec0f9256602da03cc04902b21e1201fc5690201009e089813c800702d4001401d84ea4d82005c4630013098c0a64003804e000c059800b0012090c01f802b088e01744599231000a14649bd81848013002c00180af00f20024213815d1086221c005809d0006001400e82bf1c320c1c9ba8e1e803b000c03c800b000a00740049177004e480c4438015084e0574421803b082201f4337862b010e14b4228883510220eec22f84fb08ba130406891870a3242fc08b82a50c760c041eb82f10511021e8bb801502ba109c27c83ff230e146485f8177054a0c0486d81b880fb001438b855b165e0ffc0688519217e0a8c152821b0512197c10283d880f3002c04e80a90006009c2088d09074a35b400280791aea226c41982c510363594a1d8d6880f3000c0548027074a00146b9800b1ada10c400480b31a6e10441d787170ab612e403c84f708be32849ae40798152000c0058d6d001202cc69b8027074a00146b98411075e04d40ad821d04a9002e05980090006009c20883af00f2221c03e82431cae00ac86a8ec303aa3b7c072800a80fb002403c842709fe027400187bb004e1e6c0ae8ced24064544421845f04a61c0c183935d102e14a43f2807d0b06212c83681c50ac501f6a6b81f680f3027405980a90012000c0138d371a120e94225817d09124eec002801f2345017e1e985db079d002600180270822002402f80b30486163401580051dd210cc86a833d1d85017e0048003004e00ec1d7805f00f23f1c04e8e170056312486a8e81038e3cfa03cc05f0012000c01383af013a) (q (ReplayFast.packedGroup 6 0x20414a81c70506034682690d6804b0014012807501a2087c17181af047d034606980bb004a337406880630479034605d842721b208dc1558074812f1bf40688100808b04646488220804b026c05d80d3004a086402280970376107c385822b025208cc168865b03fd025e0ac842722a2025c96a815f0e0617d412981f120da040a022c219004a034c05d809b007a018c1388045046509c6115803d00c60884022c65b0089086604d8218847f12dc0a385888433009406980bb007a018c10c8c9104660884115c4b7083616ba10cc03d00c604643858219046620a40ec421980c609ec32d81a787ba19743908265169d046601b8220812f01ac2138118808b06ec385841f008a17e404b800305bd025e0fa81ff04e2025a022c12902164a7c02285f904ca517a012c0250cb60dc20b9c7070e16083a045c1bb08c6472c40a90af04560bea012c08b02e6022c06981a703760a9c25b8024834f02ec6488037028e0a9c38584b70b11065685b91cb043105ce13285f9013608cc01d81a7032a0882045c3dd01a602ec0ae84270116210c11f408b884e02ec0ae8b5f024e022c138817306130bec100417387ba05cc5738343171909c694f8308847f049c11f8271163e0c4694f81ff061315dc09442fba9560492012c70b028e0092153c201087e064a012d29f004906be32e82fa815742c405541958e1615d4a2f40d38122020486b80ad81a60a042fc80ad013d034e32d80fa8177026400380bb04ed009623180248177020405d865b0132001411c819501a606d435481fa81a7026418480d3032a001411c81ad03f606bc40c85f92956046c906813504ca12dc327410583f611e40ee811f28fd034e184809901a60a9a05ec491020a02f2184c08106c90c1e2bb826121350bee384823a80af070c08540078136026400380570369001e048800685eb11940fa40078132001a16ec2e5002d001e16e82f50852015c003886b0235001e040802f00ae07ec20c846305ba0bd4214827f099621440fd811f08f207740898a332402001a17ac05704e50b7602b82f5013217dc02b8441010200bc0fd841f075e0b7217ac09904710bc6066824285cf14340f640718da62d340388aa885c7026c2c142e18956160a16fc57d078209d4a2d42cb8882064a02bc0810316015c037802f0596106422082e285970b2c02b8c4900ae02040c5806f005e07d416dc50d0f5a42549d942cb81360b6c040818b00ae01bc017844105be160c20c8829046e324416542df8102062c02b806f005e0b6c20c8441075e17dc16ed1fd23950b6e040818b00ae01bc017844105b3064c03a42d18aee00e411388ec80af02040488056859f14340fa42cd905208da165c33d04910aae01d82aa85730ec415c42c588420d72136c14304d903be3df80ee857f00ec1bd40678602019a15dd0b92951039e31480e680af015c2658441013e05d417142ad86fe472a077c89922ba03ba150c099005d062654d80ba80af00bc0c58364805f00bc02b80c7035a16cc0c48c491922087c0ddc117033b52ac05b418980a6079c01b8117016e0ebc0ce40378436079c089803710d6103c05b919100064ffa017c02f04e602ec069c1fb007606ac213888710d6077408f811b0226119c172818904720acc20d82750afa034a0c4c88703ba109c435811b05ca09fc0c48a2f132a28ca0c4c25d0235032e04d8224808f109c43590d9025607540e4402f808e00bc02b407f80fe50ea017c887005e03dc0ae84272406210c12980e301964b4c32f807d010a0a841c682e5027e2a42065c42702ba210c071920304a607dc07b8037284e0222017c053005e026c96981d902ba496c09180cb075e0752017c09b055a062401785828313480c12991770066109c0ae88430376156c0c441bb837607cc095848f046906ee0dd823b046e08f429c8320837706ec0fa8a37021506ee02981bb05560ad69ba8128837708041d781ba8567106c8c841bb833a04920c4c15d084e0e7ca2a81bb216a062486d42ada406094c213815d108633b48a887030d6a0acc23e868d05590ace2c18123046617dc83642ad884e057467691510d6a199438e407f904a1e7403f42ab8226119c05c813f262a49548a1400380060bd2154c00323a902ee00180ba84e3000c13842a780060aea151c00305990a8600184528537000c94842998006463214bc00323090a56001904e8523000c825428d8006337a143c00319ad0a0e0018da28503000c6d042798006366213bc0031e2909ce0018d3c84b3000c6d2425580063a92128c003209109260018f648487000c808423d8006410a11dc00320a108e60018f12846f000c7534235800640c2119c0031f2108c60018fb8844b000c7d7422180063ec210fc0032075086e001902a8433000c81c420f800640fa106c003206d082e0018d9c8413000c823420780063c3a101c003205908060018fe283ff000c7f241fb80063bba0fbc0031c4907d60018e8c83e7000c7ef41f1800632c20f7c003196507b60018ea283d3000c75441e780063a820f1c0031a51077e0018eaa83bb000c72d41d9800639f20e4c0031d3d071e0018fe8838b000c81941c1800641120dfc003207906f600190528373000c7d941b580063b720d8c0031e2d06b60018f0c8357000c78541a780063ed20d1c003205d06660019040832b) (ReplayFast.packedGroup 6 0x22e624819d043d00de05588b302d6022c0f38037035a49a405b40378156022c0f381bf1d3a00dc1069375022d022e918828f037e17ec0249293043e099412687e10fc643448c7808b035a0a5ca60820f016e19940ca408b80924a4c10f8e9d1922022c05b40ab837e02ac0b08019076202dc0ba80c0818b12e415c40c1818a00d415480bf01fa0a3c00693bb079a0832055c0c502ea02aa004c2950032090a001c047005a002408181050182000a06fc1e901be0612001c47900060f5c088870b17a243945c34111859a01d2081c105018204440a0854305e200640814111a1b2322c1f9840f04a604440a8817d101a064a0a8c2c3233d044614a80df0485041608288b302d603040884127852a092425b91c729ad04462a180cd06de01d2082c105116605ac06080030222051c25b841f0e16162426d81c7109e17dc0a8411180ea3d4411b4105a4620a3c459816b0182041411c8265052e08ba082d231051e22cc0b5805d01824b446458253028e12dc117811100e90306949804908f2000c06083d7024e047c082829b1479049e949801527ae43845c340c1a5260124001847925260054223851921c219841ee8b86801300b402380090182049c0a5c273050205b41414127805a011c05280c1001208e47e081fa82270a0c00c8168818300240608273027612dc08940c18012049c060414184ee006409041278012059401a81450842029413b80bf032e098c147811b149609f440f4113a556027a060c0c1014a0482060c019014a09da009c2070382004c0c340aba4620a3c01a80be801702ac9c8400980160aa40048075038e030404f400988c6472c407800905020b04141411188c600ec1c985890a5e1c2c11e400b82ea0aa408882830016071a088c6610222027c01a8263058a01cc21682c68223472c01d880f102a206440d90af0f5247ec9c980fb04164f0474e816880d3098c12e8108805b01a401681ad01620882016c04700d200b204cc14b02221edc99e402d805a00ac04c82328207033414a4099805a02c401581fa805b00b40da814f046612dc955400380060bd2016c0b1042e09cc13b810321aa077408d82e502aa1194089802d01321ed2081c21704e610a413b804900f60a5c1298293274a203c8e581fa81db012404f40d380da093a04cc7e518cd01a602380690131030601a9368813300ac05b81c7046601d4549841f0e1621fc44284b7028e42bc66084d9014214bc74e820080d3011c03490d50132031486a80ff21aa0a0c04f8241239502661088157014e002c1194069808e01a411881bf014e0a0c62482db03d101a6023809901da034c03480c504420584624822300aa03040f3406980d2051c12e85fb29ae12dc32787e110321ec48e582ce80d3034c62480ff02d200e4111809f00aa472c231880f1032206c3ce93cb00d20aa4251826881a7034c076c1170212048c62482f30215034e06980c51d3a3124106937503cd034e12e85fb01a63a746249231051e47fc3f087b121a20b9c8e582b503e9034e07f809f055a319a04cc099042210840cb40cb814e08ca04cc0a70245011e07081c50132032c04d8235008e06ac0b68a9b110e034c0954047808e04ac54d810304f1011e076814107620154081804704f103b674e88b3040605aca6b937509721f8c0e487c5110e04bc0a182788137032c04c81c5013603b4212886b023209e2076c12b0356029413c888701a702540e4409b8196026404d866104fa4b4c13c8263084a01b40f983dd02862cc40eb90e5064a025a04dc12b0132032c0e292d3013609e2065c099038a032c09580d3035600640a080ed046a05b4906923111660a3c0b5813503c2086a076c0cb0256026407681cd04f103b608c80d3819604ac0e280ed04f2435411a826501a503b604c80ed046a040e82681f281db098c04c86610346086c0e28421006a055c039879f10364f040a0844705d9032e04c81c50206032c11a826101a600640a09231051e502c3f090d1215a07ca069c21b083e064c06f843d01a5032e949827f002a01240f981c901da06ac12e80ca81db4b440764103820609e208cc0a50355040e04d81c481a7050474e8202813750d40f94099813200ac0f94099813209e486a809b013209e411281c50256034c05881aa81db4dd410140d38f36312410193750391032e08f829b0006133204dc1c5013209e404d81ab0162089204dc21b044a312417981c88133029c1124025800e07cc003802500a7001411a402580a601bc3048025209a0e92012c007004a014e04d8053000e034c20d8279044a012464891770256086c385857d0105024e002807480a7001405d80930122032c1d78053000e09e40d1809b0aea089404c81ab008e086c00180ed024e09ec38581a68197196c00380ca81a7001c04c81aa8177001c0f94093800e08d2012c0930355001e0038025020607a406980bb18920462081c007004a040c0e3411981220a0a081c007004a034c0488283020606fc20c815f24ae435409a82dd020d040e003802501220a0c06980bb25a6057a069c025000e071c0af8025000e0a5405d80d3004a001c08c8c910205046608c8025000e06fc0f491cb035f20543d9850c823304640afc025000e026c1184119804a001c14a80d3017605742138b5f004a001c081d4ab020d034e01280bb000e)))) (q (q (ReplayFast.packedGroup 6 0x23c01784cb022241340448005006d011600f80450222016c016c02d01123244071857d0105016e017801f022200b404480f70262038202cd1cb01c1011600f802d011201f412d802f028e033a017c01f018e007c022808f003e00b4059802f00c603ca022c01f008a022400f8111083a098c01a8557097e050c03987a321a203848c8814d05fa03da022c01f00de015a011c03b242d00864498212803f3a740328091004246cc00f8065089606048f7808c804301942448090803f00f4010844b00ca024425f817f00ca05f4225801f012500862ac817d0896019404891830e66461c25f80d1004251c40368e9d073e4b3c0c0935323b64ec43f886410d2219d4303828b020213c40644021807a00840688e9d276205f42ac947108964d4a010c0d102fa1564a38806508964b4401080150046017402d80590122476c25f8675230e460c34a817f0e4e0e74069804500564eec11692db06620b0c0fc404580ca028403a81c7013e011405381ff0cca08ca068c55902fa148c032809081270a949dd406b814e027a032c005257600ac0498065016e08cc968805d02f2064a032d2bb02fa112c0368065230e00ac03540cb8a5e0a1204bcb2504d9023639f8183011901ae065809e80af034408840438a5e0382009c0f3004a435a000c001000a221c0484001a1aa00140098057008600a413b811b027e0ebca6b82e504ba07543f087b10fa20002021c057000a010c048813f000a041c016879b24064b4c0928253024612e4a5e924a8087015c02182e5000a00b4040879b25a601ac04b81c7038203561d7829e812f070c12e90a30fc21f4411181da80d706e49ba823080af004c00281dd03ea07a402b810b29ae09743f087e30fa21f1403581d9213e095404b818501aa0b540f340d584ba00140f494d70fc61f1403581d9005a1e6c32f81ed0206077a04bc25d000a07a4a6b87e30f8a01ac0ec802d088e3a7402588b303da03d4081809103be0574597406b805a07d4002925725a604d40f3841901be520c8f34013800a00b4214860900d6062c14d80b101aa09fc07e8097031600a40028007005a02c406a9293002a119c934836102d622cc953801281fb062c08f40978176042c223825d012e28c206ac231024602540ec408d870a467a025c05d011a0f4a016c025000a03ca012c02500fa04ac0258089005a4354071402d804a01f402580390446319c3f087d101fa0b9401680f6804b00bc02580890852052486c90d501ee038c15f802505ca0edc06a41498096022413f84292562012c044842902a100be063804b011210a40378099031600ba04cc0f1110e0262025c63501220524071804b22ee06220a8c09901e10526a558110826f132c0484131835e0aca07ec25d273503b69f0813081b301b40d4409981ee05240148099018e036407b80ed0f861ec415840ed81ee036415887b3102a45bc1f0919101c1036607180a50312023a05ac54309b9026601480fd016a03dc04c80e0816b439c0f48005046e00ac1578fc103c652ac055407b800a09ec43582470cb6109c32e83d902e61c845a7402983f605440fd80a5013e055c0fd80a5013e01ec10080b504fe09ec03a8029025102d60fd80a5013e05540b580b503ea052403d8201068620844a28163053e2a6c09440b583f605440fd80a501da01ec100809f2526221c03a80b70a6a033203dc1fb014a027c05a80d901da4b5405b813b096e0e84119815500f605ac949840f23ce01d4132870b100103660fa81fb021e04440588233026e02e40aa816b01b2091c91881c7051e17ec8c581fb014a027c0abc26504ba022a06cc11103f602c411981550306112c03380b5014200640e3829d0cb6069406c83d9147505560888a4f1166028400c81c6816b07ec052809f04a6055405a81f482ab094c0fd80a5013e02c44438233016e0af409d80750e1603340c98191033e2a0205ac0b1046609fc13d80750252052405a40d9823e07ec06c8151816208ca06cc111089607bc0f8806701b2028400c81c7053a467c93d833b066e0b4a06cc1110896019c03681ef03e201741028247255214642dd83ab06620cdc34580d9068a0d5a067c5f9019e12dc444409d8c1202ba023c44704fa01b4212809d0366491c2e882ef2785001e00380468007001c0014037800e00da095c0070545044600381f681ef001c07b40f3800e03ca078c00701e103ae00380ea81cb001c07240e3800e038a070c00701c1031e00380c68167001c059408f800e023a044c00701110216003808480fb001c03e4105817e49dc1364103887a079200bc007002d03f600384cb002f18d400b4083800e221c063870b083e020a060c0a5047102ee11b8185000a00640f44091800e005a040c007000a005a012c00701ee11a40fb4007800e024404082a1004902ae0ec886b021501162fb818c800f02440038279004a110402280bb08320cf2045c3390251011602280070116435411a408b800e04aa022c2cb004900b60ac931305c1009600380250389005e01b8003008e031c0fb804501ee022c0aa8419002e0b94016404583ee472c40a90af008a022e1158088808b118c20c8c4901e2150c922400b82ae002a01bc00301e6023c0fb82d7018d00b686a80e28007011c01682af000606fc055803702c20ec400c8055008a045c04581d503cd) (ReplayFast.packedGroup 6 0xc8268017084602840f980198bf2031200bc00b097200f400180090846003c123904d16ea22cc003809102d6071c0238267015222c42ad801703e9003e00180091f8200a2004c075000603040058003005e0a34004841d007a007c5ba8cd5047a090c14a84b90bf60ae2004c00b005e003c001841d007a0ebc182830105fe087c0138237001a08e400f839902b616b411e932528aa06dc25c852d047605ac1e38243048e0a5421e8008802f056c992400f801e007c0018035028a00bc01b823c802300340a0400f8182000a006c0a50005002639492408007002c021800300660034004800f002e0a5c13a80112462018c32e8a4f14aa05cc0b5805100ae005400e81ac801f002c00482af084e221c007811b015604e42fc8265007200b400c403980161974527811d02d61c1c00ec38f00b100462fc828f281642e4014887f0039003e02d8009801608e4124800f110e08dc004810f0cb62954128805105f1003e0058249038608e410f813b096e002412e844d0cba4b3411d87fb0e12522a006c0330006010c006800f0086000c019800d0022005e08b8015828e0052008c043000600cc006801700210036005801f001a45e2008c0112956071c32e80a88023000c01c857d00220c4201cc03904c24aba01cc2bb10fd00ce005804300660a0c0a5801f041612e401c80fb0cca0964030805302d10186005803901f6199412c80430066052c00f820b05020a0c2fb8003021248c4147819b281500e6005804300660a0c001810905024cac0b49231051e502c95983068067000c08480430502196c07d830705761f3a001c043000602b4005804300060a040a585f9003e082c25c803302d2118415c82788067002c021800302960a04141801f041610f413285f9116648c41a1828f058625142308060800700cc014920d026a00e40018239096e4aac017400380162a6c001403980162a6c10f800384ca01ec0014033801621ac1f98067241a04d4207827b1536073c01e801f192200cc95b8065002a08340f380b7007206fa032c01f047a022c11b829500730ebc10e4033850e0a3400ac265019d004632d81c6801f007c11e8249043e0974007829f046e436403a840f0072196c14a843d06790036005801514aa0124019800b002a2954006880d00920994032830909720044a294065821652ac0fa40118bf21f1c3e287e5261e00440e183f1083604a2019c295047a09249ba8236801b002c918828f116605ac02480330bf2099403285f9097209343f087e30fa21f140978133027e003408581f509ca15f403b406583da04fc06b40198016041c00c817a80c7002c0a0827503864c3c3f087b10562019400c806303d10196005818500c7221c001405ba95600a2004c00b00120a5411c8249116604e404a816b046e049c443821e80b30d8c3fd9095217252ba02bc1b1047604b408e81390762070c0ea930f03be1f8c44387c523ce083a023c00b0bee017422387290a72223a021c001008e05a4021801f041612e402b866304b1015e10580050506014e33c8278808f002c0008043003e082c25c80050506111c02e85fb0cc60964394888f0a7209e2021c00b000203e401e804704b2010c040842501b21c5c33a832b2569010e005800104e6082c0b8800500860a0c04d809f24d2078c1358109009a19843a1404780160014000804304e60a0c023820b0a7a10f4394866128b2215c44991c50b420812023c00b00a605ac0028001008609cc07c803d0122026c21280d9022a152c04f926903c6092c14c8eb1071e011c0d08069010d014e0058005000222cc02140459166002a021c11300150106918800a8073087c124822904a10026004800a805f014c003402d916648c40b5828f01ad00960058263005d004e036800b8026007c00580c700820d92009c0130222117c01680f3004a023c20e80350776203c1d793c901d5004e00580c7008a109401c802d01e6009404780eb0026038402b80f702b604448ce93e9010a170c369872901de0f744eb804317d9015e070802d01e600940478111004f119c0134013805a004a022c039005a03cc0128045011d010e12b912308b900e601680f3004a0d92016c057011e010c02b808f005a01f400580c702ba109c01c82231086038a01cc057011e002c063815d084e210c071803900ae023c016807d000a0224088841b061900b600580c7084e03ac01690d901c603dc06a811080af01bc1b2806f000a011602b80888087002c0638041884e0262016c00b1536031a005c111026e001401680f1003e02bc01680f1003e03ac259800b026a04dc00280890e160104042904d011e056407b80a30cca0392016c137000a00b4044400b822204dc0028089001603c4016c0e1029e02d2005c137000a007c02180e3015e04dc00280890016023c088802d0dc203da005c1370072007c07584b3000a002c0444043803e03ac09b80050112010c07b8265008a01f4906808f02a60382022c137000a0224157809c8087011400f80eb096604dc002808900b201f4648808f0017010c0054059826e001400f82af015d011601d81108083044402080f1003e03ac09b80050112016440a90af09ea118c07040418a8e04dc00280cd011100de25980ca805f010420e8073017e1e9c3cf828f0fca425404b401f803e011486b801f008a)) (q (ReplayFast.packedGroup 5 0x1ac015919d00e200ac0028077005610940ad84fb0e220f0c017804d003e02f491c800500e2018402c92630ba2072c07480370bba091201bc62b03f900be031815b00e201d40158609000a00bc03e943b090a2074408803b08be467425c80368077007c1e1802b000a203401d805500464d6c1df83e10212014c2bc865f01f501f600f802d014e082a03dd3a30cbe1b8a03bc4b1006f00dc0538053803e082c141867904b100de00f802d006e19e4029407580c601ce0358071809245da035c06b007101b6304802e80c7007c0318090809700ac03a400b805200ac02b800104e5000e001804b001501a6076800a80cf000c04e406581b2002a031c00306e1018600180c280bb000c164405b8c76002a02cc0030aa5015e00182168027004c0734053800635d2028ccd50015011e28c800a8057002c001802a8087000c8d8800a807f488c0054039800608ca01bc003046100d600182248067004c080403180060762016c00303710096001813c803b004c0184017800603fa006c4470015002602e800a8007002400f80290016002400f800300de0a64225802480130024330800d001200140488011884a003e1ee8018801b004400781290016003425c801100120014048809b002e00a40e381ff0142056c3cb8679021a515405440178016003400480050136005c12a817701720ec402a943b03a6207200bc00b001a0024002809b044e005c0c7807f03d1005e005800d09720024002809101361824001801701760614a1d87970cf2209408681df28aa04d412f85fb0c9d005e9ba800c80230f7400480050122109400c800f000600440bd81eb02ed00460058009000a026c001841d001a00d4a1d816f1039003e0068011001e000c00e841d002d00760058009000a024421283dd003212e404d81c7014219e433180a88033002c009844726920f4491888b301ea00fa00bc00b09720024002809b000600d41d7802703d2095421e85fb01b620c40c287c90fce111c02e810480231984004400f8016003c0268009001a001404d800300de0a445ea83dd0af617ec0628176801f002c026800904fa00142e183dd0af60744008800b001200142e1857b01360034048815b001e02f4331818f037a03bc1744011801600240028010801f002c00480050b8615ec04d800d0122000c0ad80bd0cc603bc5eb8071025900360058009000a026c00181c10402009c0f6800d009a09f4330866302ce06641ee82090af61b4c0c381d10da900360048201000a000c0e09435024900260018009001a003c00f904d04010036001801d02320034001800908460062006c01d002e0034090401d8012) (q (ReplayFast.packedGroup 4 0x11c0228041000a109407a803300260c7c30d861f0086309427c84f30036085406e804f0039004600880fb02d2001400c8282801f003c105807f02d1008e015804b0052007c033401998fe002a00bc0a70015003e00181e2801700e40158001002e000c01880270069000e001800b004605a40538024800700f40078045005200ac00c8425000a003400580690086000c1bc80f500ca145c245824b06ea491a00cc00f00520204015400f803200140158073001e006400f800904de44a418580050056002c034806b00920564028848d244201e200cc09100e201640ad800f003e0024006800b00d200f402f801906060c3c189803e80331094910849326b21164019400f801e00ac011806a801f020400c803900561094005800f0049006600c8023001646a200cc02307ba016421280188047221c00ac081005602dc00a804a8017008c016800b002e000401580288017008c058800a805b015c011c02301220014015802f003e02dc02c820100de10dc04f90d505b1008e038806b004601b4015402380e2056c017804d003e0f0c05e83d7006e117c02c8005007601cc011820b0972014a011c01f078600144068055083a008c24280a700590166015806a8077156c239847502b62cbc38b84c306920a24175889700f628fa01bc07102b6) (ReplayFast.packedGroup 2 0x540118001002e001400380110006197c12c80050506002400f805c801305a4005820b001e19e4a1d82b707de0bda001c011000614b402d84830cbe09640028283001601140b5851704161ca421e85110042215a001c01100b603e4001800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34111 : (runProg 6 (evenMask 217) (s34111,get4 s34111 0) p34111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h13 h21 h30 h36 h68 h85 h98 h104 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u77 := (R u13 Z618 13)
  have u27 := Z1360
  have u91 := Z1361
  have u29 := (R u30 (R u21 (R u13 Z1455 13) 21) 30)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s34111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3603,(R Z7763 u98 98),(R u1 Z3 1)⟩,⟨Z934,Z4652,Z934,Z934⟩,⟨(R u101 Z1896 101),Z6044,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2734 101),(R Z7087 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨Z1140,Z5091,Z1140,Z1140⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6362 u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2932 121),Z7232,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4188,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),(R Z5340 u29 29),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2385,Z6710,Z2385,Z2385⟩,⟨Z3155,Z7455,Z3155,Z3155⟩⟩,⟨⟨Z768,(R Z4432 u36 36),Z768,Z768⟩,⟨(R u91 Z1592 91),(R (R Z5653 u29 29) u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2564,(R Z6997 u98 98),Z2564,Z2564⟩,⟨Z3313,Z7560,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,Z7785,(R u65 Z25 65)⟩,⟨Z989,Z4708,Z989,Z989⟩,⟨(R u37 Z1914 37),Z6086,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2788,Z7117,Z2788,Z2788⟩⟩,⟨⟨(R u8 Z362 8),Z3858,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1194,(R Z5137 u29 29),Z1194,Z1194⟩,⟨Z2229,(R Z6466 u108 108),Z2229,Z2229⟩,⟨(R u57 Z2950 57),(R Z7266 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4268 u29 29),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1398 27),(R Z5377 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2429,Z6903,Z2429,Z2429⟩,⟨(R Z3208 u94 94),Z7474,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z800,(R Z4486 u29 29),Z800,Z800⟩,⟨(R Z1653 u94 94),(R Z5679 u29 29),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2594,(R Z7013 u104 104),Z2594,Z2594⟩,⟨Z3373,(R Z7652 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R Z7808 u104 104),(R u1 Z42 1)⟩,⟨(R Z1039 u68 68),(R Z5014 u36 36),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1974 37),Z6154,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2831 u56 56),(R Z7152 u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,⟨(R Z1223 u56 56),Z5178,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2307 101),(R Z6558 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7291,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u13 Z678 13),Z4320,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1446,Z5461,Z1446,Z1446⟩,⟨Z2447,Z6940,Z2447,Z2447⟩,⟨Z3260,Z7507,Z3260,Z3260⟩⟩,⟨⟨Z830,Z4536,Z830,Z830⟩,⟨Z1737,(R Z5708 u36 36),Z1737,Z1737⟩,⟨Z2646,Z7029,Z2646,Z2646⟩,⟨Z3443,(R Z7670 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7828 u108 108),(R u65 Z130 65)⟩,⟨(R u21 Z1102 21),Z5067,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2126,Z6295,Z2126,Z2126⟩,⟨(R u120 Z2898 120),Z7197,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,⟨Z1307,(R Z5256 u29 29),Z1307,Z1307⟩,⟨Z2358,(R Z6622 u104 104),Z2358,Z2358⟩,⟨Z3100,Z7428,Z3100,Z3100⟩⟩,⟨⟨(R (R Z718 u77 77) u94 94),Z4372,(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,⟨(R u30 (R Z1522 u29 29) 30),Z5506,(R u30 (R Z1522 u29 29) 30),(R u30 (R Z1522 u29 29) 30)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6958,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3291,(R Z7541 u104 104),Z3291,Z3291⟩⟩,⟨⟨Z908,(R Z4588 u36 36),Z908,Z908⟩,⟨(R u37 Z1875 37),(R Z5773 u36 36),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u120 Z2684 120),Z7051,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3521,(R (R Z7742 u98 98) u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R (R Z7769 u104 104) u108 108),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),Z4668,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),(R Z6062 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,Z7091,Z2753,Z2753⟩⟩,⟨⟨(R Z348 u72 72),Z3817,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5108,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2193,(R Z6370 u104 104),Z2193,Z2193⟩,⟨(R u121 Z2938 121),Z7237,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4204,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z5351,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,⟨(R u30 Z3174 30),Z7460,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R Z776 u77 77),Z4446,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1606,(R (R Z5664 u29 29) u36 36),Z1606,Z1606⟩,⟨Z2571,(R Z7001 u104 104),Z2571,Z2571⟩,⟨Z3323,Z7564,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,Z7794,(R u65 Z30 65)⟩,⟨(R u4 Z1008 4),Z4939,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u101 Z1941 101),Z6094,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2793 120),(R Z7131 u98 98),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z3862,(R u8 (R u4 Z366 4) 8),(R u8 (R u4 Z366 4) 8)⟩,⟨(R Z1198 u85 85),(R Z5154 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2236,Z6486,Z2236,Z2236⟩,⟨(R u57 Z2956 57),(R Z7270 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u13 Z622 13),Z4280,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u27 Z1403 27),Z5410,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2433,(R Z6909 u104 104),Z2433,Z2433⟩,⟨Z3219,Z7478,Z3219,Z3219⟩⟩,⟨⟨Z809,(R Z4496 u29 29),Z809,Z809⟩,⟨Z1657,(R Z5687 u29 29),Z1657,Z1657⟩,⟨Z2616,(R Z7017 u108 108),Z2616,Z2616⟩,⟨Z3380,Z7656,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R Z7812 u104 104),(R u65 Z66 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u29 29),(R Z5020 u36 36),(R (R u21 (R Z1063 u5 5) 21) u29 29),(R (R u21 (R Z1063 u5 5) 21) u29 29)⟩,⟨(R u101 Z1998 101),Z6174,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2840 120),Z7160,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z475,(R Z4084 u36 36),Z475,Z475⟩,⟨(R u120 Z1236 120),Z5190,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2325 u77 77),(R Z6570 u104 104),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7403 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u30 Z683 30),Z4328,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R Z5467 u36 36),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2452,Z6944,Z2452,Z2452⟩,⟨Z3265,(R (R Z7523 u98 98) u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u65 Z859 65),(R Z4556 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1788 u36 36),Z5736,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,Z7033,Z2656,Z2656⟩,⟨Z3449,Z7675,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u36 36),Z3776,Z7834,(R (R u4 Z165 4) u36 36)⟩,⟨(R u30 Z1106 30),Z5073,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2135,Z6314,Z2135,Z2135⟩,⟨(R u120 Z2907 120),Z7203,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z504,Z4148,Z504,Z504⟩,⟨Z1331,(R Z5274 u36 36),Z1331,Z1331⟩,⟨Z2369,(R Z6644 u108 108),Z2369,Z2369⟩,⟨Z3105,Z7432,Z3105,Z3105⟩⟩,⟨⟨(R Z723 u94 94),Z4388,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1558 27),(R Z5529 u29 29),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),(R Z6975 u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3297,(R Z7545 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z918,Z4604,Z918,Z918⟩,⟨(R u37 Z1880 37),(R Z5780 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2688,(R Z7072 u98 98),Z2688,Z2688⟩,⟨Z3546,(R (R Z7746 u98 98) u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R Z7773 u104 104),(R u1 Z17 1)⟩,⟨(R u91 Z970 91),Z4682,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1906 37),(R Z6070 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R Z2775 u56 56),Z7109,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u8 (R u4 Z354 4) 8),Z3823,(R u8 (R u4 Z354 4) 8),(R u8 (R u4 Z354 4) 8)⟩,⟨(R u21 Z1151 21),(R Z5115 u29 29),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2217 u108 108),Z6390,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2942 121),(R Z7251 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z578,Z4228,Z578,Z578⟩,⟨(R u91 Z1389 91),(R Z5356 u29 29),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2407,(R Z6894 u108 108),Z2407,Z2407⟩,⟨Z3192,(R Z7464 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u8 Z786 8),Z4464,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1631,(R (R Z5669 u29 29) u36 36),Z1631,Z1631⟩,⟨Z2582,Z7005,Z2582,Z2582⟩,⟨Z3337,(R (R Z7644 u98 98) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R (R Z7800 u104 104) u108 108),(R u65 Z34 65)⟩,⟨Z1022,(R Z4954 u29 29),Z1022,Z1022⟩,⟨(R u37 Z1960 37),Z6112,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2799,(R Z7137 u104 104),Z2799,Z2799⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3868,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1202,Z5162,Z1202,Z1202⟩,⟨Z2276,(R (R Z6538 u98 98) u104 104),Z2276,Z2276⟩,⟨(R u121 Z2976 121),(R Z7277 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u13 (R Z643 u5 5) 13) u29 29),Z4290,(R (R u13 (R Z643 u5 5) 13) u29 29),(R (R u13 (R Z643 u5 5) 13) u29 29)⟩,⟨(R u91 Z1423 91),(R (R Z5444 u29 29) u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2437,Z6914,Z2437,Z2437⟩,⟨Z3236,Z7484,Z3236,Z3236⟩⟩,⟨⟨Z816,(R Z4508 u29 29),Z816,Z816⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5692 u29 29),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2627,(R Z7021 u108 108),Z2627,Z2627⟩,⟨Z3415,(R Z7661 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3750,(R Z7816 u104 104),Z88⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u29 29),Z5029,(R (R u21 (R Z1068 u5 5) 21) u29 29),(R (R u21 (R Z1068 u5 5) 21) u29 29)⟩,⟨(R (R Z2032 u36 36) u56 56),(R Z6202 u104 104),(R (R Z2032 u36 36) u56 56),(R (R Z2032 u36 36) u56 56)⟩,⟨Z2858,Z7167,Z2858,Z2858⟩⟩,⟨⟨Z482,Z4098,Z482,Z482⟩,⟨(R u120 Z1245 120),(R Z5196 u29 29),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2342,(R (R Z6602 u104 104) u108 108),Z2342,Z2342⟩,⟨Z3052,Z7407,Z3052,Z3052⟩⟩,⟨⟨(R u30 Z688 30),Z4340,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1514 30),(R Z5472 u36 36),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2460,Z6950,Z2460,Z2460⟩,⟨Z3271,(R Z7527 u98 98),Z3271,Z3271⟩⟩,⟨⟨Z887,(R Z4566 u36 36),Z887,Z887⟩,⟨Z1814,(R Z5759 u36 36),Z1814,Z1814⟩,⟨(R (R Z2672 u36 36) u56 56),Z7038,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3491,(R (R Z7733 u98 98) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3786,Z7840,(R u8 Z261 8)⟩,⟨Z1111,Z5079,Z1111,Z1111⟩,⟨Z2143,Z6328,Z2143,Z2143⟩,⟨(R u120 (R Z2911 u104 104) 120),Z7209,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z509,Z4160,Z509,Z509⟩,⟨(R Z1354 u94 94),(R Z5317 u36 36),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2375,Z6674,Z2375,Z2375⟩,⟨(R u121 Z3136 121),(R (R Z7446 u98 98) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u13 Z728 13),Z4400,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨(R u27 Z1571 27),(R Z5587 u29 29),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2547,Z6979,Z2547,Z2547⟩,⟨Z3302,(R Z7550 u108 108),Z3302,Z3302⟩⟩,⟨⟨Z924,Z4620,Z924,Z924⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5789,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2693,Z7076,Z2693,Z2693⟩,⟨Z3570,(R (R Z7753 u98 98) u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7781 u108 108),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),Z4690,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1910 37),Z6078,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2779 u56 56),Z7113,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3833,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1180,(R Z5131 u29 29),Z1180,Z1180⟩,⟨Z2222,(R Z6456 u98 98),Z2222,Z2222⟩,⟨Z2946,(R Z7256 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z592,Z4252,Z592,Z592⟩,⟨Z1394,(R Z5362 u29 29),Z1394,Z1394⟩,⟨Z2416,Z6898,Z2416,Z2416⟩,⟨Z3201,(R Z7468 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u8 Z794 8),(R (R Z4476 u29 29) u36 36),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1649,(R Z5674 u29 29),Z1649,Z1649⟩,⟨(R Z2590 u98 98),(R (R Z7009 u104 104) u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3352,(R Z7648 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3692,(R Z7804 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1033,Z4988,Z1033,Z1033⟩,⟨(R u37 Z1970 37),(R Z6130 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,(R Z7148 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3885,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u8 Z1209 8),Z5172,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 (R u13 Z2291 13) 37),(R Z6546 u98 98),(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,⟨(R u121 Z2980 121),Z7284,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u30 (R u13 Z674 13) 30),Z4304,(R u30 (R u13 Z674 13) 30),(R u30 (R u13 Z674 13) 30)⟩,⟨(R u91 Z1427 91),(R Z5451 u29 29),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2441,(R Z6936 u98 98),Z2441,Z2441⟩,⟨Z3251,Z7503,Z3251,Z3251⟩⟩,⟨⟨(R Z825 u72 72),Z4524,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1733 u36 36),(R Z5697 u29 29),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2641,Z7025,Z2641,Z2641⟩,⟨Z3432,(R Z7665 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R Z7822 u108 108),(R u65 Z125 65)⟩,⟨(R u21 Z1098 21),Z5058,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2102 121),Z6224,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2890 120),(R Z7192 u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z486,Z4124,Z486,Z486⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5249 u29 29),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2353,(R Z6610 u104 104),Z2353,Z2353⟩,⟨Z3075,(R Z7424 u98 98),Z3075,Z3075⟩⟩,⟨⟨Z708,Z4352,Z708,Z708⟩,⟨(R u30 Z1518 30),Z5492,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2471,Z6954,Z2471,Z2471⟩,⟨Z3280,(R Z7531 u104 104),Z3280,Z3280⟩⟩,⟨⟨Z901,(R Z4580 u36 36),Z901,Z901⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z5765 u36 36),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R u120 Z2678 120),(R Z7045 u104 104),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3512,(R Z7738 u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3794,Z7847,(R Z295 u72 72)⟩,⟨(R u30 Z1115 30),Z5085,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6339,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2926 57),(R Z7228 u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4168,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1367 27),(R Z5330 u36 36),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2379,Z6698,Z2379,Z2379⟩,⟨(R u121 Z3143 121),(R Z7450 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z757,Z4420,Z757,Z757⟩,⟨(R u91 Z1585 91),(R Z5596 u29 29),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2557,(R (R Z6993 u98 98) u104 104),Z2557,Z2557⟩,⟨Z3306,Z7555,Z3306,Z3306⟩⟩,⟨⟨Z930,Z4640,Z930,Z930⟩,⟨(R u101 Z1892 101),Z5820,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7080,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3578,(R Z7757 u98 98),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3604,(R Z7765 u98 98),(R u1 Z5 1)⟩,⟨Z935,Z4656,Z935,Z935⟩,⟨(R u101 Z1898 101),Z6046,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),(R Z7088 u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u8 Z308 8),Z3813,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1142 u85 85) u94 94),(R Z5092 u36 36),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2170,(R Z6364 u98 98),Z2170,Z2170⟩,⟨(R u121 Z2933 121),Z7234,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4192,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z5341,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,Z6884,Z2388,Z2388⟩,⟨Z3158,Z7457,Z3158,Z3158⟩⟩,⟨⟨Z770,Z4436,Z770,Z770⟩,⟨(R u91 Z1596 91),(R Z5656 u29 29),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2565,(R Z6998 u98 98),Z2565,Z2565⟩,⟨Z3317,Z7561,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,Z7787,(R u65 Z26 65)⟩,⟨(R u4 Z1001 4),Z4724,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1915 37),Z6088,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2790 120),(R Z7128 u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u8 Z363 8),Z3859,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1195 u85 85),(R Z5138 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2230,(R Z6468 u108 108),Z2230,Z2230⟩,⟨(R u57 Z2951 57),(R Z7267 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4272,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u27 Z1399 27),(R Z5379 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2430,Z6905,Z2430,Z2430⟩,⟨(R Z3209 u94 94),Z7475,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z804,(R Z4488 u29 29),Z804,Z804⟩,⟨(R Z1654 u94 94),(R Z5680 u29 29),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2600,(R Z7014 u104 104),Z2600,Z2600⟩,⟨Z3375,(R Z7653 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R Z7809 u104 104),(R u1 Z43 1)⟩,⟨(R Z1040 u68 68),(R Z5016 u36 36),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1995 101),Z6156,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2836 120),(R Z7154 u108 108),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z462,Z4072,Z462,Z462⟩,⟨(R u120 Z1231 120),Z5180,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z2310 101),(R Z6560 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7399,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u30 (R u13 Z679 13) 30),(R Z4322 u29 29),(R u30 (R u13 Z679 13) 30),(R u30 (R u13 Z679 13) 30)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),Z5462,(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨Z2448,Z6941,Z2448,Z2448⟩,⟨Z3262,Z7508,Z3262,Z3262⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4544,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1765,(R Z5714 u36 36),Z1765,Z1765⟩,⟨Z2647,Z7030,Z2647,Z2647⟩,⟨Z3445,(R Z7671 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z3762,(R Z7830 u108 108),(R u8 (R u4 Z146 4) 8)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5070,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨Z2128,Z6302,Z2128,Z2128⟩,⟨(R u120 Z2900 120),Z7198,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z498,(R Z4142 u29 29),Z498,Z498⟩,⟨(R u30 Z1319 30),(R Z5257 u29 29),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2365,(R Z6626 u104 104),Z2365,Z2365⟩,⟨(R Z3101 u108 108),Z7429,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),(R Z4376 u29 29),(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u30 (R Z1524 u29 29) 30),Z5507,(R u30 (R Z1524 u29 29) 30),(R u30 (R Z1524 u29 29) 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6972 u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u120 Z3292 120),(R Z7542 u104 104),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z909,Z4592,Z909,Z909⟩,⟨(R u37 Z1876 37),(R Z5774 u36 36),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u120 Z2685 120),Z7052,(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3522,(R (R Z7743 u98 98) u104 104),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R Z7770 u104 104),(R u1 Z11 1)⟩,⟨(R u27 Z954 27),Z4672,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),(R Z6064 u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2758,Z7092,Z2758,Z2758⟩⟩,⟨⟨(R Z349 u72 72),Z3820,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5109,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2207,(R Z6371 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2939 121),(R Z7248 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4208 u29 29),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),(R Z5352 u29 29),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2403,(R Z6891 u98 98),Z2403,Z2403⟩,⟨(R u30 Z3178 30),(R (R Z7461 u104 104) u108 108),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z777,Z4448,Z777,Z777⟩,⟨(R u30 Z1620 30),(R (R Z5665 u29 29) u36 36),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2574,(R Z7002 u108 108),Z2574,Z2574⟩,⟨Z3325,Z7565,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R (R Z7797 u104 104) u108 108),(R u65 Z31 65)⟩,⟨Z1011,(R Z4940 u29 29),Z1011,Z1011⟩,⟨(R (R Z1957 u98 98) u104 104),Z6098,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u120 Z2794 120),(R Z7133 u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u8 Z367 8),Z3863,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1199,(R Z5155 u36 36),Z1199,Z1199⟩,⟨Z2239,(R Z6534 u98 98),Z2239,Z2239⟩,⟨(R u121 Z2973 121),(R Z7271 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u13 (R Z639 u5 5) 13) u29 29),Z4284,(R (R u13 (R Z639 u5 5) 13) u29 29),(R (R u13 (R Z639 u5 5) 13) u29 29)⟩,⟨(R u27 Z1404 27),(R Z5431 u29 29),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2434,Z6911,Z2434,Z2434⟩,⟨Z3232,Z7480,Z3232,Z3232⟩⟩,⟨⟨Z810,(R Z4502 u29 29),Z810,Z810⟩,⟨(R Z1658 u94 94),(R Z5688 u29 29),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2618,(R Z7018 u108 108),Z2618,Z2618⟩,⟨Z3384,Z7658,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3743,(R Z7813 u104 104),(R u65 Z67 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5021,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1999 101),Z6178,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2841 120),Z7161,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,⟨Z1238,Z5191,Z1238,Z1238⟩,⟨Z2329,(R Z6572 u104 104),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7404 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z684,(R Z4330 u36 36),Z684,Z684⟩,⟨(R u30 Z1511 30),(R Z5468 u36 36),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2454,Z6945,Z2454,Z2454⟩,⟨Z3267,(R (R Z7524 u98 98) u108 108),Z3267,Z3267⟩⟩,⟨⟨(R u65 Z866 65),(R Z4560 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1799,(R Z5754 u36 36),Z1799,Z1799⟩,⟨Z2662,Z7034,Z2662,Z2662⟩,⟨Z3462,Z7676,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3780,Z7835,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1108,Z5074,Z1108,Z1108⟩,⟨Z2138,(R Z6318 u104 104),Z2138,Z2138⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z7205 u98 98),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z506,(R Z4152 u36 36),Z506,Z506⟩,⟨Z1347,(R Z5276 u36 36),Z1347,Z1347⟩,⟨Z2370,Z6656,Z2370,Z2370⟩,⟨(R u57 Z3106 57),Z7433,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z724,Z4392,Z724,Z724⟩,⟨(R u27 Z1559 27),(R Z5545 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),Z6976,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3298 120),(R Z7546 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z920,Z4610,Z920,Z920⟩,⟨(R u37 Z1882 37),(R Z5782 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2690 120),Z7073,(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3563,(R (R Z7747 u98 98) u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3635,(R Z7774 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z971 91),Z4684,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1907 37),(R Z6072 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z2776 u56 56),(R Z7110 u104 104),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u8 Z355 8),Z3824,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u21 Z1152 21),(R Z5127 u29 29),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2219 u108 108),Z6394,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2943 121),(R Z7252 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z580 4),Z4230,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R u91 Z1390 91),(R Z5357 u29 29),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2411,Z6895,Z2411,Z2411⟩,⟨Z3195,(R Z7465 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z787,Z4468,Z787,Z787⟩,⟨Z1640,(R (R Z5670 u29 29) u36 36),Z1640,Z1640⟩,⟨Z2585,Z7006,Z2585,Z2585⟩,⟨Z3339,(R (R Z7645 u98 98) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3689,(R (R Z7801 u104 104) u108 108),Z35⟩,⟨Z1026,Z4957,Z1026,Z1026⟩,⟨(R u37 Z1961 37),Z6114,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,(R (R Z7145 u104 104) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3875,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R u8 Z1204 8),Z5163,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z2278 37),(R (R Z6540 u98 98) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),Z7278,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u29 29),Z4292,(R (R u13 (R Z644 u5 5) 13) u29 29),(R (R u13 (R Z644 u5 5) 13) u29 29)⟩,⟨(R u91 Z1424 91),(R Z5445 u29 29),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2438,Z6916,Z2438,Z2438⟩,⟨Z3240,Z7486,Z3240,Z3240⟩⟩,⟨⟨Z819,(R Z4512 u29 29),Z819,Z819⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5693 u29 29),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2630,Z7022,Z2630,Z2630⟩,⟨Z3417,(R Z7662 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3752,(R Z7817 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1095,Z5033,Z1095,Z1095⟩,⟨(R u57 Z2067 57),(R Z6208 u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2886 120),Z7170,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z483,Z4112,Z483,Z483⟩,⟨(R Z1248 u72 72),Z5214,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2348,(R (R Z6604 u104 104) u108 108),Z2348,Z2348⟩,⟨Z3069,Z7408,Z3069,Z3069⟩⟩,⟨⟨Z689,Z4344,Z689,Z689⟩,⟨(R u30 Z1515 30),Z5478,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2461,(R Z6951 u104 104),Z2461,Z2461⟩,⟨Z3274,(R Z7528 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z894,(R Z4568 u36 36),Z894,Z894⟩,⟨Z1817,(R Z5760 u36 36),Z1817,Z1817⟩,⟨(R (R Z2673 u36 36) u56 56),Z7039,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3495,(R Z7735 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3789,Z7841,(R Z272 u5 5)⟩,⟨(R u30 Z1112 30),Z5081,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2150,Z6332,Z2150,Z2150⟩,⟨(R u57 Z2916 57),Z7210,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z510,Z4162,Z510,Z510⟩,⟨(R Z1355 u94 94),Z5321,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2376,Z6676,Z2376,Z2376⟩,⟨(R u121 Z3137 121),(R Z7447 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u13 Z739 13),Z4404,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u27 Z1572 27),(R (R Z5588 u29 29) u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2551,Z6980,Z2551,Z2551⟩,⟨Z3303,Z7552,Z3303,Z3303⟩⟩,⟨⟨Z926,Z4624,Z926,Z926⟩,⟨(R u101 Z1889 101),Z5793,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2697,Z7077,Z2697,Z2697⟩,⟨Z3572,(R Z7754 u98 98),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7782,(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z4692,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1911 37),Z6080,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2780 120),Z7114,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3835,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1182,(R Z5132 u29 29),Z1182,Z1182⟩,⟨Z2224,Z6460,Z2224,Z2224⟩,⟨(R u57 Z2947 57),(R Z7257 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z603,Z4256,Z603,Z603⟩,⟨(R u27 Z1395 27),Z5371,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,Z6899,Z2418,Z2418⟩,⟨Z3205,(R Z7469 u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u8 Z795 8),(R Z4478 u29 29),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1650,(R Z5675 u29 29),Z1650,Z1650⟩,⟨(R Z2591 u98 98),(R Z7010 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3353,(R Z7649 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3694,(R Z7805 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1036 u68 68),(R (R Z4992 u29 29) u36 36),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1971 37),(R Z6138 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2827 u56 56),(R Z7149 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3888,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1213 8),Z5175,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 (R u13 Z2294 13) 37),(R Z6548 u98 98),(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,⟨(R u121 Z2981 121),Z7285,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u13 Z675 13),Z4308,(R u13 Z675 13),(R u13 Z675 13)⟩,⟨(R u91 Z1428 91),(R Z5452 u29 29),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2443,Z6937,Z2443,Z2443⟩,⟨Z3257,(R Z7504 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R Z827 u72 72),Z4528,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1734 u36 36),(R Z5700 u29 29),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2642,Z7026,Z2642,Z2642⟩,⟨Z3437,(R Z7666 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3757,(R Z7824 u108 108),(R u65 Z126 65)⟩,⟨(R u21 Z1099 21),(R Z5061 u29 29),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u121 Z2106 121),Z6226,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2892 120),(R Z7194 u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z488,Z4126,Z488,Z488⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5250 u29 29),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2354,(R Z6614 u104 104),Z2354,Z2354⟩,⟨Z3076,Z7425,Z3076,Z3076⟩⟩,⟨⟨Z710,Z4360,Z710,Z710⟩,⟨(R u30 Z1519 30),Z5493,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2477,Z6955,Z2477,Z2477⟩,⟨Z3283,Z7533,Z3283,Z3283⟩⟩,⟨⟨Z904,(R Z4582 u36 36),Z904,Z904⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5767 u36 36),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u120 Z2679 120),(R Z7046 u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3515,(R Z7739 u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3799,Z7850,(R Z296 u72 72)⟩,⟨Z1133,Z5086,Z1133,Z1133⟩,⟨(R Z2166 u108 108),Z6340,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2929 57),Z7229,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4178,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),Z5334,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2380,Z6702,Z2380,Z2380⟩,⟨(R u121 Z3144 121),(R Z7451 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z758,(R Z4422 u29 29),Z758,Z758⟩,⟨(R u91 Z1586 91),Z5601,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2558,(R (R Z6994 u98 98) u108 108),Z2558,Z2558⟩,⟨(R u120 Z3307 120),Z7556,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z931,Z4644,Z931,Z931⟩,⟨(R u101 Z1893 101),Z5887,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7081,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3598,(R Z7758 u98 98),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z7766 u98 98),(R u1 Z6 1)⟩,⟨Z936,Z4662,Z936,Z936⟩,⟨(R u101 Z1899 101),Z6054,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),Z7089,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3814,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5093,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2175,Z6366,Z2175,Z2175⟩,⟨(R u121 Z2934 121),Z7235,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4196,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z5345,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,Z6886,Z2389,Z2389⟩,⟨Z3172,Z7458,Z3172,Z3172⟩⟩,⟨⟨(R Z773 u77 77),Z4440,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u91 Z1597 91),(R Z5661 u29 29),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2567,(R Z6999 u98 98),Z2567,Z2567⟩,⟨Z3319,Z7562,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z7789,(R u65 Z27 65)⟩,⟨Z1002,Z4728,Z1002,Z1002⟩,⟨(R u101 Z1939 101),Z6090,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2791 120),(R (R Z7129 u98 98) u104 104),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3860,(R u8 (R u4 Z364 4) 8),(R u8 (R u4 Z364 4) 8)⟩,⟨(R Z1196 u85 85),(R Z5150 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2233,Z6470,Z2233,Z2233⟩,⟨(R u57 Z2952 57),(R Z7268 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4276 u36 36),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u27 Z1400 27),(R Z5380 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2431,(R Z6907 u98 98),Z2431,Z2431⟩,⟨(R Z3210 u94 94),Z7476,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z806,(R Z4490 u29 29),Z806,Z806⟩,⟨(R Z1655 u94 94),(R Z5684 u29 29),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2606,(R Z7015 u104 104),Z2606,Z2606⟩,⟨Z3376,Z7654,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R Z7810 u104 104),(R u1 Z44 1)⟩,⟨(R Z1041 u68 68),(R Z5018 u36 36),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1996 101),Z6158,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2837 120),(R Z7157 u108 108),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z471,(R Z4076 u29 29),Z471,Z471⟩,⟨Z1232,Z5181,Z1232,Z1232⟩,⟨(R u101 Z2313 101),(R Z6562 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7401 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u13 Z680 13),(R Z4323 u29 29),(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5463,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2449,Z6942,Z2449,Z2449⟩,⟨Z3263,Z7509,Z3263,Z3263⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4548,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1786 u36 36),(R Z5715 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2649,Z7031,Z2649,Z2649⟩,⟨Z3446,(R Z7672 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3763,(R Z7831 u108 108),(R u4 Z149 4)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5071,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z2130,Z6304,Z2130,Z2130⟩,⟨(R u120 Z2903 120),Z7199,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z499,(R Z4143 u29 29),Z499,Z499⟩,⟨(R u30 Z1324 30),(R Z5268 u36 36),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2367,(R Z6636 u108 108),Z2367,Z2367⟩,⟨(R Z3102 u108 108),Z7430,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z721 u77 77) u94 94),Z4380,(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,⟨(R u30 Z1526 30),Z5508,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u57 Z2490 57),Z6973,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3293,(R Z7543 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z911,Z4596,Z911,Z911⟩,⟨(R u37 Z1878 37),(R Z5776 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u120 Z2686 120),Z7068,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3524,(R (R Z7744 u98 98) u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7771 u104 104),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),Z4674,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1904 101),Z6066,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2771,Z7093,Z2771,Z2771⟩⟩,⟨⟨(R Z350 u72 72),Z3821,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1147 u94 94),Z5112,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2211,Z6378,Z2211,Z2211⟩,⟨(R u121 Z2940 121),(R (R Z7249 u98 98) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,Z4212,Z565,Z565⟩,⟨(R u91 Z1387 91),(R (R Z5353 u29 29) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,Z6892,Z2404,Z2404⟩,⟨Z3186,(R Z7462 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z783,Z4452,Z783,Z783⟩,⟨(R u30 Z1621 30),(R (R Z5666 u29 29) u36 36),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2578,Z7003,Z2578,Z2578⟩,⟨Z3326,Z7566,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R (R Z7798 u104 104) u108 108),(R u65 Z32 65)⟩,⟨Z1016,(R Z4942 u36 36),Z1016,Z1016⟩,⟨Z1958,Z6100,Z1958,Z1958⟩,⟨(R u120 Z2795 120),(R Z7134 u98 98),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R u8 Z368 8),Z3864,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R Z1200 u85 85),(R Z5156 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2242,(R Z6536 u98 98),Z2242,Z2242⟩,⟨(R u121 Z2974 121),(R Z7275 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z4286,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u91 Z1421 91),Z5436,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,Z6912,Z2435,Z2435⟩,⟨Z3233,Z7481,Z3233,Z3233⟩⟩,⟨⟨Z813,(R Z4504 u29 29),Z813,Z813⟩,⟨Z1659,(R Z5690 u29 29),Z1659,Z1659⟩,⟨Z2621,(R Z7019 u108 108),Z2621,Z2621⟩,⟨Z3412,Z7659,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R Z7814 u104 104),(R u65 Z69 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u29 29),Z5022,(R (R u21 (R Z1066 u5 5) 21) u29 29),(R (R u21 (R Z1066 u5 5) 21) u29 29)⟩,⟨(R u101 Z2000 101),Z6186,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2845,Z7162,Z2845,Z2845⟩⟩,⟨⟨Z480,Z4092,Z480,Z480⟩,⟨(R u120 Z1240 120),Z5192,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2330,Z6588,Z2330,Z2330⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7405,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u30 Z685 30),(R Z4332 u36 36),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1512 30),(R Z5470 u36 36),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2456,Z6947,Z2456,Z2456⟩,⟨Z3268,(R Z7525 u98 98),Z3268,Z3268⟩⟩,⟨⟨(R Z878 u85 85),(R Z4563 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1801,(R Z5755 u36 36),Z1801,Z1801⟩,⟨(R (R Z2668 u36 36) u56 56),Z7035,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3470,Z7679,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3783,Z7836,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u30 Z1109 30),(R Z5076 u29 29),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2139,(R Z6320 u104 104),Z2139,Z2139⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z7207 u104 104),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z507,Z4154,Z507,Z507⟩,⟨Z1348,Z5313,Z1348,Z1348⟩,⟨Z2371,Z6662,Z2371,Z2371⟩,⟨(R u57 Z3117 57),(R Z7444 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u13 Z725 13),Z4396,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨(R u27 Z1560 27),(R Z5548 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,Z6977,Z2537,Z2537⟩,⟨(R u120 Z3299 120),(R Z7547 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z921,Z4612,Z921,Z921⟩,⟨(R u37 Z1883 37),(R Z5787 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2691 120),(R Z7074 u104 104),(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3564,(R (R Z7748 u98 98) u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z7775 u104 104),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),Z4686,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1908 37),(R Z6074 u108 108),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2777 u56 56),(R Z7111 u108 108),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u8 Z356 8),Z3825,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u21 Z1163 21),(R (R Z5128 u29 29) u36 36),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2220 u108 108),Z6398,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7254 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z583 4),Z4236,(R u4 Z583 4),(R u4 Z583 4)⟩,⟨(R u91 Z1391 91),(R Z5360 u29 29),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2414,Z6896,Z2414,Z2414⟩,⟨Z3196,(R Z7466 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u8 Z791 8),(R Z4470 u29 29),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1641,(R (R Z5671 u29 29) u36 36),Z1641,Z1641⟩,⟨(R Z2588 u98 98),Z7007,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3341,(R Z7646 u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,(R (R Z7802 u104 104) u108 108),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1028,Z4963,Z1028,Z1028⟩,⟨(R u37 Z1962 37),Z6121,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,(R Z7146 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3880,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1206,Z5165,Z1206,Z1206⟩,⟨(R u37 Z2281 37),(R (R Z6542 u98 98) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2978 121),Z7280,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z671,Z4296,Z671,Z671⟩,⟨(R u91 Z1425 91),(R Z5447 u29 29),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2439,Z6932,Z2439,Z2439⟩,⟨Z3245,Z7487,Z3245,Z3245⟩⟩,⟨⟨Z822,(R Z4516 u36 36),Z822,Z822⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5695 u29 29),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2632,Z7023,Z2632,Z2632⟩,⟨Z3418,(R Z7663 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3754,(R Z7818 u108 108),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u21 Z1096 21),Z5039,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2093 121),Z6210,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2887 120),Z7188,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z484,Z4116,Z484,Z484⟩,⟨Z1254,Z5215,Z1254,Z1254⟩,⟨Z2350,(R Z6606 u104 104),Z2350,Z2350⟩,⟨Z3073,Z7409,Z3073,Z3073⟩⟩,⟨⟨(R u30 Z690 30),Z4346,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1516 30),Z5481,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2464,(R Z6952 u108 108),Z2464,Z2464⟩,⟨Z3276,(R Z7529 u98 98),Z3276,Z3276⟩⟩,⟨⟨Z896,(R Z4572 u36 36),Z896,Z896⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5761 u36 36),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u120 Z2674 120),Z7041,(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3496,(R Z7736 u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z290,Z3792,Z7843,Z290⟩,⟨(R u30 Z1113 30),Z5082,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2162,Z6337,Z2162,Z2162⟩,⟨(R u57 Z2917 57),Z7211,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z511,Z4164,Z511,Z511⟩,⟨(R Z1356 u94 94),Z5322,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2377,Z6678,Z2377,Z2377⟩,⟨(R u121 Z3138 121),(R Z7448 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z749,Z4412,Z749,Z749⟩,⟨(R u91 Z1580 91),(R Z5589 u29 29),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2553,Z6981,Z2553,Z2553⟩,⟨(R u120 Z3304 120),Z7553,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z927,Z4626,Z927,Z927⟩,⟨(R u101 Z1890 101),Z5799,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2700,Z7078,Z2700,Z2700⟩,⟨Z3574,(R Z7755 u98 98),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7783,(R u65 Z23 65)⟩,⟨(R u91 Z982 91),Z4700,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1912 37),Z6082,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u120 Z2781 120),Z7115,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3840,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1184,(R Z5135 u29 29),Z1184,Z1184⟩,⟨Z2226,(R Z6462 u104 104),Z2226,Z2226⟩,⟨(R u57 Z2948 57),Z7263,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z612 u68 68),Z4260,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1396 27),(R Z5373 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2420,Z6900,Z2420,Z2420⟩,⟨(R Z3206 u94 94),(R Z7471 u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z796,(R Z4480 u29 29),Z796,Z796⟩,⟨Z1651,(R Z5677 u29 29),Z1651,Z1651⟩,⟨(R Z2592 u98 98),(R Z7011 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3359,(R Z7650 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R Z7806 u104 104),(R u1 Z40 1)⟩,⟨Z1037,(R Z5012 u36 36),Z1037,Z1037⟩,⟨(R u37 Z1972 37),(R Z6140 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),(R Z7150 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3891,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1215 8),Z5176,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 (R u13 Z2296 13) 37),(R Z6550 u98 98),(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,⟨(R u121 Z2982 121),Z7288,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u13 Z676 13),Z4312,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u91 Z1429 91),(R Z5454 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,(R Z6938 u104 104),Z2445,Z2445⟩,⟨Z3258,(R Z7505 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R Z828 u72 72),Z4530,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1735 u36 36),(R Z5705 u29 29),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2644,Z7027,Z2644,Z2644⟩,⟨Z3439,(R Z7667 u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z7826 u108 108),(R u65 Z127 65)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5065,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨Z2112,Z6293,Z2112,Z2112⟩,⟨(R u120 Z2894 120),(R Z7195 u108 108),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z492,Z4132,Z492,Z492⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5251 u29 29),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2355,(R Z6618 u104 104),Z2355,Z2355⟩,⟨Z3077,(R Z7426 u104 104),Z3077,Z3077⟩⟩,⟨⟨Z712,Z4364,Z712,Z712⟩,⟨(R u30 Z1520 30),Z5494,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6956,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3285 u56 56),(R (R Z7539 u104 104) u108 108),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z906,(R Z4584 u36 36),Z906,Z906⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R Z5771 u36 36),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R u120 Z2680 120),Z7047,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3517,(R Z7740 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3800,Z7852,(R Z297 u72 72)⟩,⟨Z1134,Z5088,Z1134,Z1134⟩,⟨(R (R Z2167 u98 98) u108 108),Z6342,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),(R Z7230 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4180,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),Z5335,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2381,Z6704,Z2381,Z2381⟩,⟨(R u121 Z3149 121),(R Z7452 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z759,(R Z4424 u29 29),Z759,Z759⟩,⟨(R u91 Z1590 91),(R Z5616 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,(R Z6995 u98 98),Z2560,Z2560⟩,⟨(R u120 Z3308 120),Z7558,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z932,Z4648,Z932,Z932⟩,⟨(R u101 Z1894 101),Z6030,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2729 101),Z7083,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3601,(R Z7760 u98 98),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R Z7767 u98 98),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),Z4664,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),Z6056,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2748 u85 85),Z7090,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z347 u72 72),Z3816,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1144 u85 85),Z5100,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2181,(R Z6369 u104 104),Z2181,Z2181⟩,⟨(R u121 Z2935 121),Z7236,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4200,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z5349,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,Z6887,Z2392,Z2392⟩,⟨(R u30 Z3173 30),Z7459,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z775,Z4444,Z775,Z775⟩,⟨(R u91 Z1598 91),(R (R Z5663 u29 29) u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2568,(R Z7000 u98 98),Z2568,Z2568⟩,⟨Z3321,Z7563,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7793,(R u65 Z29 65)⟩,⟨(R u4 Z1005 4),Z4732,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u101 Z1940 101),Z6092,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2792 120),(R (R Z7130 u98 98) u108 108),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3861,(R u8 (R u4 Z365 4) 8),(R u8 (R u4 Z365 4) 8)⟩,⟨(R Z1197 u85 85),(R Z5152 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2235,Z6472,Z2235,Z2235⟩,⟨(R u57 Z2954 57),(R Z7269 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4278,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u27 Z1401 27),(R Z5381 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2432,Z6908,Z2432,Z2432⟩,⟨Z3211,Z7477,Z3211,Z3211⟩⟩,⟨⟨Z807,(R Z4492 u29 29),Z807,Z807⟩,⟨(R Z1656 u94 94),(R Z5686 u29 29),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2613,(R Z7016 u108 108),Z2613,Z2613⟩,⟨Z3378,Z7655,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3726,(R Z7811 u104 104),(R u1 Z45 1)⟩,⟨(R u21 Z1049 21),(R Z5019 u36 36),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u101 Z1997 101),Z6162,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2839 120),Z7159,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,⟨(R u120 Z1234 120),Z5184,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z2316 101),(R Z6566 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7402,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u30 (R u13 Z681 13) 30),(R Z4324 u29 29),(R u30 (R u13 Z681 13) 30),(R u30 (R u13 Z681 13) 30)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5466 u36 36),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2451,Z6943,Z2451,Z2451⟩,⟨Z3264,(R Z7522 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4552,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1787 u36 36),(R Z5716 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2651,Z7032,Z2651,Z2651⟩,⟨Z3447,Z7673,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3775,Z7833,(R u8 (R u4 Z158 4) 8)⟩,⟨(R u21 Z1105 21),Z5072,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2132,(R Z6310 u98 98),Z2132,Z2132⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7200,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z501,(R Z4144 u29 29),Z501,Z501⟩,⟨(R u30 Z1326 30),(R Z5271 u36 36),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2368,(R Z6640 u108 108),Z2368,Z2368⟩,⟨(R Z3103 u108 108),Z7431,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R Z4384 u36 36),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨Z1553,(R Z5525 u29 29),Z1553,Z1553⟩,⟨(R u121 Z2516 121),(R Z6974 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3295 120),(R Z7544 u104 104),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z914,Z4598,Z914,Z914⟩,⟨(R u37 Z1879 37),(R Z5778 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2687,Z7070,Z2687,Z2687⟩,⟨Z3525,(R (R Z7745 u98 98) u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R Z7772 u104 104),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),Z4676,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1905,Z6068,Z1905,Z1905⟩,⟨(R Z2774 u56 56),(R Z7108 u98 98),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z352,Z3822,Z352,Z352⟩,⟨Z1148,Z5113,Z1148,Z1148⟩,⟨Z2214,Z6382,Z2214,Z2214⟩,⟨(R u121 Z2941 121),(R (R Z7250 u98 98) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z576 4),(R Z4216 u36 36),(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u91 Z1388 91),(R Z5354 u29 29),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,(R Z6893 u104 104),Z2406,Z2406⟩,⟨Z3187,(R Z7463 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u8 Z785 8),Z4460,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1622 30),(R (R Z5667 u29 29) u36 36),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2580,Z7004,Z2580,Z2580⟩,⟨Z3327,(R Z7643 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R (R Z7799 u104 104) u108 108),(R u65 Z33 65)⟩,⟨Z1019,Z4953,Z1019,Z1019⟩,⟨(R u37 Z1959 37),Z6110,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2797,(R Z7135 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z369 8),Z3866,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1201,Z5159,Z1201,Z1201⟩,⟨(R Z2245 u36 36),(R (R Z6537 u98 98) u104 104),(R Z2245 u36 36),(R Z2245 u36 36)⟩,⟨(R u121 Z2975 121),(R Z7276 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R u13 (R Z642 u5 5) 13) u29 29),Z4288,(R (R u13 (R Z642 u5 5) 13) u29 29),(R (R u13 (R Z642 u5 5) 13) u29 29)⟩,⟨(R u91 Z1422 91),(R Z5443 u29 29),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2436,Z6913,Z2436,Z2436⟩,⟨Z3234,Z7483,Z3234,Z3234⟩⟩,⟨⟨Z815,(R Z4506 u29 29),Z815,Z815⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5691 u29 29),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2626,(R Z7020 u108 108),Z2626,Z2626⟩,⟨Z3413,(R (R Z7660 u104 104) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3749,(R Z7815 u104 104),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u29 29),Z5026,(R (R u21 (R Z1067 u5 5) 21) u29 29),(R (R u21 (R Z1067 u5 5) 21) u29 29)⟩,⟨(R u8 Z2020 8),(R Z6194 u98 98),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2847,Z7164,Z2847,Z2847⟩⟩,⟨⟨Z481,Z4096,Z481,Z481⟩,⟨(R u120 Z1242 120),Z5195,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2341,Z6590,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7406,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4336,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1513 30),(R Z5471 u36 36),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2458,(R Z6949 u98 98),Z2458,Z2458⟩,⟨Z3270,(R Z7526 u98 98),Z3270,Z3270⟩⟩,⟨⟨Z883,(R Z4564 u36 36),Z883,Z883⟩,⟨Z1813,(R Z5756 u36 36),Z1813,Z1813⟩,⟨(R (R Z2670 u36 36) u56 56),Z7036,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3488,Z7680,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z247,Z3784,Z7837,Z247⟩,⟨(R u30 Z1110 30),(R Z5078 u36 36),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2140,(R Z6324 u108 108),Z2140,Z2140⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z7208 u108 108),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z508,Z4156,Z508,Z508⟩,⟨Z1353,(R Z5315 u29 29),Z1353,Z1353⟩,⟨Z2374,Z6664,Z2374,Z2374⟩,⟨(R u121 Z3132 121),(R (R Z7445 u98 98) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u13 Z727 13),Z4398,(R u13 Z727 13),(R u13 Z727 13)⟩,⟨(R u27 Z1570 27),(R Z5550 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2541,Z6978,Z2541,Z2541⟩,⟨(R u120 Z3301 120),(R Z7549 u108 108),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z922,Z4616,Z922,Z922⟩,⟨(R u37 Z1885 37),(R Z5788 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2692 120),(R Z7075 u108 108),(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3566,(R (R Z7751 u98 98) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7776 u108 108),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),Z4688,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1909 37),(R Z6076 u108 108),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2778,Z7112,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z357 8),Z3830,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u21 Z1164 21),(R Z5129 u29 29),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2221 u108 108),(R Z6454 u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2945 121),(R Z7255 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z588,Z4248,Z588,Z588⟩,⟨(R u91 Z1393 91),(R Z5361 u29 29),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,Z6897,Z2415,Z2415⟩,⟨Z3198,(R Z7467 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u8 Z792 8),(R Z4472 u29 29),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1642,(R Z5673 u29 29),Z1642,Z1642⟩,⟨Z2589,Z7008,Z2589,Z2589⟩,⟨Z3351,(R Z7647 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R Z7803 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1030,(R Z4981 u36 36),Z1030,Z1030⟩,⟨(R u37 Z1969 37),Z6122,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2817,(R Z7147 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u8 Z373 8),Z3881,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u8 Z1207 8),Z5171,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 (R u13 Z2285 13) 37),(R (R Z6544 u98 98) u108 108),(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,⟨(R u121 Z2979 121),Z7281,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u13 Z672 13),Z4302,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R u91 Z1426 91),(R Z5448 u29 29),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2440,Z6934,Z2440,Z2440⟩,⟨Z3247,(R Z7502 u98 98),Z3247,Z3247⟩⟩,⟨⟨(R Z824 u72 72),Z4520,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5696 u29 29),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2633,Z7024,Z2633,Z2633⟩,⟨Z3420,(R Z7664 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3755,(R Z7820 u108 108),(R u1 Z101 1)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5057,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u121 Z2100 121),Z6222,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2889 120),Z7190,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z485,Z4120,Z485,Z485⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5221,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2351,(R Z6608 u104 104),Z2351,Z2351⟩,⟨Z3074,Z7410,Z3074,Z3074⟩⟩,⟨⟨(R u30 Z691 30),Z4348,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1517 30),Z5487,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2465,Z6953,Z2465,Z2465⟩,⟨Z3277,(R Z7530 u98 98),Z3277,Z3277⟩⟩,⟨⟨Z898,(R Z4578 u36 36),Z898,Z898⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R Z5763 u36 36),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2676,(R Z7043 u98 98),Z2676,Z2676⟩,⟨Z3510,(R Z7737 u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3793,Z7846,(R Z294 u72 72)⟩,⟨Z1114,Z5083,Z1114,Z1114⟩,⟨(R (R Z2164 u98 98) u108 108),Z6338,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2918 57),Z7213,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,⟨(R Z1358 u94 94),Z5329,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2378,Z6694,Z2378,Z2378⟩,⟨(R u121 Z3142 121),(R Z7449 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z755,Z4416,Z755,Z755⟩,⟨(R u91 Z1584 91),(R Z5591 u29 29),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,(R Z6992 u98 98),Z2554,Z2554⟩,⟨(R u120 Z3305 120),Z7554,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z929,Z4638,Z929,Z929⟩,⟨(R u101 Z1891 101),Z5805,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2703 37),Z7079,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3577,(R Z7756 u98 98),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z7784,(R u65 Z24 65)⟩,⟨Z985,Z4704,Z985,Z985⟩,⟨(R u37 Z1913 37),Z6084,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2783 120),Z7116,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u8 Z361 8),Z3854,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1193,(R Z5136 u29 29),Z1193,Z1193⟩,⟨Z2227,(R Z6464 u104 104),Z2227,Z2227⟩,⟨(R u57 Z2949 57),(R (R Z7265 u104 104) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4264,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u27 Z1397 27),(R Z5376 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2421,Z6902,Z2421,Z2421⟩,⟨(R Z3207 u94 94),(R Z7473 u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4484 u29 29),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1652,(R Z5678 u29 29),Z1652,Z1652⟩,⟨(R Z2593 u98 98),(R Z7012 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3372,(R Z7651 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R Z7807 u104 104),(R u1 Z41 1)⟩,⟨(R Z1038 u68 68),(R Z5013 u36 36),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1973 37),Z6148,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2830 u56 56),(R Z7151 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z455 u77 77),Z4052,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u8 Z1218 8),Z5177,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2304 101),(R Z6554 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2998,Z7290,Z2998,Z2998⟩⟩,⟨⟨(R u30 (R u13 Z677 13) 30),Z4316,(R u30 (R u13 Z677 13) 30),(R u30 (R u13 Z677 13) 30)⟩,⟨(R u91 Z1430 91),Z5457,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2446,(R Z6939 u108 108),Z2446,Z2446⟩,⟨Z3259,Z7506,Z3259,Z3259⟩⟩,⟨⟨(R Z829 u72 72),Z4532,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1736 u36 36),(R Z5706 u29 29),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,Z7028,Z2645,Z2645⟩,⟨Z3441,(R Z7668 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R Z7827 u108 108),(R u65 Z129 65)⟩,⟨(R u21 Z1101 21),Z5066,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2117,Z6294,Z2117,Z2117⟩,⟨(R u120 Z2896 120),Z7196,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z496,Z4139,Z496,Z496⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5255 u29 29),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2356,(R Z6620 u104 104),Z2356,Z2356⟩,⟨(R Z3099 u108 108),(R Z7427 u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z715,Z4368,Z715,Z715⟩,⟨(R u30 (R Z1521 u29 29) 30),Z5496,(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨(R Z2484 u108 108),Z6957,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R Z3288 u56 56),(R Z7540 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z907,(R Z4586 u36 36),Z907,Z907⟩,⟨(R u37 Z1873 37),(R Z5772 u36 36),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2681,Z7050,Z2681,Z2681⟩,⟨Z3519,(R (R (R Z7741 u98 98) u104 104) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z298,Z3810,Z298,Z298⟩,⟨Z1137,(R Z5090 u29 29),Z1137,Z1137⟩,⟨(R Z2168 u98 98),Z6354,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2931 121),(R Z7231 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4184,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z5337,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,Z6708,Z2382,Z2382⟩,⟨(R u121 Z3150 121),(R Z7453 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z760,Z4428,Z760,Z760⟩,⟨(R u91 Z1591 91),Z5636,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2563,(R Z6996 u98 98),Z2563,Z2563⟩,⟨(R u120 Z3310 120),Z7559,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z933,Z4650,Z933,Z933⟩,⟨(R u101 Z1895 101),Z6042,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2732 101),(R Z7085 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3602,(R Z7761 u98 98),Z3602,Z3602⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34111 ok34111)
