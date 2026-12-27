import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s35114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 103358119886860) (lf 57349)) (node (lf 125906229502117) (lf 837765197531136046) (lf 1071977664975962154) (lf 125906229502117)) (node (lf 127007083520135) (lf 8264979106917989695528) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500509225) (lf 130849870561292) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 92919001325701) (lf 3342681) (lf 693632414920163342) (lf 92919001325701)) (node (lf 129754989961380) (lf 1035937878545055816) (lf 9445804943405474496604) (lf 129754989961380)) (node (lf 14966972559) (lf 8265105209906579554348) (lf 14966972559) (lf 14966972559)) (node (lf 2007219) (lf 16576741418) (lf 2007219) (lf 2007219))) (node (node (lf 5838675991) (lf 3309953) (lf 8191048004439824875540) (lf 5838675991)) (node (lf 2023591) (lf 8265105198911463276568) (lf 2023591) (lf 2023591)) (node (lf 103972048137830297584173128) (lf 9371954898024021098554) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 17114816731) (lf 8117206978352254140424) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832607389) (lf 954870333990141982) (lf 891797395594592282) (lf 14832607389)) (node (lf 139100906021045) (lf 9298113862040845713436) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918370892693662) (lf 74770213339144) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14167680482238421270592) (lf 1062924286098604040) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1335431) (lf 3522869) (lf 1153024867290284044) (lf 1335431)) (node (lf 11745419427) (lf 1144021519413788718) (lf 8191345264005464424508) (lf 11745419427)) (node (lf 13490503816) (lf 9298113868637915480104) (lf 13490503816) (lf 13490503816)) (node (lf 1126030764565946594) (lf 1112511163281424398) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5167620109) (lf 3490145) (lf 78071231496206) (lf 5167620109)) (node (lf 3154485289) (lf 1008923977362178134) (lf 3154485289) (lf 3154485289)) (node (lf 14698569875) (lf 7379508373079091216430) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 135802974306374) (lf 8121131061) (lf 8121131061))) (node (node (lf 10330573028832560988168) (lf 1008913529116033048) (lf 990873288056324116) (lf 10330573028832560988168)) (node (lf 12953526441) (lf 6862945485923151052828) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 7896161336625625464904) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768221) (lf 9445399573259522048008) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14966579351) (lf 783718703467708456) (lf 8707863086577828479002) (lf 14966579351)) (node (lf 9298010295745849426076) (lf 9298275991627431346204) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17248821471) (lf 1112497968739041288) (lf 17248821471) (lf 17248821471)) (node (lf 17249018049) (lf 9445795890026731372552) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 106501) (lf 3440961) (lf 1062970465587003404) (lf 106501)) (node (lf 101166412513416) (lf 954870335869190202) (lf 8191345269503022563398) (lf 101166412513416)) (node (lf 1695883) (lf 8486285994806401679404) (lf 1695883) (lf 1695883)) (node (lf 16980484301) (lf 1112492471986126868) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812111379) (lf 3244399) (lf 8117459183229922230286) (lf 1812111379)) (node (lf 1466531) (lf 1035953271707844708) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 7896161322331974303790) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 135804450832476) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590957988797898440714) (lf 878304192388087836) (lf 1071938082557329428) (lf 85232590957988797898440714)) (node (lf 1126003273486450842) (lf 8486276978811053899804) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053766813) (lf 8486511196778003169364) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131196) (lf 8191093033839028895752) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15101075609) (lf 1026927928699289640) (lf 9445579732637779984420) (lf 15101075609)) (node (lf 17114341567) (lf 7822257243650597011486) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 1153057303420731400) (lf 7047258149) (lf 7047258149)) (node (lf 3260685) (lf 738671705165299724) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 6936642382528994508814) (lf 10134560903)) (node (lf 59927477723179) (lf 1008911878976176192) (lf 1062971565098647640) (lf 59927477723179)) (node (lf 15906611405) (lf 8265006130714777223212) (lf 15906611405) (lf 15906611405)) (node (lf 17114718439) (lf 1062947928685772826) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516071190675) (lf 3539321) (lf 9445723835731228196878) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 7895963151853741735960) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603545) (lf 7084387492795500675124) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643749955258445950812216) (lf 846751500762972168) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537050976269) (lf 1116999920441557020) (lf 891797393312661530) (lf 33537050976269)) (node (lf 35738221912093) (lf 8412553052910864777244) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701855) (lf 9372081014206750490710) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106334) (lf 8117414143935113560072) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528357437477) (lf 963864884028997643) (lf 891816085010481194) (lf 55528357437477)) (node (lf 1630403) (lf 9297933724652820332584) (lf 1630403) (lf 1630403)) (node (lf 108203214755541699262988326) (lf 135802974158860) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490073) (lf 990876586591076364) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 90119) (lf 3244331) (lf 122052099260428) (lf 90119)) (node (lf 8412490009117514285188) (lf 900827139535339566) (lf 1153043558988234794) (lf 8412490009117514285188)) (node (lf 8486466157489704943750) (lf 8265006128515753967656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 666610813599121422) (lf 1925227) (lf 1925227))) (node (node (lf 756688309476966532) (lf 3277149) (lf 738668407033200654) (lf 756688309476966532)) (node (lf 7449468971) (lf 1144024269602144328) (lf 9445795937305731367006) (lf 7449468971)) (node (lf 1843407) (lf 8412724198492798189612) (lf 1843407) (lf 1843407)) (node (lf 2023603) (lf 140749501890602) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 756688309610414104) (lf 9445426601454356086804) (lf 14429659287)) (node (lf 3825639465) (lf 6198817663272125448220) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 8265042170506912530496) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 8781289765007005958152) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882915343) (lf 1008913529518686238) (lf 990876586591584282) (lf 52228882915343)) (node (lf 139101174472885) (lf 8412724189696705167388) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329693) (lf 806222407751811080) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002337) (lf 990866691792273416) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597579) (lf 3506487) (lf 108858631045132) (lf 1597579)) (node (lf 15503515783) (lf 954870335466537012) (lf 999902478349353020) (lf 15503515783)) (node (lf 745551) (lf 9150593959243499175976) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 135799216341006) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 81605370723245044522893318) (lf 3457383) (lf 1062927584633110542) (lf 81605370723245044522893318)) (node (lf 385065) (lf 1135024766928781398) (lf 385065) (lf 385065)) (node (lf 51133264076821) (lf 9150422825756193669166) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564565) (lf 1112518863621029958) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268876937) (lf 1135014318682636312) (lf 846758099712180244) (lf 10268876937)) (node (lf 16711622825) (lf 8412471988117571960860) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 8265105225299742343240) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 7305604282303086018568) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 105014032031887) (lf 878304193193394216) (lf 1071941381092343834) (lf 105014032031887)) (node (lf 4362592303) (lf 6420223629252828135454) (lf 4362592303) (lf 4362592303)) (node (lf 2105569) (lf 999897532694511624) (lf 2105569) (lf 2105569)) (node (lf 3227907) (lf 738668406630367244) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 1062971565098647564) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1026922978950807610) (lf 9445723866517553774662) (lf 90068884478223274941366282)) (node (lf 1794187) (lf 7084360466799689891884) (lf 1794187) (lf 1794187)) (node (lf 69826438324327) (lf 1062947928283119636) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161191059) (lf 3342703) (lf 8781541969884674048014) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 1135032463510175844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 8265105211006091182126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974951) (lf 135804585050206) (lf 974951) (lf 974951))) (node (node (lf 6862900449933387776138) (lf 900827138327379996) (lf 8781641052375011262484) (lf 6862900449933387776138)) (node (lf 35738222026797) (lf 6862972507520915324956) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344076) (lf 9150611997831264501844) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872510601273245884) (lf 9445471630853560107016) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 123158188507288) (lf 1135014319756378152) (lf 1062939679261392932) (lf 123158188507288)) (node (lf 12819226783) (lf 9150539910550412492830) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 135799618306060) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211535) (lf 81369766199308) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 8191020979543525720078) (lf 11208351879)) (node (lf 7315234853) (lf 1035935129564659776) (lf 130849266532440) (lf 7315234853)) (node (lf 5302181903) (lf 7822320301741961707564) (lf 5302181903) (lf 5302181903)) (node (lf 131407411994799) (lf 98417296883748) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525703317) (lf 3391869) (lf 9445732842930482954254) (lf 117108525703317)) (node (lf 1515699) (lf 7895981166252251250712) (lf 1515699) (lf 1515699)) (node (lf 66526426882121) (lf 8265096210403906191418) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315284664) (lf 999873890375270408) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10478020865789331144716) (lf 1144021518205829148) (lf 1071941381091835930) (lf 10478020865789331144716)) (node (lf 68723570810925) (lf 9371783744745506291740) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664121374) (lf 9150621011627589025888) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9408965512754617893054) (lf 8781496930589865377800) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044227608610) (lf 1008913530458210348) (lf 103361072824362) (lf 88255274414894044227608610)) (node (lf 1459221260487196744) (lf 8264925063722461151272) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1108012517094375590) (lf 135804450734092) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244315) (lf 1071941381091704844) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 9518673074317735018500) (lf 3211569) (lf 140746078633996) (lf 9518673074317735018500)) (node (lf 1368103) (lf 1008913530592428078) (lf 8191246184813662093372) (lf 1368103)) (node (lf 4899528713) (lf 8412616109902717845544) (lf 4899528713) (lf 4899528713)) (node (lf 7449960547) (lf 738668407637180430) (lf 7449960547) (lf 7449960547))) (node (node (lf 900812294652502148) (lf 3211615) (lf 8117306060842591354894) (lf 900812294652502148)) (node (lf 131403384938639) (lf 1026937276360065108) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159128408264) (lf 9371954890327439704108) (lf 123159128408264) (lf 123159128408264)) (node (lf 1859795) (lf 999902483382517820) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 878300893584719896) (lf 738671708655091732) (lf 14429708439)) (node (lf 4362543129) (lf 7895918118056491204636) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 8486466149786613104704) (lf 14967087323) (lf 14967087323)) (node (lf 70926889492541) (lf 666607514460258312) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10551960982613777399830) (lf 1116979578335592478) (lf 1071941381092212762) (lf 10551960982613777399830)) (node (lf 103915996946589) (lf 9371954881531346681884) (lf 103915996946589) (lf 103915996946589)) (node (lf 12987084341976450695256) (lf 738665109102297096) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249067201) (lf 999873891047030792) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 120952453791756) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1026927929504596020) (lf 1062952873401057340) (lf 7046766629)) (node (lf 1695949) (lf 9150611973642008690728) (lf 1695949) (lf 1695949)) (node (lf 13429788191944442740780) (lf 1112518859862933518) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 927837191354310794) (lf 3178861) (lf 846754801177296910) (lf 927837191354310794)) (node (lf 532525) (lf 1026943873429831776) (lf 532525) (lf 532525)) (node (lf 121510330785941) (lf 9150449847353957941294) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114405) (lf 135804584968280) (lf 16712114405) (lf 16712114405))) (node (node (lf 828746454143238280) (lf 756690508633669660) (lf 8707709960891962720276) (lf 828746454143238280)) (node (lf 34638576050203) (lf 6420241642551826022428) (lf 34638576050203) (lf 34638576050203)) (node (lf 105181121531399715726983244) (lf 9150593976835685220424) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224653533) (lf 693629116385280008) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12953313437) (lf 900827139132686376) (lf 9445804907121590779930) (lf 12953313437)) (node (lf 4228341791) (lf 9297915704756752678942) (lf 4228341791) (lf 4228341791)) (node (lf 15772459235) (lf 1062924286098300936) (lf 15772459235) (lf 15772459235)) (node (lf 3514795) (lf 78071231266828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3342661) (lf 130849266532364) (lf 1105927)) (node (lf 3020251173) (lf 1116999922454822970) (lf 1071965570348154950) (lf 3020251173)) (node (lf 761933) (lf 7379535393577343860780) (lf 761933) (lf 761933)) (node (lf 13503584176538450182190) (lf 846775146571595802) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 3539315) (lf 78072305614862) (lf 1220629)) (node (lf 103916265447573) (lf 1135033563021803622) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951430) (lf 9298167915131978907694) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023655) (lf 135805524607080) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539877081226) (lf 963877533110681628) (lf 1062930883168501780) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 9150368772665060474908) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298154428528259072156) (lf 8412724221582542372950) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634747998) (lf 990866690986557448) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 2886000675) (lf 810742500255236140) (lf 990882084955062308) (lf 2886000675)) (node (lf 8657575997) (lf 9298275992726942973982) (lf 8657575997) (lf 8657575997)) (node (lf 134155788370084) (lf 135800692178956) (lf 134155788370084) (lf 134155788370084)) (node (lf 3440913) (lf 1062930883167813644) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3359063) (lf 9445399576558056931342) (lf 1122313)) (node (lf 33538124849165) (lf 1135014321366990912) (lf 999920070535397468) (lf 33538124849165)) (node (lf 1695943) (lf 8486403088396713525292) (lf 1695943) (lf 1695943)) (node (lf 2105583) (lf 98417297391652) (lf 2105583) (lf 2105583))) (node (node (lf 6641530511650192507012) (lf 3539325) (lf 8781713106670514438158) (lf 6641530511650192507012)) (node (lf 2023609) (lf 7896107267041817853976) (lf 2023609) (lf 2023609)) (node (lf 66526963769429) (lf 9298113878533520130106) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523849851) (lf 1152996279987568648) (lf 8523849851) (lf 8523849851))) (node (node (lf 10537361557) (lf 783713205909569566) (lf 8191201130125690634266) (lf 10537361557)) (node (lf 95509714830349899919622172) (lf 8412616103305648078876) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025162911) (lf 9372063005305799114848) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023841345) (lf 8191246156226359771144) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88255274414894044227608580) (lf 1116987274916986924) (lf 990900775847247914) (lf 88255274414894044227608580)) (node (lf 1459221260487196676) (lf 9297942731852075089960) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 57731273498697) (lf 7986806796) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490077) (lf 891802890870751244) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 999902477677985804) (lf 1335429)) (node (lf 11342766243) (lf 1116988374428614702) (lf 999902477678215228) (lf 11342766243)) (node (lf 7047159881) (lf 7896161319033439420456) (lf 7047159881) (lf 7047159881)) (node (lf 15906726115) (lf 891811142040076302) (lf 15906726115) (lf 15906726115))) (node (node (lf 352267) (lf 3318163) (lf 8781388847497343172622) (lf 352267)) (node (lf 130853629116558) (lf 1135023663659057236) (lf 130853629116558) (lf 130853629116558)) (node (lf 14698586323) (lf 9371972904725949218860) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 1112518862949941308) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346069) (lf 900803497686532120) (lf 8707601874500905631764) (lf 48929945346069)) (node (lf 12953526453) (lf 9297870667660967264284) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 9150620994035402981440) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419772) (lf 8191020976244990836744) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10671579279) (lf 1144001176099864606) (lf 8707854079378573721626) (lf 10671579279)) (node (lf 7084401006900703232156) (lf 9371972895929856196636) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321437) (lf 135798813179912) (lf 15101321437) (lf 15101321437)) (node (lf 17249050849) (lf 1062924286098735112) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483101701) (lf 3326269) (lf 130849266401292) (lf 2483101701)) (node (lf 92919941079177) (lf 864793392365174842) (lf 999907975236354118) (lf 92919941079177)) (node (lf 1679499) (lf 9372080988917983051816) (lf 1679499) (lf 1679499)) (node (lf 139104127639725) (lf 1152999578523328526) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 122889) (lf 3309933) (lf 8707709957593427836942) (lf 122889)) (node (lf 483379) (lf 1135030260728823904) (lf 483379) (lf 483379)) (node (lf 1098999269653364884) (lf 8486403089496225153070) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549845) (lf 135805658841176) (lf 16980549845) (lf 16980549845))) (node (node (lf 50031738707987) (lf 783712106397941788) (lf 990873288056700948) (lf 50031738707987)) (node (lf 138001394393243) (lf 7379472334386467536924) (lf 138001394393243) (lf 138001394393243)) (node (lf 105181121517887267174711324) (lf 8265105231896812109908) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139104664527037) (lf 738665108498317320) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15101075615) (lf 963877533915988008) (lf 7305757420083579682852) (lf 15101075615)) (node (lf 8523341855) (lf 8264916051025648255006) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 1071931485487259656) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326217) (lf 1062927584632881164) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 1153052355081388044) (lf 4764852231)) (node (lf 33538124898341) (lf 900827140743299136) (lf 1062970465587003480) (lf 33538124898341)) (node (lf 6241755149) (lf 8412553061706957799468) (lf 6241755149) (lf 6241755149)) (node (lf 110621361574202983892762670) (lf 1112510064575086618) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46732801187861) (lf 3424633) (lf 8191345238716696985614) (lf 46732801187861)) (node (lf 134702859460757) (lf 1144050654123114616) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 9371972905825460846638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024345) (lf 666607512983797768) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 51129237069845) (lf 1026927927893983260) (lf 8117306067439661121562) (lf 51129237069845)) (node (lf 68723570860061) (lf 7084360458003596869660) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701915) (lf 9371954913417183887446) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304358985951) (lf 1071931485487185928) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1017911383462019235) (lf 864785695783780396) (lf 8707863092075386617892) (lf 1017911383462019235)) (node (lf 12953559225) (lf 7379472340983537303592) (lf 12953559225) (lf 12953559225)) (node (lf 57731273482311) (lf 16576233484) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293461) (lf 84665214124044) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 7305604285601620901902) (lf 79791760605869319544422404)) (node (lf 12617883812) (lf 954873085252239432) (lf 1062970465587101788) (lf 12617883812)) (node (lf 14966972615) (lf 8265096202707324796972) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 16576610346) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 6936669407425293664276) (lf 7822230220957683957892)) (node (lf 1564839) (lf 7896161310237346398232) (lf 1564839) (lf 1564839)) (node (lf 66526963769417) (lf 8412724206189379584058) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980599019) (lf 639585916695986184) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 878304192522305566) (lf 9445579727140221845530) (lf 121506572230805)) (node (lf 106115557187741) (lf 8265096193911231774748) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194702) (lf 9372063008604333998182) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889590881) (lf 9445624753240890982408) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 99517413531813) (lf 1144008872681259052) (lf 129749620555818) (lf 99517413531813)) (node (lf 12027664488512367419398) (lf 8264952085320225423400) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 57731273269289) (lf 129750358917132) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490079) (lf 90166933094412) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3522857) (lf 108856349114380) (lf 90117)) (node (lf 125906229436549) (lf 878304193596047406) (lf 1153042459476590634) (lf 125906229436549)) (node (lf 127008023044231) (lf 9150422822457658785832) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282128667113555558440) (lf 135805658841100) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110511187370117) (lf 3178845) (lf 8707556835206096961550) (lf 110511187370117)) (node (lf 129754989961380) (lf 1117002668079775816) (lf 1062971565098729566) (lf 129754989961380)) (node (lf 16040714383) (lf 8412679162496524402732) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 129754385449002) (lf 2056439) (lf 2056439))) (node (node (lf 5838725143) (lf 107213658325003) (lf 693635713455046676) (lf 5838725143)) (node (lf 2023575) (lf 8486466127796380549144) (lf 2023575) (lf 2023575)) (node (lf 103971162662587912732344344) (lf 9298276008120105762874) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114816699) (lf 8190993954647226564616) (lf 17114816699) (lf 17114816699))) (node (node (lf 121508719730837) (lf 963857191004717086) (lf 8707755000186771390490) (lf 121508719730837)) (node (lf 139100906021021) (lf 9371900838335818137628) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371950412022486253726) (lf 98415417589768) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14167680482238152835136) (lf 1071931485487562760) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1597575) (lf 3359031) (lf 108857557303308) (lf 1597575)) (node (lf 15503515811) (lf 878304193998700596) (lf 990895279094595644) (lf 15503515811)) (node (lf 647245) (lf 8265105207707556298792) (lf 647245) (lf 647245)) (node (lf 1941613) (lf 78072305311758) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 990869989521440782) (lf 81000834017453136196747268)) (node (lf 4362461229) (lf 1026938375871692886) (lf 4362461229) (lf 4362461229)) (node (lf 8043744303020015894674) (lf 8412526041208705155118) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 1112511167039520838) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 1026927927625547800) (lf 999880487445282836) (lf 10268893333)) (node (lf 12953526425) (lf 7379454319987958022172) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 8265096218100487585864) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768189) (lf 6051225685288554807304) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12819095695) (lf 878297596123529256) (lf 8781650062872800903194) (lf 12819095695)) (node (lf 9298023808193998979228) (lf 9372062967922403770396) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821469) (lf 135798813556744) (lf 17248821469) (lf 17248821469)) (node (lf 17248821441) (lf 9445804897225986129928) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 1071977664975962124) (lf 2483200005)) (node (lf 101166412497032) (lf 963877535123947578) (lf 990900776652734534) (lf 101166412497032)) (node (lf 1794243) (lf 9150368781461153497132) (lf 1794243) (lf 1794243)) (node (lf 16980484269) (lf 135799618863124) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812127763) (lf 3260783) (lf 8191246159524894654478) (lf 1812127763)) (node (lf 1466515) (lf 1117018061242564708) (lf 1466515) (lf 1466515)) (node (lf 52232775721043) (lf 8265096203806836424750) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023543) (lf 1112518865097424988) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 864776899690758172) (lf 1153002877057957908) (lf 85232590957989897410068490)) (node (lf 1126004372998078618) (lf 9150359765465805717532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218709) (lf 9150593983432754987092) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345000124) (lf 738665112659066888) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 105563720745112) (lf 1035935127954047016) (lf 891802892078989348) (lf 105563720745112)) (node (lf 12819325103) (lf 8264979101420431556638) (lf 12819325103) (lf 12819325103)) (node (lf 7315693605) (lf 98415820259340) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 81366679191564) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 7305577264003856629774) (lf 11208302727)) (node (lf 59926403964941) (lf 1008913531800387648) (lf 1071978764487606360) (lf 59926403964941)) (node (lf 1695823) (lf 9150449846254446313516) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1112518860668239898) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108257235091) (lf 3187075) (lf 999877189581914126) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 8264898033328603856920) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 9297996781644673400884) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643491687329514818043960) (lf 891787497707765768) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237020685) (lf 1134992877333479452) (lf 84668301262874) (lf 51129237020685)) (node (lf 68723839311917) (lf 8486340029205837201436) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 9150612004428334268512) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106302) (lf 8191201120230085984264) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894308389) (lf 963864887586111532) (lf 103359999082538) (lf 55528894308389)) (node (lf 1728707) (lf 9371720700947792756776) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 12013207564) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522841) (lf 999883785980035084) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155655) (lf 3260715) (lf 6979665932) (lf 155655)) (node (lf 8412526037914533249156) (lf 954858787842981934) (lf 129749620686890) (lf 8412526037914533249156)) (node (lf 1646665) (lf 9150449844055423057960) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 666610818162524174) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803497552822404) (lf 3293533) (lf 6936714440123032567822) (lf 900803497552822404)) (node (lf 3154436111) (lf 963886881576763476) (lf 9445804944504986124382) (lf 3154436111)) (node (lf 1679561) (lf 8486511174787770613804) (lf 1679561) (lf 1679561)) (node (lf 2056419) (lf 140754065293354) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 774702708119928856) (lf 738671705568083988) (lf 10671546515)) (node (lf 3825639449) (lf 6346391615862070296604) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 9150485886046581620800) (lf 6376104027) (lf 6376104027)) (node (lf 2072701) (lf 9445372551661757775880) (lf 2072701) (lf 2072701))) (node (node (lf 52228882882575) (lf 1026907585788018718) (lf 999883785980543002) (lf 52228882882575)) (node (lf 106115557073053) (lf 8486511165991677591580) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329689) (lf 1112467182413004808) (lf 70925010329689) (lf 70925010329689)) (node (lf 141304359002305) (lf 8707854069482969071624) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1335443) (lf 3522871) (lf 1062958370958917644) (lf 1335443)) (node (lf 8486285992611741450374) (lf 963877534721294388) (lf 8707863105269526151228) (lf 8486285992611741450374)) (node (lf 876623) (lf 9298167911833444024360) (lf 876623) (lf 876623)) (node (lf 13429720636300764741676) (lf 1062927584633184270) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206178758790) (lf 3539303) (lf 1071934784022069262) (lf 783713206178758790)) (node (lf 532527) (lf 1144031962425442390) (lf 532527) (lf 532527)) (node (lf 5973385237) (lf 7379562416274619760686) (lf 5973385237) (lf 5973385237)) (node (lf 7852564533) (lf 1153030368271532102) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1144021517937393688) (lf 8117414150532183326740) (lf 12416393365)) (node (lf 16711622809) (lf 8486258964412544385052) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 8486466154184659615816) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 693629115311538184) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218043535) (lf 864783496760524840) (lf 1153006175592972314) (lf 122606218043535)) (node (lf 4362592287) (lf 6862945487022662680606) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 1112511162878771208) (lf 6913040483) (lf 6913040483)) (node (lf 3252619) (lf 78068144259084) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1071978764487606284) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 1026927929907249210) (lf 999907975907491910) (lf 90068884532267570048622602)) (node (lf 1925259) (lf 8264952087519248678956) (lf 1925259) (lf 1925259)) (node (lf 69826438291535) (lf 1112518860265586708) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 3482023) (lf 9445624756539425865742) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 1144039659006836836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 8412724199592309817390) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974935) (lf 1062971569863491678) (lf 974935) (lf 974935))) (node (node (lf 8043492070650799079562) (lf 954848892238331932) (lf 9445723839029763080212) (lf 8043492070650799079562)) (node (lf 35738222026781) (lf 7822203199355556839452) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265136760400524181660) (lf 9298185950421209350228) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089087) (lf 846751500763217928) (lf 2089087) (lf 2089087))) (node (node (lf 123158188490904) (lf 1144021519011135528) (lf 1071946878650351652) (lf 123158188490904)) (node (lf 17114325167) (lf 9298113863140357341214) (lf 17114325167) (lf 17114325167)) (node (lf 134156258156770) (lf 98416625664012) (lf 134156258156770) (lf 134156258156770)) (node (lf 3244303) (lf 990873288056143884) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 666610817155891214) (lf 13355835527)) (node (lf 4094009357) (lf 1116998270033264704) (lf 140746079141976) (lf 4094009357)) (node (lf 7449862223) (lf 7896107278036934131756) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 846775147242684452) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516071190661) (lf 3416479) (lf 1062927584633618446) (lf 99516071190661)) (node (lf 1564857) (lf 8412490000317058220056) (lf 1564857) (lf 1564857)) (node (lf 48934106505241) (lf 8412670162993851039802) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905708437688) (lf 74773770108936) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10478164998020038606868) (lf 878294296917508126) (lf 7305757414586021543962) (lf 10478164998020038606868)) (node (lf 68723570810909) (lf 8265006121918684200988) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424395685918) (lf 9298194964217533874272) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2105473) (lf 9445579717244617195528) (lf 2105473) (lf 2105473))) (node (node (lf 88255274378863047984037892) (lf 1026915282369413164) (lf 1062952873400696874) (lf 88255274378863047984037892)) (node (lf 1459212463857270788) (lf 8412499016312405999656) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1108016365720617126) (lf 135804584968204) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277083) (lf 1153006175592333324) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 891816085010481164) (lf 1106053)) (node (lf 3154452519) (lf 1026916381881040942) (lf 8707755018878469062716) (lf 3154452519)) (node (lf 57730333745223) (lf 8486403086197690269736) (lf 57730333745223) (lf 57730333745223)) (node (lf 8255299691) (lf 806234502782550030) (lf 8255299691) (lf 8255299691))) (node (node (lf 106507) (lf 3244383) (lf 8191093037137563779086) (lf 106507)) (node (lf 131404458745999) (lf 1035944475614822484) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 8486529189186280128556) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 1112511166368432188) (lf 1859763) (lf 1859763))) (node (node (lf 14429642887) (lf 837753102903230488) (lf 8117306064141126238228) (lf 14429642887)) (node (lf 8120705081) (lf 8264852999531353325596) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 9150593972437638709312) (lf 14832853203) (lf 14832853203)) (node (lf 70926889361469) (lf 6936642379230459625480) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10551960982613777399822) (lf 1116999920575774750) (lf 1153006175592841242) (lf 10551960982613777399822)) (node (lf 139100905971885) (lf 8486529180390187106332) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585337444088922204) (lf 806234502379896840) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304358772929) (lf 8707863076682223829000) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1089541) (lf 3506491) (lf 122052099637260) (lf 1089541)) (node (lf 57727112224777) (lf 1116999922052169780) (lf 1153024867290644540) (lf 57727112224777)) (node (lf 1679555) (lf 9371972902526925963304) (lf 1679555) (lf 1679555)) (node (lf 15906726117) (lf 1071955127135223822) (lf 15906726117) (lf 15906726117))) (node (node (lf 7600842271574514024582) (lf 3195245) (lf 8117414147233648443406) (lf 7600842271574514024582)) (node (lf 532521) (lf 1035951072684589152) (lf 532521) (lf 532521)) (node (lf 134705007206549) (lf 7822320302841473335342) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114389) (lf 12013338712) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 878294296783290396) (lf 9445579723841686962196) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 6641602571436743295004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 105180088500219139439820828) (lf 8486529204579442917448) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141304224653501) (lf 8707556831907562078216) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15100797085) (lf 954855485616750603) (lf 891802890870800420) (lf 15100797085)) (node (lf 8523341883) (lf 7379472335485979164702) (lf 8523341883) (lf 8523341883)) (node (lf 15772475619) (lf 1062947927477813256) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 990869989521211404) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 140746079141900) (lf 1006706695)) (node (lf 4094009387) (lf 1135009370007896122) (lf 1153030364848783430) (lf 4094009387)) (node (lf 893005) (lf 7822257251347178405932) (lf 893005) (lf 893005)) (node (lf 13503516619794991923246) (lf 1112492472388780058) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 29139004497941) (lf 3252619) (lf 1062927584633487374) (lf 29139004497941)) (node (lf 101716973625493) (lf 1144040762276560998) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 8486529190285791756334) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023639) (lf 140749501890664) (lf 2023639) (lf 2023639))) (node (node (lf 1286173) (lf 1008892087766876188) (lf 1071938082557460500) (lf 1286173)) (node (lf 68723570860085) (lf 9297942725255005323292) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976408625308) (lf 8486511197877514797142) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634747966) (lf 999873890375516168) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11208532131) (lf 878300894926897196) (lf 8707854084876131860516) (lf 11208532131)) (node (lf 11806492703664705601592) (lf 9372062969021915398174) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008066820260004) (lf 3422896140) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178773) (lf 1071938082556772364) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2751668233) (lf 3408215) (lf 6051225688587089690638) (lf 2751668233)) (node (lf 59926403915789) (lf 1144019867797536832) (lf 8707863122861712195676) (lf 59926403915789)) (node (lf 1827023) (lf 9150485875051465343020) (lf 1827023) (lf 1827023)) (node (lf 2105581) (lf 135800692736036) (lf 2105581) (lf 2105581))) (node (node (lf 7822122132367603810436) (lf 3359103) (lf 9445795893325266255886) (lf 7822122132367603810436)) (node (lf 1564851) (lf 8265042148516679974936) (lf 1564851) (lf 1564851)) (node (lf 53332287332377) (lf 9371900854828492554298) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389615675) (lf 5460875831733246869512) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684861595) (lf 878297595452440606) (lf 846761399320805402) (lf 12684861595)) (node (lf 95509714816837451367415836) (lf 8486403079600620503068) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202833862815) (lf 9372081019704308629600) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808609) (lf 891787499989942280) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 95119098552483) (lf 1116999921515298860) (lf 120952453791786) (lf 95119098552483)) (node (lf 1630279) (lf 9371729708147047514152) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 16576741388) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522845) (lf 90165859352588) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 103361072824332) (lf 1597573)) (node (lf 11745435815) (lf 1116999921649516590) (lf 103361073053756) (lf 11745435815)) (node (lf 5973286921) (lf 8265096200508301541416) (lf 5973286921) (lf 5973286921)) (node (lf 16846266603) (lf 1112497969141694478) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171595) (lf 3342687) (lf 9445471634152094990350) (lf 1171595)) (node (lf 130854635823246) (lf 1135023667417153620) (lf 130854635823246) (lf 130854635823246)) (node (lf 14295916691) (lf 9298276000423524368428) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 1153024870713393212) (lf 8389599349) (lf 8389599349))) (node (node (lf 48929945329673) (lf 900827138058944536) (lf 8781388850795878055956) (lf 48929945329673)) (node (lf 12416622761) (lf 9371657643955939688476) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 9298276011418640646208) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658288700) (lf 666607518621007880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12819095707) (lf 1144021518340046878) (lf 8781641055673546145818) (lf 12819095707)) (node (lf 9298023808194401697964) (lf 9150620974244193681436) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490653) (lf 846775145363636232) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249050817) (lf 1071931485487693832) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 73733) (lf 3350935) (lf 140746079010828) (lf 73733)) (node (lf 101716168319113) (lf 878307492936286266) (lf 108858631192646) (lf 101716168319113)) (node (lf 1695939) (lf 7379481350381815316524) (lf 1695939) (lf 1695939)) (node (lf 16980484325) (lf 806234503185203220) (lf 16980484325) (lf 16980484325))) (node (node (lf 106505) (lf 3342701) (lf 8781496933888400261134) (lf 106505)) (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 134154714497172) (lf 9150485876150976970798) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980549813) (lf 140749501890648) (lf 16980549813) (lf 16980549813))) (node (node (lf 85231410240267290920763402) (lf 878297595318222876) (lf 999880487445659668) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 7822194192156302082076) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105181121531399715324264476) (lf 8412679184486756958292) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 139104664395965) (lf 7305649318299359805448) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12953297049) (lf 1008898684836642856) (lf 8191201135623248773156) (lf 12953297049)) (node (lf 12953575611) (lf 9150359766565317345310) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 1071955126732570632) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 1071934784021839884) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 5682263785514463297550) (lf 4764917767)) (node (lf 24741897609229) (lf 954868683447631936) (lf 1071977664975962200) (lf 24741897609229)) (node (lf 7315496973) (lf 9150422824656682041388) (lf 7315496973) (lf 7315496973)) (node (lf 16040943847) (lf 1112511164086730778) (lf 16040943847) (lf 16040943847))) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 990869990327156750) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 1144050657881211000) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 9150620984139798331438) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 693629111150673928) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537051025421) (lf 1035913685531148316) (lf 8191093043734633545754) (lf 33537051025421)) (node (lf 35738221977645) (lf 7084387479601361141788) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690001999) (lf 9150621006130030886998) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304358887647) (lf 1152996279987814408) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 878307491996762156) (lf 9445732855025110859812) (lf 1351717)) (node (lf 17248559293) (lf 8264916056523206393896) (lf 17248559293) (lf 17248559293)) (node (lf 61029942616135) (lf 103366105989132) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375385) (lf 846761396367736844) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92919001325703) (lf 3211609) (lf 693632413846421518) (lf 92919001325703)) (node (lf 129754989961380) (lf 963880284506996808) (lf 1071977664976060508) (lf 129754989961380)) (node (lf 16040714439) (lf 8412670155297269645356) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 135804450734122) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7305604288900155785236) (lf 7822230220957885309060)) (node (lf 1564823) (lf 8265096191712208519192) (lf 1564823) (lf 1564823)) (node (lf 53332287234073) (lf 8486511182484352008250) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980599003) (lf 6936615357632695353352) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 864777999202385950) (lf 891797394520850458) (lf 121508719730843)) (node (lf 139101174472891) (lf 8412670146501176623132) (lf 139101174472891) (lf 139101174472891)) (node (lf 8265145767599913156766) (lf 9372081032898448162936) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889590849) (lf 990866690986934280) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 95119098552453) (lf 1144021519279570988) (lf 140746079010858) (lf 95119098552453)) (node (lf 12027736546106405347334) (lf 9150395800859894513704) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738633) (lf 135805524606988) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227941) (lf 1062939679260966924) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 5905924108) (lf 155653)) (node (lf 6641602578041397330052) (lf 864786795295408174) (lf 122052770775082) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 9297996775047603634216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757367775272) (lf 140749501890572) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 110512261111941) (lf 3195229) (lf 8781343811501069385742) (lf 110512261111941)) (node (lf 1433647) (lf 1117002671837872200) (lf 1071978764487688286) (lf 1433647)) (node (lf 15101190345) (lf 9150548925446248644652) (lf 15101190345) (lf 15101190345)) (node (lf 2023651) (lf 135805524607018) (lf 2023651) (lf 2023651))) (node (node (lf 10268893331) (lf 878287699444989976) (lf 8707556838504631844884) (lf 10268893331)) (node (lf 9076653869361316282518) (lf 9150548914451132366872) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 103972048137830297584074776) (lf 9372062984415078187066) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16846250171) (lf 639585920856735752) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282651873428) (lf 963877533244899358) (lf 8781541976481743814682) (lf 990895282651873428)) (node (lf 106115557138605) (lf 8265105201110486532124) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843297) (lf 74774776741896) (lf 1843297) (lf 1843297)) (node (lf 14167680481138641207360) (lf 1152996279988191240) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1204363) (lf 3408183) (lf 990900775847247884) (lf 1204363)) (node (lf 11745419399) (lf 878307492533633076) (lf 8707854098070271393852) (lf 11745419399)) (node (lf 745549) (lf 9150548923247225389096) (lf 745549) (lf 745549)) (node (lf 68726792429613) (lf 98415820996622) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171471) (lf 3539301) (lf 999877188910399502) (lf 1171471)) (node (lf 385069) (lf 1035945575126450262) (lf 385069) (lf 385069)) (node (lf 1744981) (lf 8486313017503677579310) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 108863664488518) (lf 8389566549) (lf 8389566549))) (node (node (lf 84122774184073) (lf 1035935126880305176) (lf 81370840121364) (lf 84122774184073)) (node (lf 16711688377) (lf 7822176177757792567324) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 8412670170690432434248) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 693629112224530440) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14966579343) (lf 878300894658461736) (lf 9445732849527552720922) (lf 14966579343)) (node (lf 1564735) (lf 9372080982320913285148) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 990890333439754248) (lf 1843421) (lf 1843421)) (node (lf 9482770506747171569856) (lf 666610811518697484) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 172037) (lf 3547567) (lf 1153042459476590604) (lf 172037)) (node (lf 32438747504683) (lf 1008908580441292858) (lf 8707854103567829532742) (lf 32438747504683)) (node (lf 1925315) (lf 9297942734051098345516) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 1112510064172433428) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 3285391) (lf 891790798524825614) (lf 10134659219)) (node (lf 1482805) (lf 1117018065000661092) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 9298113871936450363438) (lf 52232775721031) (lf 52232775721031)) (node (lf 991351) (lf 1112519964609069148) (lf 991351) (lf 991351))) (node (node (lf 87421711769747) (lf 878307490923020316) (lf 990873288862040084) (lf 87421711769747)) (node (lf 1548349) (lf 9297933718055750565916) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 9298167936022699835476) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513899808129212) (lf 8707601867903835865096) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 123155906789528) (lf 1116985075893731368) (lf 990882084149723172) (lf 123155906789528)) (node (lf 12819325087) (lf 9150422816960100646942) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280612) (lf 135799215603724) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326221) (lf 846758097832804364) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 666610816082149390) (lf 13355786375)) (node (lf 4094009381) (lf 1026926277485690944) (lf 1153043558988234840) (lf 4094009381)) (node (lf 6375989319) (lf 9298023798844391161900) (lf 6375989319) (lf 6375989319)) (node (lf 17114718415) (lf 1153019921233346586) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108525670547) (lf 3219847) (lf 8707863079980758712334) (lf 117108525670547)) (node (lf 516119) (lf 9150341748868272947224) (lf 516119) (lf 516119)) (node (lf 66526963769431) (lf 9298023803242437673012) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477940) (lf 74772696367112) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 51131384569877) (lf 1135014318951071772) (lf 990876586591207450) (lf 51131384569877)) (node (lf 68723839311901) (lf 9150422815860589019164) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664186958) (lf 9298185957018279116896) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099733975230) (lf 846751503716155400) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894341157) (lf 963877534184423468) (lf 990895278289027114) (lf 55528894341157)) (node (lf 1859779) (lf 6862972514117985091624) (lf 1859779) (lf 1859779)) (node (lf 1108016365720846534) (lf 16576610316) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162395) (lf 84669374873612) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286727) (lf 3309867) (lf 129749620178956) (lf 286727)) (node (lf 8412526040113556504708) (lf 954870335063883822) (lf 140746079141930) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 9298023796645367906344) (lf 5973286983) (lf 5973286983)) (node (lf 7315742819) (lf 693632411363393550) (lf 7315742819) (lf 7315742819))) (node (node (lf 900812293645844612) (lf 3342685) (lf 7305649321597894688782) (lf 900812293645844612)) (node (lf 7449468943) (lf 1008922874092453972) (lf 1153051255569743976) (lf 7449468943)) (node (lf 1843405) (lf 9150593961442522431532) (lf 1843405) (lf 1843405)) (node (lf 2056403) (lf 135802303217724) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 878296495538143256) (lf 6936714443421567451156) (lf 14429642899)) (node (lf 8120639541) (lf 6862900449926877265948) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 8265096213702441074752) (lf 6241869851) (lf 6241869851)) (node (lf 68727732019293) (lf 5682263782215928414216) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52231030431759) (lf 1026927928028200990) (lf 84669375381530) (lf 52231030431759)) (node (lf 139101174472877) (lf 9150593952646429409308) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313305) (lf 806229004821676040) (lf 70925010313305) (lf 70925010313305)) (node (lf 17249067257) (lf 8781641045777941495816) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1071965570347876364) (lf 1597587)) (node (lf 1384489) (lf 1008913530995081268) (lf 8781650081564498575420) (lf 1384489)) (node (lf 876635) (lf 9371954888128416448552) (lf 876635) (lf 876635)) (node (lf 13429788191944845393964) (lf 1062947927880466446) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 927828394254614662) (lf 3178857) (lf 1152999578522697742) (lf 927828394254614662)) (node (lf 4362444841) (lf 1144031966183538774) (lf 4362444841) (lf 4362444841)) (node (lf 6241820693) (lf 8412580084404233699374) (lf 6241820693) (lf 6241820693)) (node (lf 7852433461) (lf 120952453791795) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094446217) (lf 711654512359882780) (lf 8191201126827155750932) (lf 101715094446217)) (node (lf 1531963) (lf 9150341751067296202780) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 9150548940839411433544) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 8117261021547782684680) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140077751713934) (lf 878307491728326696) (lf 8781713113267584204826) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 7822176178857304195102) (lf 8523358271) (lf 8523358271)) (node (lf 7181492323) (lf 98415418343432) (lf 7181492323) (lf 7181492323)) (node (lf 3293443) (lf 846754799297871884) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 1153043558988234764) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 1035935129162006586) (lf 9445732873716808532038) (lf 90068884532266470469812234)) (node (lf 8634058124478226382986) (lf 9297969755648862617644) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826438291503) (lf 1153057304226037780) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161240211) (lf 3391859) (lf 990869989521817614) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 1144039662764933220) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976631495) (lf 8486511175887282241582) (lf 122609976631495) (lf 122609976631495)) (node (lf 2040055) (lf 1112518865231642718) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539944263818) (lf 954870333855924252) (lf 999880488116797460) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 8264925057125391384604) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 9298276022413756923988) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023726687) (lf 891787497708011528) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1335331) (lf 783720902490964012) (lf 1153011673150980132) (lf 1335331)) (node (lf 17114325151) (lf 8412724190796216795166) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260004) (lf 135800021008396) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293455) (lf 999880487445102604) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13356032135) (lf 3195219) (lf 8707529813608332689422) (lf 13356032135)) (node (lf 7315365933) (lf 1116999922857476160) (lf 1071986461069115480) (lf 7315365933)) (node (lf 6375989263) (lf 8265042159511796252716) (lf 6375989263) (lf 6375989263)) (node (lf 17248936173) (lf 135800692604964) (lf 17248936173) (lf 17248936173))) (node (node (lf 117110136316053) (lf 3441021) (lf 1071934784022577166) (lf 117110136316053)) (node (lf 1515687) (lf 9150359763266782461976) (lf 1515687) (lf 1515687)) (node (lf 66526426882073) (lf 8486457139288823463994) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754200477880) (lf 1062924286097981448) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10478164998020038606860) (lf 774706006654812190) (lf 846761398247063578) (lf 10478164998020038606860)) (node (lf 68723570745373) (lf 7822320292945868685340) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658223678075989245982) (lf 9371981940512506298464) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70927023841401) (lf 891787498916200456) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274414891845003001860) (lf 1026927928967725100) (lf 1071960072789655594) (lf 88255274414891845003001860)) (node (lf 1459221259950292996) (lf 8486285992607378423848) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 9076870067985174806694) (lf 6979739660) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293467) (lf 90162772344844) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 103359999082508) (lf 1138821)) (node (lf 6912548903) (lf 1035923581135798318) (lf 9445624781828193304636) (lf 6912548903)) (node (lf 48933166964745) (lf 9150485872852442087464) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960491) (lf 738668412200583182) (lf 7449960491) (lf 7449960491))) (node (node (lf 122891) (lf 3277151) (lf 738668411193950222) (lf 122891)) (node (lf 104465350049934) (lf 1117009265149542484) (lf 104465350049934) (lf 104465350049934)) (node (lf 12470404365078758055954) (lf 9150611975841031946284) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1728691) (lf 103366106349628) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 878304192119652376) (lf 8191093040436098662420) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 8412426952121298173980) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 9298167925027583557696) (lf 16846135515) (lf 16846135515)) (node (lf 68727329366109) (lf 7305577260705321746440) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10551960982613777367054) (lf 1134993976845107230) (lf 8191345245313766752282) (lf 10551960982613777367054)) (node (lf 139100905971869) (lf 9150611967044938924060) (lf 139100905971869) (lf 139100905971869)) (node (lf 1585337444088922200) (lf 738665113665699848) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 17249050873) (lf 8781650052977196253192) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3522875) (lf 6980042764) (lf 872488965)) (node (lf 7046766601) (lf 1135014320561684532) (lf 9445795918614033694780) (lf 7046766601)) (node (lf 1794253) (lf 9150620980841263448104) (lf 1794253) (lf 1794253)) (node (lf 16980484331) (lf 1112519959374577678) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739465) (lf 3244397) (lf 8191201123528620867598) (lf 1006739465)) (node (lf 1369129474180087848) (lf 1117015862219309152) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 134155184283858) (lf 8265042160611307880494) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712114357) (lf 16576741464) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437673631771) (lf 774704907143184412) (lf 891794095985967124) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 6862963500321660567580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105181121531399715726983196) (lf 9150611991234194735176) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224522429) (lf 8781343808202534502408) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12953313433) (lf 954855489308098600) (lf 90165859401764) (lf 12953313433)) (node (lf 4228243487) (lf 7822194193255813709854) (lf 4228243487) (lf 4228243487)) (node (lf 15504007331) (lf 1062924286836965384) (lf 15504007331) (lf 15504007331)) (node (lf 3383707) (lf 999877188910170124) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1071986461069115404) (lf 4764803079)) (node (lf 3020251149) (lf 1135014320964337722) (lf 999920069864292440) (lf 3020251149)) (node (lf 630797) (lf 7896044227642150830124) (lf 630797) (lf 630797)) (node (lf 13503584176538449985582) (lf 1112497969947000858) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46731190542357) (lf 3375481) (lf 1071934784022446094) (lf 46731190542357)) (node (lf 103915996881045) (lf 1135043454868357240) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 9150611976940543574062) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 1153057310131617900) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 1008913529384468508) (lf 1153002877058088980) (lf 15944730714125)) (node (lf 33539064438813) (lf 9371729701549977747484) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 9150593984532266614870) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 74773770354696) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15235063971) (lf 837764098019508268) (lf 8781641061171104284708) (lf 15235063971)) (node (lf 12953575613) (lf 6862963506918730334248) (lf 12953575613) (lf 12953575613)) (node (lf 134156258156708) (lf 12012830732) (lf 134156258156708) (lf 134156258156708)) (node (lf 3227925) (lf 1153002877057400844) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4899151881) (lf 3424599) (lf 693632410759413774) (lf 4899151881)) (node (lf 59927477723149) (lf 1144021520621748288) (lf 8781650099156684619868) (lf 59927477723149)) (node (lf 1958095) (lf 9298059827641410191404) (lf 1958095) (lf 1958095)) (node (lf 17181819116) (lf 103366105989162) (lf 17181819116) (lf 17181819116))) (node (node (lf 7822230220957885309074) (lf 3383707) (lf 9445804900524521013262) (lf 7822230220957885309074)) (node (lf 1466535) (lf 8486403077401597247512) (lf 1466535) (lf 1466535)) (node (lf 66526426865737) (lf 8265105217603160948794) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523833403) (lf 5682236760618164142088) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832345243) (lf 878300893987373086) (lf 8707709964190497603610) (lf 14832345243)) (node (lf 106115557187765) (lf 9150485866255372320796) (lf 106115557187765) (lf 106115557187765)) (node (lf 122610245099679) (lf 9150621013826612281444) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023808577) (lf 8707754990291166740488) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99517145063587) (lf 1135001673426501676) (lf 122052099637290) (lf 99517145063587)) (node (lf 56630687899719) (lf 6862999535715749363752) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 129749620252684) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359007) (lf 990882084149297164) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3473717) (lf 1062952873400696844) (lf 1138823)) (node (lf 11342766215) (lf 1135002772938129454) (lf 1062952873400926268) (lf 11342766215)) (node (lf 7047028745) (lf 8412670153098246389800) (lf 7047028745) (lf 7047028745)) (node (lf 16040943843) (lf 98415820865550) (lf 16040943843) (lf 16040943843))) (node (node (lf 1269899) (lf 3375457) (lf 846754799298101262) (lf 1269899)) (node (lf 1071961176664227982) (lf 1144030866671910996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 9372062976718496792620) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 1153057306910392380) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330428896601853558792) (lf 954870333587488792) (lf 9445471637450629873684) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 6346436651858344083484) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 9372062987713613070400) (lf 14967070875) (lf 14967070875)) (node (lf 114852565098911132447113276) (lf 8707529810309797806088) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14966579355) (lf 774711504212951080) (lf 9445723842328297963546) (lf 14966579355)) (node (lf 9298023808194401697948) (lf 9298194926834138529820) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321437) (lf 1112492471180820488) (lf 15101321437) (lf 15101321437)) (node (lf 141304224555201) (lf 1152996279988322312) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 999920069864292364) (lf 1409392645)) (node (lf 101166412513444) (lf 900827140340645946) (lf 1062958370959065158) (lf 101166412513444)) (node (lf 1794255) (lf 8264925065921484406828) (lf 1794255) (lf 1794255)) (node (lf 15906676941) (lf 1112479277846396948) (lf 15906676941) (lf 15906676941))) (node (node (lf 149534520999944) (lf 3162479) (lf 9445579720543152078862) (lf 149534520999944)) (node (lf 1482931) (lf 1144037459983581280) (lf 1482931) (lf 1482931)) (node (lf 1098999269653364884) (lf 9298059828740921819182) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 140754065293400) (lf 16443547861) (lf 16443547861))) (node (node (lf 85232590831888008332066826) (lf 878300893853155356) (lf 81370840498196) (lf 85232590831888008332066826)) (node (lf 1126004373065261234) (lf 8264916049926136627228) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103053766869) (lf 9150548947436481200212) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104127525053) (lf 738665111585325064) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15100780697) (lf 1008913530189774888) (lf 846766896878944292) (lf 15100780697)) (node (lf 12953575599) (lf 9297933719155262193694) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 1071931486091722760) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 1152999578522468364) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 6051198666989325418510) (lf 4765048839)) (node (lf 59926403964965) (lf 954870336271843392) (lf 1153042459476590680) (lf 59926403964965)) (node (lf 1810637) (lf 9297996777246626889772) (lf 1810637) (lf 1810637)) (node (lf 17114718443) (lf 98416626303002) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980732527781374738436) (lf 3473785) (lf 8707854072781503954958) (lf 83418980732527781374738436)) (node (lf 6936804533563976614036) (lf 1144052853146370172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603593) (lf 9298194936729743179822) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643749955258445950943320) (lf 738665108095467528) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51129237069837) (lf 1035935127148740636) (lf 738675008263716890) (lf 51129237069837)) (node (lf 35738221977629) (lf 7822257242551085383708) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 9298194958719975735382) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358756543) (lf 7305757404690416893960) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528088969251) (lf 954857688331354156) (lf 1153011673151111204) (lf 55528088969251)) (node (lf 17248559289) (lf 8412490009113151242280) (lf 17248559289) (lf 17248559289)) (node (lf 61029942616103) (lf 135802302988300) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408153) (lf 891797393312530444) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370119) (lf 3227993) (lf 8117261024846317568014) (lf 110511187370119)) (node (lf 15839109284) (lf 1008916280780783688) (lf 1153042459476688988) (lf 15839109284)) (node (lf 13893165199) (lf 9150539918246993887276) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 135804584968234) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 3178881) (lf 693635712381304852) (lf 1237015)) (node (lf 2023615) (lf 8412670144302153367576) (lf 2023615) (lf 2023615)) (node (lf 66526963769369) (lf 9150593969139103825978) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980598971) (lf 7305550239107557474312) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684861589) (lf 878307491057238046) (lf 8117459189826991996954) (lf 12684861589)) (node (lf 103916399665325) (lf 8486457122796149047324) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194654) (lf 135800021213210) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889394241) (lf 999873890375893000) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125905692598437) (lf 810743599766863918) (lf 999920069864292394) (lf 125905692598437)) (node (lf 127008023060679) (lf 9371756729744811786280) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 130849266098188) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309861) (lf 1071946878649925644) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 120952453414924) (lf 286725)) (node (lf 8412526040113757855906) (lf 878307492130979886) (lf 1062971565098647594) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 9371783751342576058408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757233557544) (lf 140754065293324) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 110512261243017) (lf 3244381) (lf 9445426598155821203470) (lf 110512261243017)) (node (lf 3154468879) (lf 1135017070347386952) (lf 1153043558988316766) (lf 3154468879)) (node (lf 1695945) (lf 9371909854331165917228) (lf 1695945) (lf 1695945)) (node (lf 2023635) (lf 130853897093162) (lf 2023635) (lf 2023635))) (node (node (lf 10671562903) (lf 878288798956634136) (lf 8781343814799604269076) (lf 10671562903)) (node (lf 4362543157) (lf 9150593950447406153752) (lf 4362543157) (lf 4362543157)) (node (lf 103972048137830297449857048) (lf 7822320312737077985344) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16846119099) (lf 8707502788712033533960) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 1008893187278503966) (lf 9445624763136495632410) (lf 1302559)) (node (lf 106115557138589) (lf 9371909845535072895004) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690051161) (lf 135798812934152) (lf 53332690051161) (lf 53332690051161)) (node (lf 17249067261) (lf 8191345235418162102280) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335435) (lf 3424567) (lf 999907975236206604) (lf 1335435)) (node (lf 15503581351) (lf 900827139937992756) (lf 9445723861019995635772) (lf 15503581351)) (node (lf 876621) (lf 8412724196293774934056) (lf 876621) (lf 876621)) (node (lf 13429788191944845590604) (lf 78073312378894) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3154370575) (lf 3359079) (lf 78072305238030) (lf 3154370575)) (node (lf 4362461225) (lf 1117010368419266646) (lf 4362461225) (lf 4362461225)) (node (lf 6241853525) (lf 8264979110216524578862) (lf 6241853525) (lf 6241853525)) (node (lf 8389566517) (lf 135802974437446) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893321) (lf 1116999920173121560) (lf 1062930883167993876) (lf 10268893321)) (node (lf 12416524441) (lf 8264898035527627112476) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605853) (lf 9150539933640156676168) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 6936669400828223897608) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14966841503) (lf 837761898996252712) (lf 1062934181703385114) (lf 14966841503)) (node (lf 4362592315) (lf 6346436652957855711262) (lf 4362592315) (lf 4362592315)) (node (lf 17248821469) (lf 1112510063367127048) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 693632409685573644) (lf 3162371) (lf 3162371)))) (node (node (node (lf 303109) (lf 3178821) (lf 122052770775052) (lf 303109)) (node (lf 90067113590792198824411146) (lf 1008913531397734458) (lf 8781641079862801956934) (lf 90067113590792198824411146)) (node (lf 1925339) (lf 6862999537914772619308) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 135799618994196) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3309935) (lf 8707754993589701623822) (lf 10403094675)) (node (lf 33538661720085) (lf 1135032459752079460) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 9371900848231422787630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040503) (lf 122057804021854) (lf 1040503) (lf 1040503))) (node (node (lf 102815008792731) (lf 900805696709787676) (lf 8707854076080038838292) (lf 102815008792731)) (node (lf 35738222026805) (lf 9371720694350722990108) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 8486529211176512684116) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 8781388844198808289288) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123158188507292) (lf 1116999921246863400) (lf 90166933520420) (lf 123158188507292)) (node (lf 17114325179) (lf 8265096195010743402526) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681061) (lf 98416222961676) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162383) (lf 891794094777597964) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3293515) (lf 8117234003248553295886) (lf 10134610055)) (node (lf 3020201997) (lf 1026927930309902400) (lf 129749620686936) (lf 3020201997)) (node (lf 7449731143) (lf 9371810775139363586092) (lf 7449731143) (lf 7449731143)) (node (lf 17114718383) (lf 1153057304628690970) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339658901) (lf 3375485) (lf 8781650056275731136526) (lf 99516339658901)) (node (lf 93696104730989123072213014) (lf 7822194189957278826520) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332287348761) (lf 9298023806540972556346) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410315284664) (lf 990866690986311688) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569869) (lf 1144000076588236828) (lf 999883785980166170) (lf 51131384569869)) (node (lf 33538661785629) (lf 9297996768450533867548) (lf 33538661785629) (lf 33538661785629)) (node (lf 105784551419033653416149022) (lf 9371972933313251541088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881518900173848766) (lf 8707709954294892953608) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88253503491431971867082756) (lf 1008900883859898412) (lf 999902477677985834) (lf 88253503491431971867082756)) (node (lf 6778691657) (lf 7822203205952626606120) (lf 6778691657) (lf 6778691657)) (node (lf 1108016365720846502) (lf 120958292295692) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195163) (lf 1062934181702746124) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 130849266024460) (lf 286739)) (node (lf 8412526040113757855876) (lf 963877534318641198) (lf 8117459208518689669180) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 9371810772940340330536) (lf 7047028807) (lf 7047028807)) (node (lf 7315742763) (lf 693632415926796302) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812294652502150) (lf 3162463) (lf 738668410120208398) (lf 900812294652502150)) (node (lf 61026049810447) (lf 1008922877850550356) (lf 61026049810447) (lf 61026049810447)) (node (lf 1843401) (lf 9298167914032467279916) (lf 1843401) (lf 1843401)) (node (lf 2056371) (lf 1112510066856788028) (lf 2056371) (lf 2056371))) (node (node (lf 10671546503) (lf 878297595049787416) (lf 7305649324896429572116) (lf 10671546503)) (node (lf 4362543145) (lf 7822131141761518780444) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 9150539929242110165056) (lf 6376087579) (lf 6376087579)) (node (lf 70926889492573) (lf 6051198663690790535176) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10551816850382935736334) (lf 1035935127282958366) (lf 1062934181703254042) (lf 10551816850382935736334)) (node (lf 139101174472861) (lf 9298167905236374257692) (lf 139101174472861) (lf 139101174472861)) (node (lf 1585320401457348696) (lf 1112473779482869768) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249067233) (lf 9445723832432693313544) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597603) (lf 3391803) (lf 1153030364848504844) (lf 1597603)) (node (lf 2751766537) (lf 1026919680415924276) (lf 9445732868219250393148) (lf 2751766537)) (node (lf 12175328519692063703050) (lf 8486529186987256873000) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 110016824868412175078228012) (lf 1062927585371848718) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 927837190347636870) (lf 3309929) (lf 7305757407988951777294) (lf 927837190347636870)) (node (lf 368681) (lf 1026943869671735392) (lf 368681) (lf 368681)) (node (lf 102762974726248130400632852) (lf 8486367060699206123566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980582645) (lf 135804450734168) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393353) (lf 878288799225069596) (lf 846758100785922068) (lf 12416393353)) (node (lf 33539064422427) (lf 9297915703657241051164) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718556701) (lf 9371909869724328706120) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 8191047997842755108872) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10671595673) (lf 900812293779554344) (lf 9445795899922336022554) (lf 10671595673)) (node (lf 4228341807) (lf 8264898036627138740254) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 135798813687816) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 891790796242665484) (lf 3318163) (lf 3318163)))) (node (node (node (lf 90169886703749) (lf 3293509) (lf 129749620686860) (lf 90169886703749)) (node (lf 1417261) (lf 1116994971498381370) (lf 1062958370959196230) (lf 1417261)) (node (lf 1679437) (lf 7084387488397454164012) (lf 1679437) (lf 1679437)) (node (lf 13503584176538450182222) (lf 135800021139482) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7748434236364146507923) (lf 3506547) (lf 999877188910776334) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 1117019164512288870) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 9150593962542034059310) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 1112519964743286878) (lf 2089207) (lf 2089207))) (node (node (lf 8043618171440365453450) (lf 963856091493089308) (lf 9445732846229017837588) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 8412499009715336232988) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811278492) (lf 9372081013107238862932) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 69827243663455) (lf 74772696612872) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 2885984291) (lf 878297596391964716) (lf 8191345250811324891172) (lf 2885984291)) (node (lf 1581121) (lf 9298167906335885885470) (lf 1581121) (lf 1581121)) (node (lf 129757741858980) (lf 98417296834572) (lf 129757741858980) (lf 129757741858980)) (node (lf 3326223) (lf 81370839941132) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 8781316789903305113614) (lf 7305658333200028598407)) (node (lf 7315234829) (lf 1135012668542779456) (lf 1153051255569743960) (lf 7315234829)) (node (lf 7449731087) (lf 8412616112101741101100) (lf 7449731087) (lf 7449731087)) (node (lf 1958125) (lf 1112511164757819428) (lf 1958125) (lf 1958125))) (node (node (lf 117110136348821) (lf 3506557) (lf 1152999578523205646) (lf 117110136348821)) (node (lf 1515671) (lf 9297933715856727310360) (lf 1515671) (lf 1515671)) (node (lf 53332287332425) (lf 9150539925943575281722) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 1071931485486940168) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020038557708) (lf 878296495940796446) (lf 8117414153830718210074) (lf 10478164998020038557708)) (node (lf 95507501207548606221221916) (lf 8265042150715703230492) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202833862871) (lf 9298276029010826690656) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841377) (lf 8117459179931387346952) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88255274414894044026257412) (lf 1035935128222482476) (lf 108857557303338) (lf 88255274414894044026257412)) (node (lf 1459221260487163908) (lf 9150368779262130241576) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 66527500755045) (lf 12013338636) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326235) (lf 846766893925957644) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 990895278289027084) (lf 1204357)) (node (lf 6912598055) (lf 1035935128356700206) (lf 990895278289256508) (lf 6912598055)) (node (lf 57729259986953) (lf 9371846801737359360040) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 98415820488718) (lf 16040960235) (lf 16040960235))) (node (node (lf 221195) (lf 3293535) (lf 8707601871202370748430) (lf 221195)) (node (lf 130854635823270) (lf 1117009268907638868) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430150867) (lf 9298185928430976794668) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 1062952878165819452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 878307490654584856) (lf 738671709728833556) (lf 1253401)) (node (lf 8120639513) (lf 9150296715071022415900) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 9371954901322555981888) (lf 14832853147) (lf 14832853147)) (node (lf 68726792364093) (lf 8117233999950018412552) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10671579287) (lf 1135014319085289502) (lf 990876587396923418) (lf 10671579287)) (node (lf 139100905906333) (lf 9298185919634883772444) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585337444088905816) (lf 98415417835528) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 141304224751809) (lf 9445732839631948070920) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1409359877) (lf 3178813) (lf 129749620555788) (lf 1409359877)) (node (lf 89464347826474012186542088) (lf 1144021519816441908) (lf 990900775847395398) (lf 89464347826474012186542088)) (node (lf 1925325) (lf 9298275998224501112872) (lf 1925325) (lf 1925325)) (node (lf 15906726061) (lf 1152999578522771470) (lf 15906726061) (lf 15906726061))) (node (node (lf 122893) (lf 3260781) (lf 846754802251038734) (lf 122893)) (node (lf 434227) (lf 1117015865977405536) (lf 434227) (lf 434227)) (node (lf 120960574963860) (lf 8412616113201252728878) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980549861) (lf 135805524607064) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738724379) (lf 878296495806578716) (lf 8117459186528457113620) (lf 50031738724379)) (node (lf 105016045559963) (lf 7084324429206577840156) (lf 105016045559963) (lf 105016045559963)) (node (lf 105181121531399715726917660) (lf 9150620998433449492552) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139104664527069) (lf 9445426594857286320136) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15100797081) (lf 954870334661230632) (lf 1062939679261016100) (lf 15100797081)) (node (lf 8523341871) (lf 7895981169550786134046) (lf 8523341871) (lf 8523341871)) (node (lf 15772442787) (lf 1112518859460280328) (lf 15772442787) (lf 15772442787)) (node (lf 3260681) (lf 78072305008652) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 1153051255569743884) (lf 2617368583)) (node (lf 7315234859) (lf 1144021520219095098) (lf 120953259130968) (lf 7315234859)) (node (lf 7315628109) (lf 8264979109117012951084) (lf 7315628109) (lf 7315628109)) (node (lf 13503584176538181550126) (lf 135800021516314) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801155093) (lf 3408249) (lf 1152999578523074574) (lf 46732801155093)) (node (lf 134702859460773) (lf 1135043458626453624) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553853078) (lf 9298185929530488422446) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077785) (lf 639585914816921608) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537051025429) (lf 1026906486276390940) (lf 738675007189975066) (lf 33537051025429)) (node (lf 68723570860077) (lf 6862999529118679597084) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 9298167937122211463254) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358985967) (lf 1062924286098227208) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15235080355) (lf 878304193461829676) (lf 999889284209819684) (lf 15235080355)) (node (lf 17248559295) (lf 7084324435803647606824) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 7986298892) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 738675003700232204) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4899282953) (lf 3473751) (lf 6936669404126758780942) (lf 4899282953)) (node (lf 130304812884133) (lf 954873081494143048) (lf 9445732885811436437596) (lf 130304812884133)) (node (lf 1695887) (lf 7896161321232462676012) (lf 1695887) (lf 1695887)) (node (lf 111830139851395718072385586) (lf 12013207594) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 6051225691885624573972) (lf 7822230218758660702340)) (node (lf 1466519) (lf 9150485864056349065240) (lf 1466519) (lf 1466519)) (node (lf 66526426865689) (lf 9150548933142830039098) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114833147) (lf 6051171642093026263048) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914386186389) (lf 837756401438113822) (lf 8781496940485470027802) (lf 103914386186389)) (node (lf 106115557187757) (lf 9298059818845317169180) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699579551) (lf 9298276032309361573990) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023611969) (lf 8781541966586139164680) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229436579) (lf 1135014320024813612) (lf 6980042794) (lf 125906229436579)) (node (lf 12027736550504854519879) (lf 7896017203845363302440) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 66527500754985) (lf 129754385448972) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440927) (lf 999889283538255884) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1071960072789655564) (lf 1204359)) (node (lf 15503532199) (lf 1135014320159031342) (lf 1153024867290513468) (lf 15503532199)) (node (lf 13490512009) (lf 9150539916047970631720) (lf 13490512009) (lf 13490512009)) (node (lf 16846282987) (lf 135799216209934) (lf 16846282987) (lf 16846282987))) (node (node (lf 3020136461) (lf 3440993) (lf 891790796242894862) (lf 3020136461)) (node (lf 1071961176664227982) (lf 1008923973604081750) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 9372080991117006307372) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 108863664357446) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330573028832560988180) (lf 963877532842246168) (lf 81369766379540) (lf 10330573028832560988180)) (node (lf 16711622837) (lf 6420223628153316507676) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 9372081002112122585152) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768237) (lf 8781316786604770230280) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10671546511) (lf 878296496611885096) (lf 999883786651680794) (lf 10671546511)) (node (lf 9298023808194401632412) (lf 9371981903129110954012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843423) (lf 891811141637423112) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 8781713103371979554824) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 120953259130892) (lf 2483134469)) (node (lf 92919873962120) (lf 954865384912748602) (lf 1153030364848652358) (lf 92919873962120)) (node (lf 1925327) (lf 8412499018511429255212) (lf 1925327) (lf 1925327)) (node (lf 15906676909) (lf 846775146168942612) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 3211631) (lf 891790797451083790) (lf 1204243)) (node (lf 1532083) (lf 1144037463741677664) (lf 1532083) (lf 1532083)) (node (lf 134155184283796) (lf 9371846805035894243374) (lf 134155184283796) (lf 134155184283796)) (node (lf 16443547829) (lf 1112511168515915868) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590957989897477251082) (lf 837755301926486044) (lf 1062930883168370708) (lf 85232590957989897477251082)) (node (lf 9224227824150620029082) (lf 8412490002516081475612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733455517) (lf 8412724220483030745172) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131228) (lf 8117306057544056471560) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15101075613) (lf 1026913083346157608) (lf 8707709969688055742500) (lf 15101075613)) (node (lf 12953575583) (lf 9371720695450234617886) (lf 12953575583) (lf 12953575583)) (node (lf 59930430971941) (lf 1112519958971924488) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244301) (lf 693635708220506124) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 666610812995141646) (lf 9597689991)) (node (lf 33538124898317) (lf 963877535526600768) (lf 122052770775128) (lf 33538124898317)) (node (lf 1941709) (lf 9371783753541599313964) (lf 1941709) (lf 1941709)) (node (lf 16040943791) (lf 135800021647386) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840616371454885892) (lf 3506553) (lf 8781641049076476379150) (lf 83418980840616371454885892)) (node (lf 9002857885867424759972) (lf 1144052856904466556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 9371981913024715604014) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943288) (lf 74769609359368) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569883) (lf 1116978478823964700) (lf 8707601877799440515098) (lf 51131384569883)) (node (lf 68723839311925) (lf 8264979100320919928860) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 9371981935014948159574) (lf 53332690001951) (lf 53332690001951)) (node (lf 140203773386943) (lf 846751502642413576) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29140078370853) (lf 954870334929666092) (lf 9445795905419894161444) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 9150359772062875484200) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108203214782563847118798886) (lf 108863664209932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424537) (lf 84668301131788) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111943) (lf 3277145) (lf 8191048001141289992206) (lf 110512261111943)) (node (lf 15839232173) (lf 1026930679290298440) (lf 8781713149551467921500) (lf 15839232173)) (node (lf 16040845519) (lf 9298113870836938735660) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 12013338666) (lf 2007251) (lf 2007251))) (node (node (lf 2080579607) (lf 3211649) (lf 8117261028144852451348) (lf 2080579607)) (node (lf 1368215) (lf 9150539907251877609496) (lf 1368215) (lf 1368215)) (node (lf 66526426767385) (lf 9298167921729048674362) (lf 66526426767385) (lf 66526426767385)) (node (lf 17114816747) (lf 639585919782993928) (lf 17114816747) (lf 17114816747))) (node (node (lf 14832345237) (lf 900827138461597726) (lf 8191246166121964421146) (lf 14832345237)) (node (lf 103916399665309) (lf 9150539909450900865052) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918371161129118) (lf 135805524607027) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926620958785) (lf 74773770731528) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125906229469349) (lf 878300895061114926) (lf 1062970465587003434) (lf 125906229469349)) (node (lf 118210990497927) (lf 7822257249148155150376) (lf 118210990497927) (lf 118210990497927)) (node (lf 57731139051561) (lf 130853897093132) (lf 57731139051561) (lf 57731139051561)) (node (lf 3326245) (lf 1153011673150554124) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p35114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f12442c8e511094eb603384d4a75722dc9638536a75302740638748a74f026c02f80ac8b071b4c3678582a74b1b4c3678578a7470bd434985e6a743180c1f6539f8f5e213a3f5c8c50fd51d6e3ad857e8e471c8c3978696a73b1604445532587ae0f74182530185860b04018529da53a18b2409c89910254aa60cf81a3060922e622d803d2552028a2c0c899117115f62c0843d0af94aee21f84470af51996332865d08992b7608684d290471b3c1e388228ecb1b3c3b24ad9857a039c18e82e08677027415f833a94a7294c3bd8a4e94e72b6456e8a6f0eda29ca56ec7750ef62b72535c5c125752656535932526022ad24c8c2ef05d606b24bdc97b132a1dec4c8539b8b3a153a434c869085d4e662d2854e86770f1419d539793aa04d44b64971865e056c49f48f391e625c29cac09b26bd4e4e2568a8ca5c31b3497046ed8d9a1bb24bbc015003a0c8c190808891e725b412289769197232c47948b391ca22ca374c6cd0dd14c3e98782caa7230cac374538f8b5e4bb257fc029004e005400e844102122bfa19ac2b9026a0cd29c6c2b906694e2e1d383ad12ee20844cc538991ea23ca535d32514d51b9e36683290dcd4e1e2878189027921264728848a70b06f49c1c48f01154e0639e854ea6ff04f49bed29f0f754dee24b84d4a6f30fac9bbc7c5107621429bac015004a072c1c480f0a6e713f4485484390862114478481b91b6206a9b8c0d7059520b647a882ca6df086c14a936d85d608f29b4d36913f14dae04e838125e14da64ec877513e14d9e10f85e8a6cb027c09a8fbea6bf0ef49af531781a64c5c16553638d9a1b9a9b0c6b70c761cfa9afc21b05294ca6362830d26514d761e58667053f086c14f535b8d9a0ca4374532b8d6e4caa9acc32126670f041ef44bfa66612fa9abc44908720af435d831d05c21d0c073935581da152a9a9c6c50d3e4a5c3718871919621c299fc6bb05c54cce999933ea6a3059c897534f82ca3f829a6c77b14394d1e34d869f153120861e393468f671ecc41042cb856e0b2a9a5c6cf0dee1d82437c8eb10dd4d2615e838906321aec17048cb91ea2352400c8cb10014d1e04e9345857e1c0c1a1534384fe009c00a863f041609e29a0c6430e894cfe539877f15794cf642088d991b6236299dc09b266143de88990f702ba3f0299cc121266f1ec446f533581ae01cc78753338ee61dd453053318cce0a6298dc09d057e4c6a997c2bd06320b82996c64304fd4cae31d8740a6531b8c16493279032235a992d32515721dec53053258ef21dfc537532393ce1de44fa53098d6e18ec2e5868b0e7d44ae1e69308a1f343e40ae912aa6431aec3a1531f865e293a98ec5af0b951f7e46d87dea6370eec19d5309813a026c08893089153232c45453198d9a1ad418f86e6a62f047c98ac8190fb94c4e06b81e31e1d4c462d785e8a61f20fc40cc8eb1031208e38187648f6b1ed441182e6914f23d4453530d844e198c2f5530b8d1e0c123f0c6bf05c51ec63d887e0a61315dc0d65307857e1b3c381869685bf0af416f42e3857a0b8a982c027002a082c104839304fd2b6656a8ad90ee229aa981c6f306670ae419953018efa2b5297fc45b04c6183c31652fd91ea21c214dc6f70ec50a6614c82f905354bee0bf81caa5f3037497bc84d0faf23143eb52f5892e12ea3a4c51702950b7615e82dc8e8b1d2433d8744a5e30afc37e8340a5b71b4c084849709a5309636686b125b5271615f833a93771b3497849b59376271427889b48bab1b3461245b58da2088c2da85e68b9f173c33e85d4a5e7129c25590669817303c604877318154bc619486b30dd54bbe64184e519114bb635e85caa5d731843ba8c908f271e4c1e08764a5d30c9c12048afa59a16f4301c84f0c061ebe3d788aea5cf22d4425c8d310954b96190824125c70be41ef44cb8d96132a970c3250dd921ee42488e510f5101e1f08406a5bf1b3419486ec897f2b6455a877714d512de25b867f097d4b7633d868d0969090e10f85ea847f08fc1768242a5b70ca43754aff820e04142bd844900612bee57d8aff160a136c58352d981da12ea96bc32b0dd9309619586ea9847308c6128c2909b6307a611d2d71846137c60d52d789ca13c460c4afb95f22c0426f8afa95f313942788af8a5ab026c05752d38b3e1602968c6b10dc94b3e04d80ad015e0234045811107920c9c94a47ab87da212c3d588b50c55092604c8248900b238c40252cd88a616f401d83eca597114c2de862aa5931f04963c8c511114b1622985c3008e0fb2961c0b5207520363d7880ca583185c22652bf825203c295ec5c107da1ff642787af0ffa4aca95dc04707da07bc95cc84f256f22643fe480791ca201a95ac61505120922374c6af0dd14ace02382310b8207aa958c8eb1199214e4718852a55f008400c808ca55b183c31552ab882248fa954c7c30f5e22e431552a7900a238c3dd52a587920a5a951d03b01763e123c4c3cd0dee1e223e3c8e30f8d4a860938304a53f238c3f247e78fce23943e4529d917222643e147fb91a61fea94dc477015d4a6629486a50e35228645188a0a52f124c26347898d9e15cc3c48764a52b1b4410f8304a5270f1c381833ea523089c2f64d3b843e179a57ec4f109fa139457e8d3b251f042426941fb8b56177a0f9c1f303f600c236ec6c50db9) (ReplayFast.packedGroup 6 0x4fee015820881f74fec17040f581f6005c07a5477833202caa3ac51f0d2d51ce39b93ed8e4a4fcc9f68696a8e30664a0e543d82aa50f2a30c45128c151be4488566a8db11f496a546b895a0372a34c4ab07d5519e2079462a8cb194c45f88c1100e215c422800d07f5518e2e083eca8c312b41f5545f86361b04170545d878e1c0c3b4545b8b5e179aa2cc0ad00ce0c12a2bc40928ab125c2695453890215fa950c12f254150be285942ea8a3513c1f5544b8b82103ca25544f90a6211aa26c5c1083a0fb2a25c3ed0bb6211c42983faa893159ca23c89510b150d6a1a9440a8430114a1054458936033aa21c065011551060608159027950fe085810f006150f6060813ca877066c0a7833d10761a3433d943989761542a1bc4570e1e18c2a1ac7e5281d50ce00f808aa863073c12453d9a7b2211aa17c5870a6550b60328030a857115c387862ca8530254a13c60f10bd509600980aca83f507c1245423a7f20222a10c62b25ce503aa0fc80f10d150760b89328a8370a3c12454198a1621a2a0bc4a707d550560e9803091f720d447d541382c600f40515411885a14da94bc171252d1d6e28e875aa81f12b41f85403809a500aa06c8c70ca54f662868826a76f14349d5c0c102814e1e2ed83faa6ff0fec9bac65326a7231c42d5329818e052a96cc12927b14b4e28788e2a59f048c0958304a56b120c058484390861c6a94bc0c701e5050e005814295f300ac07849018c160a3432a48f588fa01ac05648eb857e4eaa2c1c4810b0523a602f92ce91cb05f49ba48e3807a4dfa46dc26d27d5234e350932891a31dac9b148cf89be4d4a457c41d115d1d6e23f875a8ebf11fc3af48cd812e4e1a462c6c125b122f623992d2914713f457c42478132091a126c099049907ee36481fa8bc31b242f045df8d92177a125c0990495211604c92b4898f1b2c26347558d964a5a370c6c50dc11b7e36286de8dc71b1437144c98d961322363c6c70ea91d4636387508ea71b1c3a94143812e050a09dc0970275050604b8140827f025c09f413d812e04f2164c2b705910b3615b82cc8153025405440a38126028a41dc2bf276d20d642288349007211440147f3908a1fca3f1c8450fc5209646d8824907320ec41c480f9076203a3ffc83b0ffd1fbe41d87ee8f9f20ec3e7449591ca125242fc8e510bd21e645188788fe3228c3f8489991d62332447c8eb11d120be475882e8feb23d43fa487f9132240243ec8c510fd1ea646987a890db234c43e485791a6215a431c8e310c5209e47188268f4f238c3d3486b91c622f2433c8e3111d19de468867690cb233c33b449590da1252431c86b092910be432842e90c3218c217485f90c210ba414c867085d209e42f842e85cf20a41734825904e0b9a3d6c82505cd00463d680108f531ea400847a78f4e0042a05c41d0b7a00ec3d5c4530f554e463669390a7471e8497053678da24d9a56ec49f15b90a6e367829aa61b1b4498653118da24c429acc79126b11e4e36787928e9302743a452d18d9a4b42121c6d10485053604e814c829302740a4414f813a053a0a8c09d02a14b3620e92cc88130f8420440ab813602aa059c09b01651d86367876086870afc1a14341857e0d023b4c6cf0ed11d8e3678762829702740a544a387c6128a375c6cd0dd51b9636686e48ecf1b3c3b340cf8586033a170c2bd05c117a636885e8a5231b4494845ed8da217b22f2c6d10bc934ee3688d3a8bcf1b442f345eb8da217aa202c3e1080916e61f285b883b30b040ec40ad813602b294dc09b25354a3e369928e89a31b4c26844d98da61362269c6d309a5135e36984d6815f120c05746898d124e8aa04c477274d4d6e3ca935aa7170eac9c554078caa15a4461c8c3112b231444a537f81260554060937f0145501636c8606a8070c1409582d301e14fce28a93f2a803131421783f910c2239442a53ff886210f42a548c79132231a45cc0930c1e098c45c53fd8e9a19529fdc04d04114fe6030806306094fde3058654a56311fc288859d0af544362de901a8f7320ec3dc4091807a00fc886408f811e004c048420f85ce19dc9588824840f083c00c8206815f026c0348291015d4fd618c832301e14fce2898696a7e320343f6482b85ce211441553eb84de4faa9f7c0bb1ec51ef647287bca7db0f8c22651eb84de09548f553eb84ae4002949c2bf25254fa65318a750ee629b2444c889118a21329f3c0bb1e154f969f2903d02be3f8a9f2c15b02ce46529f1c7010ec94f8638b862ca7bf02ec82653dd986e30ac3b98c38a7b7017c9ecc04901114eae9db854e867f0afc1e2833e884710ac21484230e2e4eaa96bc6cd25ad4f5e15f833ea7ab1c4438b90e0867b0afc19e53bf8d2e4efc1f2844c89ab1b4c1f184d4a7a70f441b853d18a324f3e36984d4902b20ec40a53cd838e071419183dea7574eac31648cd919a19da9e5c02104111fe645187f8a7934a7c41b53c7804611329e2c21b052d4f0e2bc93c18da6044426a47d591a61f529d6c8d9113d1f963f288e3108d21d646d88748b07026c2c1857b015a125c9d6539b8a224e6a9bdc6d326f54efe30f861d0d2d02c604d80b0a77b163429853bb82fe152a9dcc45d0b4a12423adc5a10eb51d7e3af857ea76f1bf419e53b587ca1a5a9d9c5890a6d4ec640288b0a75f04a404547c59076)) (q (ReplayFast.packedGroup 6 0x2ccc1a38b36806b024401a8ee08697311c1a583511891482eac2920b04ea47a2ac2c26304be48c29bec0c1007a05049be80a2989b0af4ac29587189a0d645994c47966a311c1ae8c4eab0f56141a983511689561615f82bd18ba311c1b58b34aaf30afc15e957895ef2c0457b558383020e7aac0d58118ca31341a38c5cab0356046278353189156061a6835f188d12be2af84ae960b03b4582557fa18a06248c0463187ea48ea314c629084e18c2abec1812af71cd42a6557983020f6c39a839c960309bc58051bf895645427fcd3770145014e02980591dc534a642583ec960f04340184b058d820b8a580c26b04ce46fa57bcfef203a09947fd4af39ff2170c8274af196022bc45828af309ca2bda582c4ed09ce34c2578cb011a522bc427e8d2c96032c1cabc8b0109f22c12abcc4ff09f63552583c4e309d213ac5835577a7122272abac05908d202a27f7c26f04d209b47f754d78d42535aab9c82d11cd55c602680f0aadf03140784afb95f6228cab5d56b09ce13846a1556b9a7a13cc6aa48a389ee228c2768d38aacf4b2429954278132509a2a9c05907f515362a684350aa5551e0a7883b02954a7623b8490a3af1d342b451d190ce211a8e3c45b253a028a738cff91ce2559a8dec1750e914576262911780b20fe2738ce712ad64252738cff908aa39c488b803d237a524ca0484772aa6475c0c3915d0a1e50f43f4929f1096220caa393b9238e4742ab6c45f092155ae05b8ff8aad314740ce857aa38f558c8e355658e2e14e2a20c50d2881558e254942eaabf222429c488d883e124241cc8391119555e1ed81caaaab1fbc4464f4388da159a738cff92abe3fe4738817122ba05fc8e8850d237a02ec7a180490252524c02f91d70116471c2c39562aaa30cbc434880f049539ce3dd80a29ce35554738955f08ee4e9cab34e71a2ba39cc738955723a2143405b909508ee5544aab91d10b0a06dc8e395652acf02ec7a15565a37a012402f808b2ac711642058041094e55861f588890a65555eaab955f816e4252aabc5a51ce639c423b955181763d0c094805f27b6072c96a821b06424aa28ded1bd1e8602ec7fc51bd9ff2555c05b909508ee4e9c0cc915d02b655448de5557aaae3fe2aaec4772ab70664056555985da04c2aabd11702aa4574aaac0bb016e3d0c84a9553833250229ccc4610e7a4e62aa8c1531ce639c405d80b702ba3d0c84a91d10b4a04a402f93db08ee4b540e5821b07b24aa2a1dd43b0295553e096954d85a203c2aa5c60f0499552601d841b28d1551e20583eb0956471aaa2d3190409550e34e86dcaa83198ca9fc2270bcd1e4e37b856f0f2554f628e814caa7700c49808221060954e607f8120aa6f1be437d844c8c7b18f42e543b7876e1d4aa9ac5ef03f554ce009802104190a4e14981a3016154c6144824aaa5f1a84371552d8dea4e32a95c3bb27ad51b6035946caa531bc43a955278f0e0f2c333829aa66f1a7c27b811f266e1b82a92c7712a470eb41e955218cf619fc2b784d305f61d92a8fc6610ecd54763328762aa37137c3aa55198cf21a1c25d4ad9872a2b62a8bc4f10dc134d635d8ad89a67035c08f4c15828e0cfa609cd33182a304c2f78c109a6734d42fe85f71a6534d669b85f31a694cf63bd83130dc24cf41e955158dee1d929d9c50b2765544e288847f089954463d7885aaa1f0f343b4550d8a96154c284870b2a17209ca84c8b10c594aee21f92bb0af20f343b1550790022072a64d4c9265120ee1e2883aaa0b05d428b854aaa07111c2a5550182ba53fe2868532a9fb10bc9638530a9f705c40ce9328a9f30fe4a6184e701b953de24081a501595316a17850b298953d63488620a9e70a140584035806a00dc7e247ff8ffe22eaa78c1cf03d553be286885ea8a70694a2954ed8b36153a95ec04725794ae695c83eca9d711e420342018d7e0802a74d40d1051536614494d8a9cf1bf49eb54c184d253023fec0470ff9530630594e32981536604b860f10d21fbc40794d8a9cb4ae40f554b984ae52e2a3ec46728f906ae0d580aca9b3536409e54e38b0220a2a70c0470b860fc2a6fc60f104d537642b88608403080416f54db8c1e095c12448e988fa019447454d9801e0922a6bc30d0dbd1ff63fe9466a9ab16f43d554d388a60faaa68c8671105533e2a7854b0d721be434b54cd8e06532e1e38762a9930f140a75461808a5182a63c87d10b15316963842ea98713bc26d83f8a983170ca5154bf8f8a028aa5ec11109ad52ee1f5887b0a0552e630792caa96f11ac41348e9880a23a420354b5863a0b82a45d48b01450a461488293060952ce2589488a963127c9e754af82f2031c0a754ad889a053c382833ca95714442a454a981921334251538783ee00c2439c615049121be24180ac898f119c9c344af8926131c257886f10e5529e1e3870306795296010820aa947182c31554a188c21cdc2598550a93f1624298549d8fae1f02a4dc73709755266262948c9a57176c6955497864208f2475c8eb029d525607886c101e5524e0d28481274d524624180af25524e9aa47c5a70a9d523623385db07ed522e9bb83eca913186c30c8696a90f1b0416f548590ae221aa41c7af0c0d520626283f8a83718540e7941aa8ff4fcc34b861b089951f630a885ea8f717ec59654798d22134aa25c4672895) (q (ReplayFast.packedGroup 6 0x478a57fc6f50ac21b1a4d7c6b5063e1baa4d3c31f0d6a0b7a48cc54301e5244e1ca839312690dfe1c8837f13a9028699189f080ef026c03b80b72142244c12a80a0922700f401f906505aa423a050c0b715fe22e400a801d0116115404480770142028c3df884b0816112c21c809b083e434485f946707da423c2dd85bd03f2434c49a83950c8901de04d8077121302dc858407784d602dc9a388b901364284197807727162754410931b26d60cec4fc89d913ea1dc486b85a9039101de00a801d0136022477f890900e601dc48c891326360cec24781c89213269c484931b067601d40e4848f135d4e2e0fc8278a68f027404d8a99816e41ea535c6c101de4cba050c09d0142458c54c918902c643f40b3916d05aa455c0e7934708b2026c83d88b9058a005400e80b51e56022c2058a6b2319028654c88b9058a005400e815b02ba4e2c90b91f305aa47140e7825b2c2e0284045840b14d6495a54cc1531172575c54c81530b4a239645c8319089210e42a788e5038a0efcb0cc79b07bd4e061ba931a95334e0436081531172112421c809d01362a64b0c9349265e153c1c28375037209544ea896d016e04d483d561982a6575e2d281caa703054c56a4a99813a447c0aa9162951b2a6455c852f15194d1e12d825f22ae0b548b648b9917204a4b0e88b902522bfe04d961a95ab112421c958a91e70f0c4e248b9813a2bfc45c88f301362b548328155270206dc04d8ad520ca23cc0aa8117058a00f406080db0faa221c3eb87c10fa64a7c85088b927024d1c2d4859f0382433486b90cf0a1a11649db94132766575c196824f0e160e7c8585393891e02329c5c15502ba44e29a3c449087216942a79349038d34d61438938917322e45304aff813641ec56ac0b711e5298604e8ad491730e441c381bd002a22e453082b113cd24b613791f891e734d404e8fdf1f920c742248439002a1104496815302b240c42d2854f26d64d241c987350dd240ec25f952711e62bfc0988491010e5892479c09d1fbe026c7d89005206654540c483cd11e524b604e8fdf01363ec49a3938b0b3e06dc819818912594e2e9a3938192a6005445c53479a6a06040de90311f92005445c84b7272534d604e8fdf200a3f2418e82e1202a19ec1978157068224fc56ac1bd1a6a061254ac181270129be1318a5b88b6028a45cc8b901ce34d425b88b901ce0c740dd81af1a6a02740c28395072229bc1a2962b0dd6296c9a38a950a522b52537c3450d321ad4b158a5b94b627d41588a6e94b714a452d8a9527164cf269ac0e7089210e418e818105c234d43608548a67f05647ef48b9ac4610e404e80270882026c18e84912c42021cb1284b72c562a6435d933f05c20e4c10485bb261218ec2e586710f0e16bc14c88b920723f247ef81592c3122e604d80b720ca4284869816311712a66b16852b0a5a2a62b16c94b0a52258ab15c09b2c5340c4b13c0b7219958962248439004e0c742a5854f0d822c1425d82e10d220e4ca758208ac47026c094961b2c3b026cb0e56218136587eb0d961d9dca02e47d8561b817602dc77f49838aba15844c156199272256c3268966ac2f026c7bd9031016a4332b0ac3e107c65642b09c6b30ba958463ae81a70afd230e32b88c30ac9583e11e808e919b4b5c96f808e8fcf062446687e72ae95836286832f2bae4fc4a98560b85fe0a5ab04d2df25ae02223c0c3d10e261e02b03c1cf1089581639d8696ac07144423995fc8187030c07f813cac0301ac01855ff8a9e152c226873b0e5212c49da55fd8b3215fa335c4450cd50dc61e88370aa631854a9855fb830e02c2afcc47d00d623d420281870982159aafbc59f092157d63cd81caabe70c7416e55f180ca0232af7c059098d57b613880a2abd7031ca0e851f0e9256dea4a84b501e54f2e00993caa6eb119c9ba95b6abd31d342c58d70abcf1d346b848c98ca6203e40788c8abcb11c420f95e380ca101aaf0c4712771577e2d785e4abbb045c2c281c8abb7017c94d43718e260dc2aecc80d0499575e197815f0281032e06581970295575616a8204aba705f41ed83a28c9f185432755d18b92171c34b5407815a4b540c38285280d573e2388420ab9b1c5c30591c6ab970ae41d8882aab930c740768130ab8f013416a820b2b8b00ac16081d3280517862d585e0ab87106ca0b55c188be1cf42d281810c8a153c2e485c727e556fe307940aab7b025c3078261065e10bc41487eb101a0504007954aab77115402083eaab73118422386350aa156de02a83faab6b166424855b387d656c64448530ab5f0ef414b55ad909e160431355ab892e56a608884d2ab4f066447a55a5886a1242ab3d5670145568e0d288f4ab43212c1f44d33861634caacfc1030ea9567618686e08c9f1d343274d0f865e313a686cd0d09ea13bc6894d0989e23422686cd0d09f2343aacdc6d90832349aaccc45d0a95565e23383f8ab2b16ac107559380d611f4202559182124f3aac7c14f02960f1419e558d8056082aa52d4a50111562e2d2854aa22f11a488b5589898a1034690558788ee02b2ac2c5c1227953ae39e873b0b9542560c180f49893150c35c873e988f15cc1e68766966f2cdc84a85bd212d2cde2e085c321d52cce9e794eb09a50d9e362831701fe20921b0c4d315f50d461b0836706aa3382048cc470696) (ReplayFast.packedGroup 6 0x5762aeac51702ea153aaabc3bd053952762858566a87b219c2b453a980ca4eba95ec58923ad42f602690bca52f12949135233894e1034add522f8d7e172a913c04902524a5a6fec0b71bf9487e238841f277148562d78d3aa38314448bcc59d0a9544ce02695d4a17b0b5456392cf2ae140860bc93a881b7527406d433782e60cdc0cd81489ed7067428e817302953a762ed86529d37408422a80412466555c7b58e9d1d36589485e805f2812576ca7b9553030e48bc8bc850f244e102c20f921f242a13142329235226604a49ed821b255208ec8e0946704ce211c95e8853001a0fe291ad43d09561fa442595baa44f555c7b59625217a017ca7b922f2aa645e42879409030e11dc8108455008248cc9d793b92266489c2568163287a50d494f85bd110648d4299845f0b0a4a729d7c049275d58be25594e0ac57502495295daac4b02dc810562386564d8ab10c5db274157de2388404ab3b11e4226555781764082a7dc7fb10115396253942ea9af03840185481889a4ed61f193b48dcb1acc37254158a16119441353978ae61d929cac51d29f54e2ea7283eca6df1424430536b892e13429b4c1b701154c9e28594b69a6b11ccafb4aff88ee02c23a9c3b30dea0ccc47d875294e729cc99394d69597031c0a44ac787c201b4a0a4ac388ca5202557c16302c23d82532c76710460f041cf4a618de61c6a4c5c6a31315292636080ed2969039e0738a60945f112422081b50afd284e34e85fd137f0c5436f498b8c4a1bcc1ab871892af02741bd92f091e70ecc57f48e580ea048208fc101023d0a06321828086fb1a9c16543738cf61baa054c0a90ce60dcc69a8ac286e723cc054844b0872026c1b98ac70c8a2394524837d14ca19bc339829914260aa44df935906424e2c56583df145e1db41df83531316029c85e437d8cde0df2472d31b11ca29941558a1286e702a4321837291e702a41b99369158609dc04d88f314ca0aac1598a1326de26fa479c643158e4dac1a2862306ee0e2c1c28a4912ae28bc337830d0d36026c14c8a1311e61db43bc8acb155e4e061e0859f0ecd23ce1d786f30e3223b4473881b105a0b2c19980d1050e23ca9b5c66d06fa0f6c5325369815234d43d0866d06fa299269ad2df137e4b841598a6494e71a841644a53863227ae35d82de92f71e5c19286e892cf1b648274963813a026c8368155210524fe0c0961692331a84ace49138d5e1b92479c09d0136421c7de815520e1239604e88f291a31bcc9c648b987961d9a1bfc6f10d8d02a60548a6527462b0c1b9827f04fa0f6c1bf489b873a20fe1e18342815302a41bec09b05560a6450940a98ce20dcc13f827d068a076c1be8ac306fe299418982ab0566284c4df933b03f22b2c51783ad0eea1a8405482c886ff076c1a284490872009c00a809b07160e141c6837712ae28bc1058ac714921a9c186935f0de60b245098817075e20b49c68333026a0a1c4c581b9155e153c3bc852d21c10df6013801526324b7c105437393d60dcc53282a5055e284c9ca89be86e70ac44f5436f8082535216bd3890ea5092e1d680a9903220fc1e94077813a026c1628077200a3ec47ef82d70152054c1be832f050e091c41b836f06e60f3c1e8870b2076092c4d787a510424cec500424b80ee0df416b82c50152054c802809d1fbe0cbc04d8fb1050e091c41b836f07a2555a123c805253e092c123842d001e05021bec2d7015201dc80a8391070e27641bf83a702a6244c4fa933d135e27c2054c0a905ae24d403b900501363ec404e8fdf1136258c45c9015070a250c1be893f074e4cf44d7895e917302741a2832f127e27141e18d34913702a416b809d00ee3f7c802936b122624fc19790148153027403b8fdf0152226c45c8389269240540af88e5206122e644d88b90395226e054889b11a202a404e80771fbe22e400a802502ae057c7e48919206123469b582d7013a01dc7ef90150726275409a896d0f12555c3b5931926d1226e054809d00ee3f7c45c8015004a0e249a4901501e6057c2a190308153027403b8fdf11a202a40af8966815301dc80a88d105ae02747ef80a927020e140dc9396815301dcb10876b2632234404e8fdf14e62084b118a53026a25ec3a58585013a3f7c04d8fb1200a00742208187188e15cc895866120661024236850f0ad2408c44d80590f9e0a1c05456238ed64c64539933b00ee026c7d89005050e2812b10c8d100ee555e2d4903aa69b223c46b48d1813a01dc7ef84490872153c818815902be2a347e490150d820b4403b82d711722344aab903a91a32344050899485af01dc80282d704ae40da4b3c5a520610b5eb118077200a09447f982cf05ae1bac03b900501363ec414396232c423f2404e8fdf269a4d241ca87330e7a40ec81881591286257c49c87752676259a9a6c077200a09447f9809b1f620a1cb119621049e112c21c86452646171c81a96252c560e1c9a6962d8ce640eab15c95f127224c4aa0895b8bee256ab12c077200a09447f9824f0896588cb108fc9013a3f7c6f282bd02b25704818562380ee40141299014ac4301dc802825104a63fcc16a9014ac3b096c13191c8a67b1a6c99e534d94e64cec502934d143102861c283890141585e39a854eabaf1bd436353478d824bd2496c25512594c8e18d86bf03fe0b8a8f1c25504d6)))) (q (q (ReplayFast.packedGroup 6 0x10347bc52ab88364aaa9bbc45528264ddca075767aece10642079236aecf495c2069242aecb5d94bb38419081e3db2bb3d7651efe10347b95765883a106c208923aab6356c4a70576388da209abb0c0210032022abafc6bf296910be217975da58e14e29ecd3d928c136b66d78dad06095d6e27b86e2ad6b5ad41f657598b4a11742a757578db2162c6b1575582c2488a9a8d35122895d4e2e185bd1ce15d462d2845d2e9f05fc2a7574d8c16189aba5c2d106095d26015801901f15d1e2168530accf010422a9666ae8b098c13a909cae87170cb5a92c4ae830584051541d839625ec2a654038a2e032c0bf804d013a145ca0e80c728055bde2de96f6ae7f1c2c8e341078396041c0e3573d8c16502ab9dc4c529395ce6a3a8150ae6f10c42bd57358082115491981671ff14bee09492faae674a84a1155cd82ce5732123c32f02b6091c73957319ef610347b7572f9f0a129c7c7572d808215242a784a502a64de2b95c51702f6153ab94c4191f055c9e78f84ad1f195a1e16a9686ad1b05e4b4654ab88ba1664a5555c782fa571ab92c1552e0a39cab91d2a72a955c861978246a923017cb279490a393499c2e091c8aaf7060cabd571f8c164b2ab1cc455008216f4b1c568582ea5a12ab2c4ad0a165592b8ec17f0a995c6e0b1870f238d5c662329656ae2f0f940ea8030ae2b0af407b5713844e17aaabbc6c72aee1642b88c1810a995c3e8a88155234d5c3618c8304ae17099c12a91b6a86b1434a1a570980d611f42039707a8da089c952570588d6595aa34c04528d15c0e08d970182b20372b7fc0c909695bf62ce85110ebd5bee1979530aaab5bccaaa9440a73b4e7431456f9a8c22224b7956f78c1e1eaab7ac0ad003e03c418c81c2ade7143425681590a655bc636986cf0af95bbe13687170c515bb61448615039e507ab75c61529d1596e2e082512cb55ba642f88bea9bf0264a6f45378e2e057c29b475582021d52b73c78b05355b962628a8aadc7292417086bb0a995b8656e8408ac9f012c097964eadbf086c11e56dd877a0f7ab6dd2e70c5d5b6602a8ac2adaf182c99356d5805655c2b69c60b08ce209ab68c60b08ce217aae1c4512b855b3e1e08766ad9b1c141a056cb830e15a2b64d2e72d8f183c12b862ca96f0264a5b54ed8a2253b2b62c04529a95b0e305862cad8316ec1f456bf81f200ac10656bd91522372a06c46728195aee4069430ad735a4442742d38b865a42096c12d05a550362ed940c87230e44105540d8b7a182c22983ed0f564e8442782a128195abe30596aead6f12d407b560b85f6582ab5ac84f0b0218a29c5c5c327155ace15793a0ad631a442e556af808e170c13487aaad5b0af4160820aad57182431656a98bb659f2a31c04728c55a9e15e82c10d021a4c2e5820aad4b08ec11c8304ad4712cc34b417782ee053ab50c00d15855a7e083830485a70b4cab8569d878a0e72b4dc853098d5a660c1854aad2f1d2c9fb54318c1e0974a1853b18b7a183c12b93b1000e1eaaadec60b0f55536e286815f2b794ec6a5c93b129b55a561e18296acfb1854b3e568b809608ecb45569385aa4252b36c47d2cd95a462c092aca7c309b49f052ad84ae4ab2b47c2890ca9542e305950aad1309a430796892d055a3628b8550ad170b4c1025689a76250c2b43c0c702ee55c2b42c5170299595e04b9656ad07170c134862aad03533c22652a591ea4a94a36567f850a51b2b3ec2890ca559ee39d93f2a95f145ca5756798136017c0259300acef017c0358420a70f080c9c353fb802e4feab3ac2bd05820832b39c2d3040d59be22a804102ba59bcb38d2c9014506ae03381aaacdf14340ae8536acdb1b44369806b081159ae0cc814cab731184adc8644acd3056c0b08f0caccf05842559379a6f2028ab12c4550082056c197962501455996286850b1e5d598ea3087e5288159868f984ab2241597e09493daacbb51849bb9412acb7073c9c556598da21022439c1cf10e551fe230947eacaf143c41354b78a161854a5b565580aa58c2b29c2c3057e053ab28c5db0e9a13146af474982ea06643a4801f0159593e11d8088ac9b0a14aed564b818e05dc02682d501f151d62909474ac93017c9d75647886a59162238644a807066c5639402ac871b64283564189020694058563f886210fc322563d8d7e0b7ab1dc67b0d161742a2cd2a928b10aee3698111060907b615d82b703d94ae6230873d03024e6a0f6d2b903d94ff623593fcac73103c1f643518bb60d42b06c2d5040d4e2e023938aabd705c4af5424b8ede092aae6c2752b9950d60229434a843115ca10458391ea160a532d34b14c9193e129960c86a311ac327434b86a20d2a9bec15526f94cde18b9336a8fb0264a3e544b808e512ab17c4532c5d539622894e494e70c3453955fd8a2257f2546c153151958462d09610a2bb11a48ae55c38076570aadfc2572b7d228e08b88a2aa9f0124aa755178d3e545aa33c04728cd513601c944ca81f0114a0748d3856e234a2a9c4690aa5575e1d995d6aafb169cabe54e188a65382a97c30d2a5d54b61d9952c8527120c149541388b2504a3adc19d0eb54ede0ac93b694d70e1c5354a538712294a582c31d16092b6635d8ad8ac6f04249bd4add8da62b72b1ac6b10dcd03ee07d8206ac670f842265631881e131ab12c7c30c2a) (ReplayFast.packedGroup 6 0x606433892df15e21014986845f08ba554ca04805f030e022c02585cf04fa601c8da91c9192546d6b0e82672369324e6419809192618c463751c9aea64722c0cd81509164f140475817895a44f2c0ac3bd07920722c09c691251d60461e4829c9a2b49f48aa9053250e5eec9354d0d87920aea685c76d0ee63452684cd0d1a12342ac07d25d095a450aa3cc3212db9101620295e50cc60a62202d5e5083e10c40328405292650240cf9478af3b0104bce4af3b0162bcabced79d0145603613380b7212d601e2e7844f300e602cc04980d04d241048158fe71fa2103cb31580d9fae3f04a1a8ff4b01716f42e08ffab013324c63785f51929601e227904f207e3f947e797532869389671280b71bdd601602495eab007114420685872df15506ac9806b08ee101c47a929b022251e6a3c95408cd3145c0bc854a8bcf19a411385e6a3a313142c3923323a252720bbc52102ed523e398948eab3b147404e83e12b3948560328407242a0232b4cc5992d316006034969501614f86305845727c156d623995b4afff102c9dc57cd833a46f2bbac6b30dd552be47a929d0ae2564a26ac5990a2206ac04d95db0cce197c2bc84d52a250e060c180c7070252bab76c2512dd9512623684c52892445aa83c2cb02d61fc440f4e538f424d8a5adc2c92a0e08da166c30b01ae0b32092c4b7018e04b404e8b592faa4b7402593f916b603b409283052d4a074c10580310d7a4ed25adc4b7018e4b74a4a9687096a1264be64b598cf25dd25abc15d1ca50d2e0ad816120b50246048834b16b62d5c1a48b5896b70d6c1a78b5aaab316242c59030a253013416a820ca02f02dc05d8ef49fb7405c7e281591fb52fa68948bdb054a2fa2894c2a9055e30f20a2c6190b71042e17f955881cb042c0a280e52889242690b9129243a117c94e8908a253486c2de826f26ee44a405d80b71ebe592485857fda5aa0f2405643338dea0cca24fc49f021a033abfdc6b326c55fe602f82f505e659e414b843b25a95fde0be80f0afeb01ac23e8406afe70afc161819902e20522bf8c6810d2a0af416184b501f14afe02492beafc7147415f82c32fc55fbe25d8548afdb1cf4b8852b3801a4acabf5c2312cb55f8613b97e0afd3095473f560181360b0416183e12c01594e0ba96528c2f185c2309512982308c460857e782525c52bf2c2512f415f8e0ce8150afc30afc15e873d03020e82bdcc2bf05865ee240ec8a910395f7e6fb82551d055f76353824b84960b22743ce8705120a3470b57db846239fabecc2c105865f5e040807b00613a1e71982871d0d1fee2e5820c83cf1fec0f341ef839e010c0f7542d85820b0c1f0942cafab1a0434a84b482f705ecb29c5172ca55da612f9768afa74b3481f579baf363fda3c2c6d90f0905de063833902ed5f4626994f58d1a53d22f3c5b30bcd5f3ebb5971f00025a6c45842438486577c2da820895f32be489957cd867a053ab71c31d2dc55e76bce87beae571184b9557cb818e05dabe2d7c520755f26a5f88baaf8f09cc9bb57c5adb24132be1c6d9098a3552be0d4892eed5efe3d78604af7b13943024b9f8e9a2e7abddc16328264b24ab157b9833202b421e8150af6f119c3a6858b098a15aaaf6c03f2bd94fc69f893aaabcf033c34885e4a9331b64af342498c2a1f0c3dd880d10a60922464c413293121ce30a88c910e50926124800d098d5ed62df9798af67274c0f189ecaf631a343a04c4b98962f6c0f18c888213042426b41ef858e07babd7c25d29e15eb645f88c11092215c1f68001098d5eae7258e4906095ea62e09278835712040d557a78c1e403abd2d7a52052106481157a5881e103481a4dcd84ba1eaa6e5cdcd1b960c12bd1d033208e1b6482657a19bb23754182579fa006096480956218b8258820ecc68503b15e7642583f0af371d347ff579999262f742fb8c94af2f05548b7576f83325dba87cd0f902b6059c87f579582a2052c0b9833cae571cf4b95524fa4ce103492756058ae2134a394c7292c094c2e341930aaf2705440c257918962032407956bf85aa5afa9ddc461277559a6b348f2702aa3c4ab5fc04d2d7d04ee09d813f001e10b4126540382fe500abc7d2ed0d2212eabc6c4ab094e451abc5d2ef1929590e2c69642af132c945be85f716fd5e1e25684ab24b15afe1f683eb0b761294b5f5785891e2beabc1c50d0a715776a30884d258e1f5c256966301825bcc0c395dd01b957de032841f2bed422ea9d822506094226845825f04e24222b19c065083e4ebaae7d5cf2c661082215c42908560504007824ca2f314440bf9178af031154020967182ce59c4bbfc71327655df62628d598b161d346ac577b818e05c4078508ba116096c84e4381870203e2bbcc12528455dde39e84610c895dd634384b4a3af11bc287818923ad56e639e95b8ae2b0b0cb8a5773857a0b0410255f1883e57c2bb8c60f1eb15d3611994f0a0431c2cba646e98dd24d8c359855090774084a57883b2d195c3615e970caedf05cc0e1576d8c421132bb5c60b29a95da6a5b81671ce55cc68a68155233d56f6ba995bca46f5cc420d8411246d5a4e9679692a7532124a34523faed2102cbb58419081e450c9d4923eaed75da4205926b22aa10349d7806524a55da6bb48419083a3e12bb4cf9d083649aa8eec5c30b7a4772955d2ab1f0a)) (q (ReplayFast.packedGroup 6 0x264a0f48c388d6230a85ac2772b81407622394cea0331854a6e96549ecf1bfc2264415882a5b6274bce97217202dc80e4e979d2e489490e9231083240647b380bb20394066aa99409292645d40c382492cc644c4b199213203a3a6623291d09d2f11dc90e8e991d2e4ee43a4840b22ea40647b39409292640740c3824927b6143c896501980e211dc9dc845d01361084b3b88f528da568c0cf90b5203144b691a9130a16b0f8432f8663089a102428984d2a03351b41f0809b254a089c20484d30d1a1a44289976c9a57104c69547e7851e1f9a7b1c483015e0a4ca2c4e9390ce57e2748c60b29c6528a124d6a7216a5c2c7b19409030e017c91484771d22102c2488585049248842289553275e45c4aaa912c9d233a44b858f629d235a9c85a95db28120f240c38249244211447498e912aa6067c8b892192cc644b4b19965f20324844b528041246605748dd885104ce52fa0f5c26903d548b611884512cb548ae2ed828926e948a680c80bb1ec64714aed9626a3cf211c42996308493479c80c8455245648b49f7912d2e163d8c80c803d2cc245c40aa921f2422169422e80b704aa0a2485a80a3253a102c1249228a4574fbc8969019007a11d433793b9245648a420582552ded5c2e05d9018a7df3a4c74890192d4e42d49f793db88ee169409493a72bb64f6c97d819f03460c84b5296dead4f02dc80c5661a03259847b19689016a42d2b44c4770e915986aa990192c4f02dc85a542588ee0664a1295ea8ae315c4a2a55dd8e1e1c5c74d55b1808a5772a19c017286555fe137970aa9830af418d92a8a6d31c3cb37530ba812017c9b452af8dfa0d0a927c12902fa070a8e2c48d00c146d698c80f0a26b059caf64ff984d65cd2726d63904de3fe2720d3b1200d351eaf78c1da6a61a52580c5bd1f9d242610d945905291cfe9d890028d2b176c30584670ca5113e286858703125122202c18702a60712030c40508be1174219844f0872122c0308129024e04bc4848d4704365f6439f869528124aa4c0498068d2b58a425b8c1d16021a546f28fc92d4a12b41de82b11a0d1a56137869496035e941378b00983b58a4c0396a5077a0f240e38153183a3426bd280b7217e103c8684c1d850a342481b90350b7a3072684d65d30411cfe6a3806100f6117409484b7024e122c202843508621cfc1e483cb2ffa15fc26b8c1109c64b7c338829898233044c0d473f9a8e086c39f8671052d1cfe03081291a8e10e421997d904364a84245845d096e1b3436984e30d0e19e4093812f261601ec484845f0e7e39346848e41052a554ca0480cf068606bc0da81f3073d34261a283d12dba3422726c4ab1c9939062558e409a8f1014484804b08ba018409484b7025e049c245845f086a113c9578d47011a017c14c8671119a44d48da83bd07921d7c26b84e318460acc684513580965a9c89a96dd238a4fe4c038eb704da3a328e2c3c907865e4c0e3513580be012c8da83bd226946d6031805f052944d614283c9038e054c1c885bb183b307481b97a5206a349e9d89004983b1a54020826f01461f0c3df858110964ab460e911e87230e441044c1d80824ddcbb383ec89df13bc26e84f51aa92c0691e840f24cd24264849493303e018409381290916101422f845d086a10c49868b01183a4b5c2ea878d0cfe56442bc4c1d8b9e4c3425b94c09603173c25b8d2718222c049e7867f0baa46d4ba98c1d182644d473851b59a92349427c8d3ea26b49e48a8924f04ce5972693c4b71a4d34f633383cb0ec52c0621a84310af2138c3c692d692132424030840508ba04a425b848b08be2c04693d81b0b9e2bccbd28d24983b10649274b0192120184094845f08ba113c1428b0109565e3425391132d125982580c45f080a2424030812709ae117409484b70916138c96b89af0ce21e543d08c1d1601348620684192afe492a5adc30916b5307622f829904fa50240d783a296030a0c5808c1d18f1138ec0c84e31a4213e469e44e389c613946934d47802e007c0464c1d98ee138c6344c11816e4bca484d81f00c204bc094848b080a117c22e844f08625f1c60895b126324e449b196270cf6554ca04805f2ffa06bc0da827d236a0d0c1d095811211304622e84b70916117c2278671261a173c8e48c111a8e3f2481a84ad183930468e292572ece30426a3c0930b9e12dcc128c1d095a44d260ecd25183a17e46a357c7b03e01840948405304d5306c1185cf261a4724be397a5302d44d689d9135222244fca609140af8f4c34be3582788ba12dc245845f261a173cc1197c7206a5e9460957c78b9e4724c0b9825081e48f489a97c723856096738913d2f8e499ac0bcc13302e3492c11d2572ece304ab13d627304a608c34a5825816e423ac11c2730b864ddcc10c0b720c956c6819903b20623f2481b8ff30a16556438784ad2b61607e030812f2dbd5306233850b29816076133826f23a5436686c80b72079606669c8d2309d2350a649d7fd052d0186245808f00c24ebc02f8c9295e32d64bea96a480c3122c202981515e2018417784d729266062c0dc4ab094e3f2ac0ccc93011d1a5605b90d280c31b4c04796df0096022c03093f90d2a4f3a578c48b011e605410d8af10529602675b826f1bc9601e7218eb71d5e379475a961d8b7a4dda649c21b302a0a52578c48b011e) (q (ReplayFast.packedGroup 6 0x40065ab83bf30762e1c1eb935702a65b8c524979702920534a9e801f087a51dcc2290012f7f059c0b197bea00340047d281651f5940068008fc91faa3f0c253858d308540060b28e9b0492405480085890956610ac22d8411f9640f48189045200e3ecc255858b30870a1c6615841816e419c0b090b2a6af2d5c1eb8153077e0bf4c1d8b87159604a49ab983db07a60fc57fc0bb01722bfc7d9583f9e5a3b9c0ad8f60b07b04a4c1e983f02ba02ec793583f9dc202e457f8facb07b059c0af8edb01722bfc7d348cf9aca2f3c6b98d451ade355c2fe88ceb033306c2978c2aade360f4b78983f026a2f2cc0c8bb0b07f33c4c0c8c04b07b353461b98198a56501ab78d5030a5633141548c20aa07465c8c486d923394f96278877924b910c621884350afd4eee9f28248a6af054c524831d057a153435d89eb26ae0754c0c535782a629249ff80b114924ffc9a795030a9a4d5c28a9598a6af0c744f586bb0252292415e874126ae11849dd94d70a264fcc03795d10b7210042484b57863a5c3433c82e102522e1c0da81bb159607041ef981f149260f45ab8d9d017637725abc67905be5bc436686d316ae395c72d8d8f1c9e094c5db81f9184608d472f4b57ade2056c6f58b570da615343988dfb04fe09b45db583dade21b34369983cb077607c5c38a49063a0ef4b6e970d038206d40dd86d30cf21b34b7882e1159660ec5ab983d96222e2c7588e5b1cfa0cbcc16583b8f361532c1ccdeb017636aa437c29510de0a5ac1bc25f048d47ee8fd904698630c740708c309297257c4a58076b06b0d5c59e58338ee62e92c18cb8d171e60be3b68b90b05b2d745b284f116bd252e4a584f112a560ae826965d229d60a67f2901b02be40fabcbc1532dc63f6a9fdcacb02924fecaf94e8f83a608225abd79730522d5c747582982ce056c72c579786020bf46f48dcb02be37729a7c4330886152a7edd34f1fb643e40b197969fb74d3c7ed582783821242c12c7a12631567e0ad8167232d47ee7c880b521c544be897901b02c6488a5bbcb3b16ba0d5c5c04b6f8ac6567a467c3150206158c4674b6d96da2ddc2948b6e8d1749748fd903b04be5cd231ec54d26561a2c28a863d0a952e2e2be8b1104912dcebc484f1171617dc5934b23964617d43008b2a96472c8c2fb8b72b047128c3848696b04318ec2e5581f8d9e0f04b8652b580fa100403792b50bd52e6e1de86d1044e5c325bacb75165a17e45cd5819a7e656629a7d819269e3efc0af8fcaa69f055c9a7581982c243e2c0bc76d18596026c048b2196422cbc1ab8b1cb01315f49f28bb706da0d546024d75964617f45ba4c13985e304a618c2e10cfe033a617cc2f0be217fc2fd8c34985f30bc2fa85f9186130be61786011ae9601e5cd85f3165960165af8b650ee62da2bf3cb9716c20d5c59f54f9844653e2be4c52f0a5a2a3aa7cc22929ad4ca67d980b91dcd2e1e0da81bb2f920eec5c3932913892e1e21e8443086a53e258dc3bb06792c465888b1b170a158c5c84b1b8ac2157c5c34b1196262c442ae8b1aaf9f1b646b7558780d2561abe4c31d07760b8433d833caf8f02dc83357bf816e4182bddc06901555ebe05d8f60af3b02e4777576d81723bb2ba6c26b04da4122b9acb3d168a14a459d56d9a70e58f2a6bc0eb29ad087610e96d886671bd4416938906660a241db5703881a5394a428ac2806f00dc2549702ae1754fc20456fd82526012b7cc667052d5bde38793b2a9ff054ca7f45838b3214440d296412c06160ca9394aa87db11541f655b188a256c2670c1f919c1047e276811eade7021c97456d9843200c2b53c6ff0ec159860c195b8acb713142c58500a717170c9c5562788a252dab03c04108b65f24b8f52c18136120c96055b182b256c2a81c4372a051ba647a80ad00ce135a0f8c3250dd107a60f8800703d1501eb0394071e7d581e118822f1f1157fe8ae944f258957061f08420ab6b1a443458522807300e4ba653c788ee4f1c94d556b87c255aaab9c477015a008ca9b556b88e21132201cadd0062100c08984d6aaab078c73854f9938a0cf40638521225948ae30a922a8fff5ebc3ff92aca9031c9431a87372901538e0cc93a6a99f513cadd54c9877e0f7aa5fd44f07dd52c6060815701b952b6060804502aa4be4add54a9881a4572a47c0c129f24882a1ad5a323bb12040d281ab2c82167c8ee93cf1a194e2e13993daa61f170c90e5303893612640a7528d88a64e2a8eec68d0a3234f42bf4d0d8af615f428d8d3c8e331bcc38c8ce3aae64e32670c31b13d52efe8ee928c957b086c6864aab857a0c6c1824a9f87624c0a4ccc307261e548a4c3c36906ae33824c1c983157a2a7c2b189869307260c555855f13312ede5db8c811772158c6484bb799c62edc2ae8bbe99c7157c2b08c8686b70d241b1835b19c53fbe7f78e96a83f5efc42d540f845e501e11a8e70a7df1144aaa51eb84d647aa685c7751a154f6e22a979ca6eb1184a475231881e5f3a914c4592f75489622896f2a4431144b7c48a3914655aa474d60111d148762289434920311bc480521984a2581a1d9c0c729910b3635682cc86670ecc199521380925f9a908c45d2b69474628c94a8a377069cb7e517588a2503a2b8c1110ae1043608694b0a2e3060caff513188d6501a85ec17d217944b604e94aca173) (ReplayFast.packedGroup 6 0x8d446c8f610dc204a4170867f0d7e4d5c57e459194920c745208a3f19d633b435f94f905c10ffe34d852d0ed606d44df88d511ae4e2444780db17821e4467982db8ac20ee41bf40db86b22982059cbad17fe0ec409a83590de6338c530407b863a01bc17c83df0ed606ec0da81c1170e292403d80b301b60b6c5ae8b0f16f22dfc592869b137e23549c488f30f222e0a16dc31d00de0be40dd81c101b602cc03d83df036a2e1c3c882da86674eb42c842db8e16612c3b58a4905b62c345b48b5f305a2d941dc833285b71c2cc2586f305b62c4c5c68b91164e0ec44df88d527121b1ca948647074a23d414c82a916990b6e29482db162e2e8c2b088f311f222842c942db8a521c2cc2584f10dba07d646f88a10b2d036e059807b063a01bc17c81bb036a07041ef8b8714921e6c5b38b8130961e442ff40b3863a01bc17c87a107bd01ee4d7807b063a01bc17c81bb036a07041ef8a4907fa2e6cbdd879b2dc615341ff85af163e2cbc5848b250a5213c405390cc80f70c7403782f907be1dac0dd81b503820c045c38a490d7e58f40fb820104060b8407089af12962b1c3c8879b074a0b6c1148b23090e02cc03d8b2081672e2c12493cf0a3215fa03dd78930a251ec5b99843275a1652037c9af200202cc61881bb01b601bc18e823d25d2020403d808703fe07d421a863d0bf625844af80308c7b25640548030886b251c4a4803080df18f406d81bb20022d5c1df82fd3076292415e81c10a9a01bc21a96e316e20ff495a80ab07fe16bc58f8b2f16122c943bc8529014e4c9487045af8bfa0aa45a743ff96a20aa459643fd87fa601c5ca43fd87fa2ca42f78b2a87fb17dc2fe8b9280df02cc0dd863d149207042a680db186240045ab83bf05fa60ecc0f8b87063a080434583fd0b5e19ac03e8487016201bc1ff8b8b30a260242fb8b63173a0d5c5a0466b863a1afc170963d03ee292416d45af92be256c4984401887619aa1fec6bf057a4c442d7945b07c210041fe865b2db21124c11468b8d7e036c0dd900116464c74337945a8c7b07049a480db016606ec618900116ae0efc17e983b14921e6c31e932b0c761becacc87448c7b29244a5831d0252090421a8b712b8203ac18e89eb0d76292415e863d0916121ca9b932081b70c7406d86bb0d161e5c9b1468b81b61e6c06d81c1269203ac18e89eb0d7602cc0dd8c3120022d5c1df82fd3076607c52482bd0252252c31e87452642117c37d86f92ad60e94345463d88ba152c9ff84910a2a4fcc31e87412e2e075495a81448d171d1499086350c821becab995cf1a6a47ea199c5611615036e5248b87303e2d5c1df900103760c7419982010382394c06d868a962b13c490b468b96c22c545cc8b7b172a2e242b0984b0d15036e72981c1037640045ab83bf303e2e1c5248b1901b660142ff9827305e2e325bbcb790ef22dfa58cc69d0d522dfa585c6dd0d1623545b3938906fd036e72981c1161604a406d45ff974a2c645c040db9ca602cc0dd8a4903821534199824f20022d5c1df983b303e2e1c18e8117058a0b8434c83d701b660b4c2285ff174a2c6658c8b8f0d162e8206dd1932076450c92e80c1007a036ca094b0b96ae0f5c9518b57063a0f5c0dd8a490a9a40041df983b303e2e1cc168b0b308a17fc5d04b0b837629242a6900116ae0efcc1d981f170e0c741eb984509e217fc5c749a788e615fa1d2c55502122c42199cb87307640040dd981f0666613415283a48d1713c43b98d74874b1a2c5248b87200206ecc0f983b06662ddc3548b57077e0e9458589a730a247a40e08b3ca3d32d145a3876d0ac213c4c2343339492394c8f48b4516762d1c59a8b3116861bcc3b68e9b0666239c94c984ea7d74fac74b4e53863a1ad472949a7934e0c7435a82e1126a24dc59882a9163a07d4a6b807b04811a2e0dd90013076607c5c3868b304a292418e97e7169e0a9459f57e7ac7a07fcbf391e9a03609548f457e7968a2cec5a38b3516622d0c58e86a50eda0ccc46a89be8d1706ec8008b57303e2e1c524831d2fce2ddc35f82e103820f5cb8e947b26326144278983530661a2ac28cb6517420d5c5a1584f8f462cf2c26cb4916a60d5c598584b8d3e1a945d05849a712575ac23cb45168e2d0c1bf88cb0db9610e18a95168bff4c642ff8b91169a2e343b68e9b06ae0aa459e9843164d17fe2788529162e2e8c2ff876f0ac24384b209276b08b2de45a58b8117061dbc74d8b7705522c94c21c1f9047960d6294925d304f1de43b78ba296332e3c58c8561174951ee5af9835171d2dd621a8b7096472c8c5ba45ff962e029c5a84435886a17fca3d4435972a180459440b396ae0efc5c380b3088e609a059cb57077e2e1c0598435304f06ec0a6520ba416413c136901aa7f73a5c129900c816706ec05945e98bd2304a059cb57077e2e1c0a6843d0166609a6bac6dd1196575a5b8cd7516e102cec1d8b8716ae0efc0a6843d0292007c059831d15960b8435f86b5019a145c9a4953d2002607c205928f27f6191412783bf03820f5c5c58b1121b260ac3898ba130662e3ab71cb8d171217f459353fb970e2d5c1df831d159604c418e8acb05c21afc043827f27f540060e09000a8ef51dc295852d1a9551de69f852f1ac90b6e16d80e101d60af4a6b971708861114b0a9822a6af054cb71953d1fb5))))) (q (q (q (ReplayFast.packedGroup 6 0x21bcc0f80ab0bc20a94157843117520ec45f2421d80de0e14094807d0106021c1ea81b503821a2c075807b070e0dd41c4831d057a0b8c33c867f0cf64a8438c8b9b043a19ac2ffc2af0b27164c2ff852d0a522c922c9cc21185614ac597421d825201f4041808708161e5c2c99735019e0534a9e928f27c62edcc15821d0df616ba3cbc79720823fd4bda903e8f2f02dcac38b372f32436a38cc0ab0f2e17843b2953d019e164c5f486f90fe61de438c47f397be0aa462147978cd60a941578be9163e14b45f845e18bc22fa437c86fb0e332f841548c448df71de43b78c9c8df3438405b90448cd760743354431854a0abc5f98be717522c7c5f88beb17ca2fbc354876d0c4a10c22f0d7350bc22fa2345c3db00dd19ae82082691fe918f612b8fec8bff60645934593ae6a2a342c985e18a5a16be2958c7e8b272fa44f4953a81d707040754245980e09145f945918a2e144c06740eb80de0e1c1c4854d2b9201bc1c383890a9a2c141c2804b01d60e9611c8e8e81d701bc1c383890a9a03b415e83d52a324a82059c18927dd01ee0378387057a0c741c48375070a01ecc0f80eb0165064e02593cb011903aeb23963f038206d41ea92a102524e9c0a6819301d637ac05b8e2081d71b4c5888bb7013e372c6e481592eb237a2059c07b303e01bc1c483852c7e0e1c0e081b507aa064cb8686d330722c445db809f1b0e02e46e2866f052e02c203dc0eb00de0e241c29647074a08941c38375063a0af4c1280b30b2256e409897cb05aa0b64a7c81b5060258fc100807a886304d438c407b838258fc339866f08be1244322948908420a648e8843107fa01ec57f8f888863164ca03843106aa027c5ea8135174d164e5f4852d2de101eeb9a807b01c11646ae480b381d601bc1c280b3160a074c0258208816719bc05944af895a12ac8c4444b98fa0abc60f43ff87fe05740ac8fd487ff41140aa914a874b10e4225864486ab02dc83e40b380de0e141c395b90712609417c81c101d60894b1f83750ce6117c3228491036a04a422584470c32186c2058083083e08040a6951d0afe3a3c2f2829902120d541ff83fd01660e9492f84ab22990ffe04f8bb721b260ac0ae821d016e163483d435588620d541ff837e88634364822955917d10ffe10e858d0b0e41321bfcfc9267e40c21aac3fd2e6a39c4128900a844b10cc2228644843b6064467852f055e31e2100c0690159064eb1f84312c8a15fa075c06f063a03ac043823f05aa04c2075c06f07120e140e0963f2ad902ce5c08b3b01662dea070cb9716f614a45c4407b80f602cc29482a5169902ce5ae8b7f16ee2d2c5be82450bde483203dc2a516a501be18e8b8700de07040da81bb00f602cc07095f3047204c2070ca490a9a086c06880eb01c22b2c09489af307a252c10e9615129a24bc4b2895512c22544c25852909e2040c25740b380de0c7417c961880f70c7403782f907be1e6c18e806f05f20f7c3d0831d00de0be40e0807b07be1dac5c380b30326080467f8d03180a14ac1ff420180f60c7403782f907be1dac0da81c1170e14bc1008cfd14a2293c5e28c03055232a43c8822504423414a6b835505c2136c33f8cf726ae4a3a100c07b0a5e0c7403782f907be1dac0da81c1170e08046008bab09e20d543c88c0686ab1bc42b083b92aed0806297831d00de0be41ef876b036a07041088b8706aa16445238a45055e0aa462b8ca704021e445cd8225044233e46808cfb29ae17f450983b905c2235433f88a727124d5c2f0837f07e6158c26c8cf48b230c7403782f907be14bc3b583fe86ab1dac1ff8bc2832702cc18e806f05f206ec0e08a490a9a01ec1ef876b036a064c29786a506b21bcc06d88ed11ce23c446c882d0fe60d5417086bf066a164458a8baf14262f322c8c07b063a01bc17c81b503820f7c3c8979717a604cca96433587620cd21aac0d102525ebc0b74193857202cc03d831d00de0be41ef876b036a070410883551ade30ac55d8bcf15721b1434f8315076204d42c880eb01c253e46b585f7137e235446e88a70fea1ed440081031aae164c16f81db158e08dc08480b90aaa064a2c9c67f0d7e4f3c6b283f30bc1164618a831d2be60b840ed86bf1aca17f450988dd100208dc038813086ab01ec059852b063a01bc17c83df0ed606d41aa8bd117620ffe27881f530850d5603d80b30a560c7403782f903760704524854d036a0f7c5c3813507fe30dc278859105c219fc1aa97968b232b2c8c443ff970e06d40dd81c11492153429583ff159604a47968235232d0ffe5c3831d00de0be40da81bb038229242a683df05c219fcbcb852b06ab05240a6953d003e10f405690d90ac2157c94787911ac102ce03d831d00de0be41ef876b036a07045c38a49016635146a68cf11796308409a83ff06aa31fc1008d4b142623549c488f30f22353a1ffc76b0f22353c47988fb2a5902ce18e806f05f206ec0e08a490a9a01ec1ef876b036a2e1c0598c1b1a862f1c674869b076204d41ac86f3271a20c441a82af11b223c463c8a1301b60804a3b40b380f60c7403782f907be1dac0dd81b5170e292429680b3179233bc1d8813506b21bcc9c6916f106a2b2c47882e10d32036a059c07b0a5a0c7403782f907be1dac0da81c106022e1c524869b01660c541ff85fd0bee16441ac80db11da) (ReplayFast.packedGroup 6 0x1a2434085af0cea092c1cd8c3b197632e40fe868a87370e6c2f085f5188607f466a45e1988207f4669439b8be217ec66d424b868a076c15f82bd0f421e543c6879f073607f42ff85e10be232946578cdf19ba333418386ab049517866568cd7199633642f08ca28bff32846558cbf197a32d42f0c3072fb916be33986e70bc112e60fb868905ea0bcc14e8681097219cc37385af1c4a3a1c2f0c5e10bfe30ec65d863f0d1717bc65b45ff8be217d4621863f19a9178665c8c4119b618fc2fd8cd28b5f0ba40fb82f5047a1a2412095e5009601fc17982f5053a3a1c71285938b26112c2ed85cc8b27285450b930089730ba417a8241047a012c34986810b9609fcb3a449f893e362405b8d82893f02ec05c8dc2889737fc05b8e32876b012cb56436f857a0b0c95f42478a5a1c6a0fbc2bd058607dc337836f1bee02dc71695db2812554ca498e83050a11540c38e611d96010412392d31d2e0ed4724436f8ce219bc0fb844b0b2616bc1b7849f00961a4c34085cb097250b42de80a88973173420784b88b9b377c05b8e188973183c9d894d5050e01046e1436f83ee19c4225866f0b2616bc30782e90d024d8c34982f52bb6198c2e584b9047a373c617836e897359e4af285cd1c0a12e46f145cd8bc212e42e68eaa8bc33a7c2e6c40f06dd16be7698def1ce2389422d804b00be5024b0097b929ee061c7528e5d1d8e3acc28784650b161314a13946e8b2739fc17486810ce24d8c3498e891baa39a405b8e172cf2172c73b84b98b7a1b64562449f9b9e02dc709444b8d0219bc34981db0b9a114c13e81db2ea60ba417a823d08965f6c5ee444b8c1e112c315828511622014a18444b85d20bd40ed823d17ba0aa461f43b5809204a4bfb42038bea2b120fbc6710d020bd41749363048219bc0fb8d83016e080c6c4421d891e34b2101cdb31b2e183c17482f505ee0bcc6d686930d02172c2de80410f56102c61785e90cc651b20fbc2e905ea0bcc17b80bb1bde37dcadf97a08273503c17a82f305d20bdc6d682311b2502ae2bb83cd02221d9434684d880f70ed407f87b480ef04e4aa5406f80de01dc18e813105aa08fc03b95c900de0f540da807b03820e141c3838903ee080c05541f780de0e241c38385038201dc03d81b507aa57240fb82038bfe08720fbc68b2e1a02ec6d340ab9bd202aa03dc077038201bc1c383892b92153203bc1c100f601bc1c38389063a0af41ea81290fc201dc2a681f72a324fe20fbc54d0d7e12ec1f185130936153c21c938680ef04a425b844b057a0c740378375070e06d41ea812900f61f840fb82030e3207041ed8077093e4c8c1c485931846028224fc6d32c2a4fe40188add2a7a127a225c07b02524c8c037838507b606d40e08719070e0e24157821d014212e4822903f0db2606c22544b980de0e241c383850e3207041ed80b7036a0abc10e80a100f604a499194090df2436c36c92f30895028681880b72812433203bd323070e0e2403b84b7129626d4546809b055e028437c44318d7e17421d2d04904ae402206dc0db163a0a9458f40db85520abc598407b80f6036cae440eba9ee0a62070d04901763e4a06dc06f070a01ec582807d01da1b0407580e101b65c32070c3d500dd036e34384b881571784b86407d80960e9203dc6a900de0e141c380ab00fa0b5406d807b06ea0e24070879703820f5410e970d0e320abc15285af0b26086c21886fa8f2f37ec2e18dd081c301bc1c483870156070407040ab8d5201bc075807b070a0e1c16a8375071207040da83db02522b2c98c866b015516be15782a50b2616bc1de821b2e1916be2d78b528d531aa406d806f070a0e1c1c4831d03820f543cb821d01c2189412b82af054a3f0cbd08593095a086c662463d84d218f23cbc6a901b603ac3cb8257200d1e5e03783db0382036c03e80eb070a0e1c1ba8389208a4c64818981b2b3631a43f98c7a8d53036c075807b00de0e141c3838903821aa410e90408d530f541c383891bf641047e8970d095a0abc1528593043616bc5a5419384aa449a06dc1c100de0e1c1c283890326087438c807d06ea1aa46378c9718f6316464a8c89167e1de435284f501b6165c45088ee8d5301bc1c383850712064c10e871900fa0dd41a2831d057a1e5c6368b3918a231a463a8c730de61aa43bc84f10e3623b447388d9105a1b74c2183350bde2f645d98c71077e4a523cbc06f070e0e141c481930e320dd43cb83e70fe7087463c8c7f18a631f427c87790d46550c46c8b3b11da036a3cbc5fb07ce31f20c9c71900fa01bc1c383750712064c070809f0df72db41f38b7917022d745bf84f916ee17ec4c5934d2a85064e03e80eb00f601bc1c282bd0cd602ec37d826f1f16064c1ea96a48e331ad4037831d0e3101f6037831d00fa1ad438cc3db26c51bee761826f1bd11a2e05d80b72b0e3c022f0cee70172561c7d945af886233442958cc4886314bc2968cc281c351dc070407d8d1603ac03d806f070a0e1c1ba8389063a07040da807d02620b5456580ab0cd60abc11f85928157087421880ab17722ed45de93e5177510c662e8c5718a64f9462d421dae6a08742d78c8e843b14bc2968c78815702ac09a8b3b16862cf49f28b4481573cb405d8fe080fb01bc1ea81b503821a2c0758385070e0dd41c48345010e020c03e821d1d1e)) (q (ReplayFast.packedGroup 6 0x293c8cf88ed22cd29868c088ed22c1293e52791a911da45a2527d5bb098a213443e86230ce200d45279409297a2984a4885cf2afe09f4ba98c8294c3397c4768e4e949f42042f0908694934ee421e84752eb228548bb474f8b165262027c0b70176055401e816102a62924027874f20f527ae21e97588e9f11742d2929d006a102c795921f22f6395c8c7918d148a19bc22a91572322101e1189620827317049d0404f82c2055405d8a490b4a03440a9840707c211c490f8d8d1e62363c7998ef5148a1cf495c809b00d623d4a36823f1e465d64b88866f0ce65ff40cf82310a2a013c37287611e6e164409c83d92115101e0b081550176292422e85a502a6101c794907923065024a49929d0e7a19bc0c3917f0ce6102cbac9185095656ec23591870a12211c2c5874d2879101e22e81550b4a02ec06884071e624204b8789eb28124a7433781870ce6102c8d484ab2b7646ac42388672f6d101e0b08155017629242d28413080e420c39e92b90cde5c4483f9085094a533c46444078826055405d81610b06101c8d08455095651a4423884d10a621f446491ad0ce246bc2f0c6d92cb5101e2d2858302a61cf433786732eb25c4428985150dca13443b085eb0bc2468c20391b08bd717ac9868229253517862ed874f1e6e46942f094088e9f1b646bb8d790ede35a22f0c5db098a357c6ad8d531aba1dbc3a786d70db613f42f08b03036a3442524cf2720ee3a5c90f95db2812524c337867322d645b48b9930d117252f412491772ca23a6a522c73d216a111cbac4a3fa7e65a02282c6d90b16141250ac73d0e6a19d24f5c583233d26d66b88d730ef6345a4c5d13902ba43f24adc0d90595252e4a58c650eda318a4a5c7750ee2326a4a4cc9f18ce1dec64e49478a3e5742162c66f08e2107c90a41e9858a07a249fc277225124c620788ec91f71ae425a471f8e3e1cac9da47398e4e1ce49da48f9909a4b1c427858102ca1c5c29c842d0c4d23c6285870f293d0b8635d82e08d27094434948ef85f20bac12048ed8c1e095ca6a45758aea56a20c8c3b1271a0644467c7f9106522ce1d4933c90e3142c23594fc90d3144449f48438a1617fa01bc0c1006d20d622b870f273a5bda3f9c6f306691f969db87e522e91e5e064804d03060b5425880f88a3311cc28c844c8e371064a344719888e5284a5946fb88da0a343a686568bc70a1c9d844078b165f0a036c06d0bc6101a354c5db0d270a24439468f901e2112345d483109d1a06020815d0a1a55822ffc0952ec517f6a5795408bd31a7c26f8b6f10e21b822f0c52d108654922d7c3c92d3d164e353835f059115063599622859b0b3498a8d32893f146c2bc444b820204821dac69d09fe1b8a089c113160d0e0e1c194e6873710940a042e984a654c2160c42d084e161c2538530857f150c25a424b813218542338868848b513ca5441f7837202b201ac1f7006a5fa46f741f7806a0bd417981f7048a095433782970496576c05b8e16849700d40fb8255093d09160fb803504de5f7a0fbc2f505e60ba417b81f72f4237dc12b803483ef375417982f50cde0a5c3448dff03ee5794aed8ddf1b86119c2ed80592c624d4cb3e41f783ee19bc6ff82891b9e19cc70282e90d024d8c179868f0ec600d412782f5052e0afc15e82411b06081c11a863b048a2fbc3b68bf083ef00d417a82f305d20bdcbf2407f8be6555201ac03500fe0b04a364035806a01fc0fb83b505d20bd4225824108ee1a0433993630736092c349868105ea0bcc17482f70ba217a46d680bb1bdd0e6e17a82f30735112e23b845f09220bd417494092ff206dcb0743b580fe07dc17a82f3076a1082125c24b2d590b0617a82f303ee0a5a09ccc0b27ba1dc43bd877d1ae100d603f80351bee04e405d8db282730bd417982e905ee5024aa99493030e11547308ecb25a65eacb2f921306de08f40bf8af081230104bb5403580fe0bcc0fb82f5052e576c23b92a50162061c01a813901220b0422580bb1b49112e03f82f303ee0bd414b95db0896127e05d8d96889714340ae807f05e607dc17a82972bb602ec6dd844b1b3d0b0604b813900fe0bcc0fb82f5052e576c17482f71b0637fc6ef97a11bce119c28690191bdd04e622d84571bcd02460fb807f05e60bd414b95db08ee02c417a82f305d20bdc0cc8090806b114c01a40919b1a02ec6e5403580fe0bcc0fb82f5052e11dc058868f0d26188404d845d278e127c94d80132bb60ba416082bd058602440da80f10cea09043cd957904fe081462681391cd600d473a8e95097316fc3ff4091812255e433a4091857e0af413f80911b3602ec6ed449f8a2e14440c382bf057a06042a0817f036209fcac08ddb0492394471f845b25a5112e23394d8876b0a5caed439b80260a5c96a424b8c7e5dca03fc1f7089612e40fb807f0736389424f95e5076a3a1c17a82f3053a173434082e90bb62fb4620824b0ce618fc9b18cd30bfa336a25cc1f70736389424f95e51d0e112cb8f88b110d61a542e643b58736127caf28e2500fe0bd417981f7053a386474381f71c66176c5f68c410462384c1da85bb0c7e38b434a88bf1166528c22d8dc2873707dc344424b816e37da03fce2503ee1a2417482f50482579411e804b05e60a74125807f1d0e164a125c4b905ea07dc179829d1d0e0ba417a823d03ee) (q (ReplayFast.packedGroup 6 0x55ac226902908ee11d47db87e720a1146628c8b5f84a627523dcc32f201500866f98def0b8e172422f802127e61ee431d974e8f73169401042c58a9203bc2a74021a06a013401097a508360b1477540798ce6414a010d035207e129c2dd845107d221443dc884d258e01342e48b611f6e11dc33990530b1a00840ff8079284a2be4a7f8fe495f303d4b7f80f080f308b46f98def022e04a40958eeb007601e402897fd25aa086ca2c40219be637bcb2f8eeb00762d7c13b913315f200840e997fd259d2be602682d504ee05f457c4b61a06a40fc22884a70b760fa404a884710a602e47759633205245742349047272a3f94337850d20a2209c30a900a96bf40fc228901b0e262d4482393951fca60a4bc14b5dac4e402a066c2c3019a57425abc4d32b3a4f3a5a9c0592c612d46228850b0b1256ca5a7c4512b652d2e28595b2968b1144aaf9174968709ac74d4b41816e4f9a59fc3d11a1d2cee4d789bb01ed2ce6ba3942a8a7b119c9bf4327864e14f2123c69b0de2091a598c3890f360c64b6e4b2f8dfa1d1a595c6bd2f1d2ca650f877b14352c8eb45802b02592c86ad088608933126425a4b1f8d3e5d6a58cc69b0ef21b8258bc0bb02dd2c5627081011a652c4e088960483fb07f42e74b118cfe5ac2587c147078a0e0a586c32107bd2346288854e82d723440b587f1106521e636582e710f2132a585cf672a392c26012801501e12c1e87f804f1fc105b60b5804f02d90dfe1bf898b809e262a582c3171609064609a8190960b13f499c8a8c96070c2c1be4aff81b20354488407b8d9201ea199c3330dc101ee10b807a8bbf5af42ef4afd8d424c5a54cc0ff2b952a3627e86e294c30c641c283de9297048c03749498da2089c182489d896212cc9df487b80aa046c03c463d808e53c22ffd849113916beaed821b2c5515ee2bd957f201a09447fd457baafe18f2293c94b12910cae21e95a483ab054c0278f0d03aa3cb422c80930a4e3cdc33986711e663cc479a832b2462182c05b971f1e523bd445895a3264e3cba293c5af1e66117c33790171e6a3cc40208153009e3c340ea8f2d08b211dc2bd852d0a4e14bc43d83eb108e214c5468a611e5e1d342ff4a8d9e6234d479585fd1e5e232479445ff88d6213c42388c710ce15a40c380b111ea0a1479485db0cad15ee23b8f310082054c0278f0d03aa3cb422c85ff0922102c2bd8a61ab4610822bdd6651e5e16242bd95b28bff16142cf96651e56129c20c95b28b5f01040a9804f1e1a0754796845906561c3c53045838e660b5413b95d28af7129c795453d843616ba0eac1d51e4611742d282670a7a5c748bc870b0b063cccba1840b0af5160e79786730cde190c31d8f311e6e3cd49a585c10e9a326229ec45503aa3c8c01f84a51e5614f479986731e623cdc2e082310db2106434583f08a7b1294791845529c2213c80b85a50b063cbc7958f23047e14f479986731e621b9479b82310db2162c614453d8b865a4479241d583aa3ccc2ff8f2704d6169402084550a7a5c743858a619e6218a4795453d83aa3ccc2ff8f2704d61694020845501263cac29e97590e1618a4798471988164a72314c5bd08325ad229ecf2b0a12144429e8f2f0c523cd43388f371e621b94388858b2f9d18a6305846b105216049658f3083ab17fc793826b1b1a363c2d2845d0ce619bc7988f371e6a075425287191e561064add8847202e219c04d8477253a160cb3b95cf1e5e02b4284846b0e9a162cb6541d59e4e3cdc1e88f35009a363c6c6971d22f2152c39b86430c763cbc9a593f30e9a075463392e5041117fe7958d8f1b1a2914799845b08ba169404986291e4a183c54697592e3a4e6c21e8509094a3cbc02085ff108e5ffca6945ff904e17fc2358ef514c23cd2546cd8f1b1a29147998f250c1e3cac2d2870b0e6a0e3497f8f37116221ac80b81c714c2069479a8f2f05124ff2314cf2b1b1e36345228f330656116c3cb8a8d0e161ca40ea9129008216ec3148f31116a10646944a8d85aa5d641d183a10a2a0f541a14a4f84ee5f0243dc4191e55169e28a95370aa10d5616a9749127d0cae1318f2482ab169cb0b4131917e4ff2027c163009e055405d8f2d026216a42cf91950656034425b84af233a46248cb88cd2b350cae8ce91890816107ca81917d08aa12bca34887b2cb504c68c4803d0262102c20f919722fa11542579469108e214c05b907d29264654464919b149e19bc8cc413186aa018694e80612bb5013e0aa803d009e04c4195457ba53a405a195c32b081646344769162865711742d2929d153104c6027862302aa02ec06881530af659a405b8ef50b4a160c0688a610cea1cd41ed9759038e072c08385152a1e04c419587a494c316942c18f2f08ee363c6c68671052602bc79b94591e62162c1ec86d903964ba496b8c290566344a524c40d28d115ee0aa804f02c203440a9857b149202dc530803d243e116c04984ab07e2213c4238581151a5b4c578c50920425d62546d181083209bcbb54a61a43e11742d28a61253a102c5464ab9983a2322546c64708b6024c25585bd2b7645cc8c08847142a5b4c28497588af7188c22e85a5292614449cd847323821ae4bc784bb25ea0f8c346857b0af2069c3c3951d015202dc530c5bd210129260aa921f009e00f40b08153149202dc20584ab14c2) (ReplayFast.packedGroup 6 0xec1f0902f00aa4aac25283e3096e12d482280e902e21acc22895c32e063fac423904d0a1a214c8ee95611f7a445c27384e5124d127e1f183e1093e128c2d2859f09a22d2c3ab84b7096a40bc82689a701de1ae4262817d037e28ac5548e9b06be297a5a5c49f20751d5e1f183e10946167c26885a5093e1d5c4d3902f209a2d84b72475787c60f84251859f09a2127c00d80230eae06f45458089123a4b7c2768a9695232a3c3dc8a968947127c251903a924b006c01196088f730f8c1f084fd09ca2474ac88a8a89471ee4251843308761244205849f00460f848179053208a11444928a8f0b0e4134a7b8fbd169619bc82b85bd15220fa49688847152e214c27291169697414c1f0902f07ca41642f28b62924b127c82983e1205e1ee41f2801b004612dc372812916960224337936720b2176c5598acf09fa24923dcc4a3093e0f941f183e1205e414c3dc86e5169619bc82c85e50bb62acc56784fd09ca2494ac88aa49697414c1f283e307c2415c97685bd15622b1427e84e51246564455147b9a0a6381c01a844308660f94014843b0a92520482b85bd15221adc2e544a3893e129481d84a70eae128c82247578956129c822817f1fa9127e3ab849f02a6006c011843b07c211545a5817d096e2d843dc929b015a53dc0d881af14ba022498682b125be2a4c68a93db0bde2a5a3dcc757093e2d2c0be84b716c2054c1f283e10f7202dc33790cb21de179487a8b638bb62a4a5b0d80f0956129c8a54b4b893e006c01193850eae127c011843b16c20614aad8b4a96c310cc21d84910816010422a8757093e054c00d83e3004600b4094808925be2d2c94d80ad29ee5ff40cf821b1686028c3df884b2b76129407b83611d7a2aaa5a5ce9b07c202dc86590d71ff243823abc49f02a6006c1f18023087616949dc8175030205fc205875708aa2d2c05694f7033e061c0d78b4301124b7c1b0914323264b4c9324b4b808211545a180a30f7e212c05b90d728d241c23abc49f0a8e060421d93b9081616945a184430866146622a972c893f110c00d802d093e3a6c28c97590b4a128c392812901e20e2497d45198eae127c74d802d134e0ffc5af8f6b0e4a14648a59143247e2d2c253848f14f114661f183e109a2058c93b924924ba1464b724b4ba296450c8a784550082129cbe4858716952d7e0279108934f006c1f1802d025256da393c7250e4e2534253980e8eaf1d5c1f283e1016e1ee486590ef0cde43d42f285db12b91ee61f080b7219643bc8798455008239323abc4330036008c21d83e1253602b4a7b8285297a25443dc8955253a102c986895d0eae19bc33389690aba4a24475d2870fcf4ec4904449f8036008c21d83e1068a0d5424f929b015a53dca5e8b4312a224dc3dc8955261a25743ab866f04fd1d5e1f088b90eae15744b447b9891e4c2a3abd287249a176c945449f86aa0d14221801b004600b424f872702522d0c07880890df224dc67097588e4f1c944a684a30a32452a392c44307c612dc25d868d8d725d6228cc4a5094612ac92e44a3888610ccac5449f87c202dc8658ff921ad0d560b0815b02ce127c1a280b706a9127e0b3815b068a110c21983e30052008c21d83e12ab602b4a7b8e67230e4674732819f09b24694bac9481232646bc262827504fe27921aac443086600b48709071210e16941d988ea8663251451d835914e107466368c6b09ca31ca066c18306a9030e33f97b080f3580c24f81a126f5015e2ce92fa804316ec2e485c71bde37cc0108fcf00f21464ae88057208e030c81f91750a16211c4268867258e40d425b94e50b0e054c0ac8fe5019a147c0a584a3030e06642608f431f6d030e03c85c729d637cc2e48def27e611842d281810a9d015e02b8fe500f237cc2dd85c90b8e008428c80cd1ed5015e02b832d00f200847e785bb0fca4ae481f40578aaa01e41a280211f9e01146f88ded03b616ec80580990d1a3f9406092b9207e12b48ba87e5243a14340ac8847109a0cc45a2929f0fae037406f80c306161a9c16488170fea1ed40ca805703a21e9a346c7b900f114667e7861b0e4e402c3468519207e45d4423884d258e1c94823851b0e121d6482987571fca1ee60b9819d2a791d5e912858d20691c96433861b2c4e414439287090a4219b47f290530b124892392c50b095a11443a587010eae414c2c492250a663f940a9966b029a3edc0c3846d0ad114666f98def27e61462346cfcf065a1c1c19c8fe50fca40fc28cc1810d1901e60108fcf0b76406c28c903f095a45d40b2884d258e1c947f287b90a421f9ca5389a700f2411a4d3c451033a269c2c285a10a761c4c82947e78b7600847e7901b0a3240fc3928fe50f72148430d809d1be637bc2e385c90fce411c0ce9739005a117c239844c8fcf16ec0108fcf2036146403c903e8f7337cc2dd80211f9e406c28c903f0e4a3f940669175109e203442385c70b92402c6f98def0f725ce4196866f05d241423dcc19d0cde411cb1390508e4b1ee43f24079a2ea2134963816508a25dfc03c4519804237cc6f785c70b924fcc28c81750fce1a36230868d0e4a50e23f3c0cd2b1d14666f985c70b9237bc9f985190e4a1a3401084610b4a5fba28cd01b1fca1ee40108fcf02ae03046f985c70b9237bc9f98461276a574480583410c7e18cc28c904716be)))) (q (q (ReplayFast.packedGroup 6 0x7e65b281f90d9201545c58b91079e03441b2877b07ca0f8c29284b3260e294415c83a705c603b4493831102d604d44c98b8f0ae2199c5538b290202085c17387b10fe22c5c08e42e381a20d940a9801b005a28cc078830706fa205c41687f3179507e6364805517222e2c1e7877b07c612d496e86c12a4234f45198aa716520adc183837d0752085c40b87b50206264c1e6939682df07e4171839f00aa1dec25b816f093e28ca0b7c05517162e441e783650ef60f941f183e1056e0c1c1be881702de2e24b1b8aa709761b2c33d8d3d16520ea41538b6726ce2d945e682170f6905be1b2830706fa207c3f887b100aa1dec5c584b70a4a2e441f1816f097654845538101017604721cfc15300aa2e2c5c8877b088610cc2a88a970a5e3f2c05b8bb120cd0b8e17181f92632054c5e284b707c2164c1cf8fcf081e3f1a171c1f92632054c5e284b707c20b8c89b9145081e0e7c2c9c9252b810e7e1b280550efa29f45138a7915124b5c183837d176a246c40f8a7b0f622c52171c15307c25f24297815d153a123c5d18a7921f6103c88141f98b264c6402a877b079e2e2c24f871d152e03545c481f90d7e2b141f38bc283f30c745c88153079e0f941f19307296a0b8c1cf81f905662d9a38ec3e30d8212f224fc153088610cc1f1849e8b270d940a980550ef60f3c221843307ca0f8c1f08bc90a4a153c2a88bc5172228cc15b83070d4e034c5c49637154e12ec365867b0d7a34f45628b2907520a9c5b3936716ca085c5e687b51056205c47388ab0b26170c2e0871d03f61bcc32394cb14a12f360818bcb836e264a5e4c055179212dc96b8afe97931dec51980d9096e2a5a57fcaff1452034c48e4bc7973229d4538876f14c52f16221843307c6154435984ba9787123c5b14bb997724fa216cc3e507c64a4c16c93069747110c016814f1746052a5c8cb910ef61dd456f449f893e15425e0c6cf0dee2efe01a93b4977b1ae41f184b497770f949174bad87ca2eb25dccbb9157e1dd455b4bb98efe1ddc56d4bb587c60f845bd4bb38796199c9e24bb1804610ec05692d50cce311a5d7c6b309692eb635885ca97570154221843300360f8c01689650aa21dec4b0854126321acc5d4c0f109752e9e35c83e309752e962cf8822934f00bc00d86b7134d2e8e2b98822970f0f941f08b86973b2e745d18abf0eda2aea5d1c7730ef22b7a5cecad715b61dbc55b41f7804610ec0fb43bd877a21ba5cdc2af13b528c61f283e10cc64a420efd7b303be07845184b9997322b7c3bb8aba97331df43b88abe97172e2c56b877f15752e5e26f8aa0972b26f43bb952713952e4e0528194857f1ae415f4b9195b61dc456b429b879a0a6a5c7c05517161dec3b88c4715b52e3602a8a7114da1db43bc8a75188e298a5c5c77b0efa2ada5c4c9270ef6245a5c3c6610bc92e0e190802f00362cc410696de97030bb49714b7f8cde17925bec3e507c22b049b389c096f715bc2684b798d9e1bdc9da4b7794da17bc5334593860e164a5b9d47926b210022f8cac90be22a1a5b6c9f30bde27b2101cb6d040629fa5b6c5f116d917e62fb85f915092dc65428a870eda2a22594cb29140d2d9e5b389c896df0f94017801b2a8a1ac42e84b6d8bde2a125b2cb6515a12da64f989ef0bee267a5b3c9ad0ef6271a5b2cacf0ef629a25b1ca59150a1dec5434b61888600b40d7979282770cbc09d4435805e006c011802d086a0e5c5434b4b9096519a4d3c6bb041521ee1558a0c8e4f5d4c393434990f60d241a689f690f7276c1ab8a708fa70d241a389d28f6f1edc4eb836914a91ede1a7835313ed1d5e486893701a6274a393cbbf0b82477a24fc6c109750d5698c80f680ab01543ab4225886610ec0eed5c10921015602a849f07c60f842d2859f09a207747bc972f1f0a5b947cb41dd87c216942cf83e309a2015400d802d03ba06cc0db80f30e4e2d84545891d00e626dc96f8a9709da497481d816322850776011843b07c202b40ee902f016a432a0eec023087602b411281dd20890896011843b015a0f8c1f084d1044a4b0c86b4225894e2a2c262904d016a43a203cd7530f55015603c80552075077605a90e080f3129424f83e303ba12dc25a86bd0d721b0403c801b005a08920eec0551d763af42228443086600a421d85a503ba06048b8872483bb0f8424f805525561294020845507d621443e28ebb1d7a1114221843307ca00a421d8e9b03ba1c94bac835509664fb4051827524dd07761f0849f25561294020845507d621443e281530f6d01560ee80548f6f2d0c05141dd893e10ec1f084212771015602a84a500360f8c01684b7096a1af435c86c103ba0896a4a849f004610ec3ab81b704491d5e1f0849f086610ec251c421092108960568b4083bb127c03cc15302fa3a6c017801b07c2115402092ab07d621443e295ed0146093c13a825f041a08948db4055893e0f848178ef12556015403c90452b86211c42997c523ba02e47de40798e4a127c778803b07c24aac8178e071c0a1294222844308660f94014843b0b4a5d64259917127da1d0482b86f729a6211c42980792f89015624f8ef100760f84817805525561294017801b07c6054c251817502fe3fac7ea84bb012e030408d80dd0d7a1b043e987d70f4e21343db83ef10f608b40ee820b1ffd128e0a9849f1de2) (ReplayFast.packedGroup 6 0xc341f081b501562484550810109da2bf2187c1531312071409a80a706ea3e9c0949016823f0d6400d815307c600b41f081b9038207dc0789331061e0dd44ba8907061a034c581881f0f62047c5bd898486eb04d40538fa7009e416a187c153003600b40788973121e27fc09a80d3045f3efc05b905a83f30d6415c805502d61de43628191004607e44f489fb037207041e0896f121a0ec409a87f3062e03fc4188833104a1fe4108818f10de029c4e741f9805a054c221814f00aa06440fc82a5173a28840fb935f055e272a0fcc01b013e0a9402a816b0ef2008c157822f038207dc0fc81351f4e02e49c18eda845f28445d989bc83f306e40fb933112e505ae0c8807f14da2b6c1e0816b14c227cc075c023054a286c33380eb117105ae519807f14da064456d816b068a0d4c9ac8a51138e1c0c69e82a9143505ae03f8a6d03222b6c51981f90d4e006c011830f02d6249c1858b0326e20b2406880d3152e076c4b0837526b2271c044822f04623d921bac44508660f8c1c5818113e612f42bd86bd0c8905ae55b807f14da064456d8443086600b40da81bb1326052c4b0854f0a5a0d9452883b1026a2c1c068816a86cb0f049a2430f80fe29b40c88adb0782110c0168817105a0c3c49381b50376264c0a589610fe64d14528430f83222b6c1f0830f01fe04044c980ab154d0c3e40f87b100fe29b40c88adb146607e455b83c1061e0c2c1f0811d0242034406b80d309ce2a5c4b08aa7096e4dec0c082ef07bd0c3e03880752b822a120fcc1b9037e07044c98961124e0dac18580d306fa205c41687f3174a29420c8c07f00aa1d2c0fc8b9d061e1db45368191146606e40e081bf1326249c4b080ff0616034c1b5837d103e1ec408e8075091e2a120c8c1f900fe0154187876d14da1d2c5ce80550eda110c01681b9038206fc4c9814b124e258407f819114a20eec1ba89c483231bc41f183e106b206442aa856309a22a9a1a4c37507bd0c7e1f188c4861f01540fc874b07ca0f8418f936715a20c3c54d8ad7173a006c011848f16e217d4bb2808b2c6e0ea41a4431f83f201543a58b9d091e2dc400d802307c20c7a187c1f900aa1d2c5ce83e50036008c1f0830f26ce123c5b8831f811a5d92187cad103f22b5c02a874b173a006c01183e1091e2dc4bb284f50bea0d2404541f9a5c21d2c03f8055178e05bc52e839f01db123c53383e714b101fe02a83cf00fe1d2c3b88bc71722123c0b7839f150e2a6c1f38ac880ff03b456f805500fe2e2c1e78ad7062607e45648bc315ae01541f183e10bf60f9c54d830f11aa238445392fd063e311c4cb94cd14aa0d945bd8aa886cb1b1427481032b9601541f283e1042217b45b2821707ea2ca4265855511710c7e32386670cc22ca45b2821703f50c3e2fd869d07c20ed4371892909d258dc55441f986ca01541e7807f01da2b7c5c38b6517162b5c18981f9061e2d9c18f8b630796199c69e8767188e1c0c2aa856f132e295455483ab057213a41fa810310f10d9602a83cf00fe03b456f8b8b15ae0c4c0fc830f16ce0a9c594431f842a084c5b28a3116510c3e02a83e507c24d9c5b2830f042e2ecc594430f95ae01545b183e507c24d9c5b285f5063e0d9454d9637061e0ea62748aa886cb17d427a834987c258541a4431f95ae01545b183e507c24d9c5b285f50d8a24a427f830f15362c7c470831f069318c4554431f87c215bc0558823132e2a6452a430f87ca0f8c35e92ed260e174431f8a5503b607fc1a488d3146907e603f8055091e2e2a03fc39f00fd05be00d83e3005a150435997fb06ca0c7c5d4407f81da2b7c5c38ad126324b7c51a8ac9005e006c4e4820b00fd03b602a877d01da05bc0fc830f173234f433d86e707510c3e0fc80ed02de0f1c1cf848f1462127c5da83cb0cce34f462387670cf61bbc38185552c461b9c2a2828b075615cc4db8a93123a2a2c520830f042a040427585708ae70f9c4e08ac112462a8c525830f042a0404270857187ea0ae443c4545936229e453f891b14f628f4540830f042a1a9408086cb09260ae41d39594893f2a2456683e715390ea624f8ab1073f0e7c1d4449f8b7626f4017801b26322e1c1058a2d00fe2aca1e3c3e30d660d945d584b4875358d45b7439f8c7e2eb21b2c3e30a8a2eba145c98d07ce26020fcc0ed02de0aac96f82b3134505be02a877b12c205bc5288b91078e1c0ca538173068505be02a83cf02de2e2402a81bd171505be15c83cf00aa1dec5c58b91051605bc4c983ab062203fc0fc882505c70b64330866716ca085c59442d9842201541f283e10bda2d9410b821516522d9c1e593c4851701541f283e10d921b2c5b28aa70cc217b42b782f90ecd07e602a877b02de264c07f83ab17221fdc0fc866711720a642aa8b9283f30f3c1558b2882df01540d98b8a81db01543bd83cf003600b40a9836502de03441cf8b8b17222e8c07680f1292a03cc16c8a51074e0a2c4c983cd0ae6547c0fc428b87c604d40b58525096903b60a98055073e2e2c5c88ba3079e03441b2877b07c206dc4c983a9075603b4b1b8a3305c62a9c15b830706fa29443658103102e1c0c41187b50fea34f42aa819505162ca21d4c0d106ca054c00d802d01f22a5c16c852f14a20e9c09a816a873f054c00d802d073e150498c80f8873f054c00d802d2369)) (q (ReplayFast.packedGroup 6 0x8fc13c8071023a27cc48689e913de13b40ff444b87c23b347678ec924623a8a188c2e51256157449042e5822a01d43b582e50576235446f938911420c445598abf14221bc41db431180ea1dac2ae855f0b2e266c29681b112d1045656d855d156d038621d802325aa110c03a81470f2213042bc83db07ae19cc01a802d04920c440d88175022a5a94070871721b10c4601695710e490aee18b86e0828f01d433883e5006a0f8c01181c9028e1e9423d86cf079a0aec225855529ee1d640ce829f0d2e1a641a180750ed613d417283110a5e1b8446f88a10b2a132a225c0750ce2051c3d281c908f60aec219843b092219cc1f2945d2a1e19ec2e58bb309ea0c44225869b0d462b12188c317062229b2225c4f505ca01d43b5844b0dc214be53684ff8556286a225c2e507c2237c3d8844a89eb245c4908927122a243c272834d1165112e22583c980e21082172c4ed09ce2ada15dca5f05562ecc5074147839210cc21d80750ed600d4222844307ca0f8c1f086cd065226ec3c68549028e1c2434b86990d6a0aec17d82f9079258449e7823d03b6158c1728a9d151e247427384fe85cb151429784f5020224aa15dc43308761244ae081c9039601d43388673006a11141f182bb047a5b7c17282ff02e606745ab857b04f227ec48689e513be138427f42bb839201d43b581db04725a9495482bb01fa068414f852f0ac72ab448f8a5f151628ac06b835f133114be2978545151e139c48e454589c2136c490452f89fe24ac54e82cd146d13fe27a887b14b913d61b984cb94c610c61558a1086e71574294925485cb110c1f1802308760f8411e96df05fe4b549e785790359051e0e481cb078a051c1a1832906e5080e1018b7d150217ec56741ff86420b9434d80750ed60f9426588f711b21b7448c85ef1222248c0ff843089971bc403a876b05b6241c1db890f09962af4323891f0aba1d421dbc64d076d0b9637880750ed60f8c1f083171632235446f93890f62048422580fd05ca1b1ca9485550c8e193426c8a0f0436555a26acc930531132e10d981088f70f8c1f093c0886f324c96a407f80fe01d4538419180ea064456f43ed934a0d7c4d643c7935e082a1dec447257507e60b281f8876b0f2cb7c43af8f1e2ec21d5c4f10f710ea612996fa82ab06040aa437d88ae23c21bcc31715190db6356895a86d7166c4344367882e48aa030d30b00c10d8e1b1898683cb14440f24365809e43e21aac04107d90b6e3b782da86930c5c58f4105820a30c219ac45d23810cc624e857480db11ec036431f87825b9a03ac70b00e90c3e23b84d485cf11449ec42e382565bd216cc03d2e490ae604c96ec856f1144ab0421388b25da2108c03d2e3507e622b956483db10dc80e41e588ba5a620efd6532805063e229968282df011c0f6416d84be589208fc1df138226940f2899e81ab084c10a8a1680eb01d498c807f00ea047c06a8a6325ae05b4512801b005a245c3728a5d01ee14a427980d7227105b603a80d5088610cc372854881ab064403f811f14ea01d45da8a5f01aa16940de816f003600b41aa816f14ba06f448b84e10d4a015498c8a2506162c5406b87dd22722064389937081ab047c03f807502de29740c88a75176a297c22184330036008c21d802d128a154429780d5263206dc51280f9015a05b206ac94514ba006c016891701e60354270913882db03640b5d7c71f95047e9d18074823b27ec51b83691fdd02ae055893706b2275a055c36d06ae250203dc8a92a6901d602a816b0ef2064403f811d14ea298c5d2805502d61de403f811d14c6064453a86c507c228ec15c807b171a02ac0db86670cc2297c48b8b2916ca04042768317075e085c17387b1024205b403a8b6280f701fc08e8a3b00aa05ac3bc8a6312fa047c0de891701fe0c5c02a807f0d8a01ec3ed816d16c613fc472416d80aa1de42478a6280f703fc1d882b9032201fc53a80550f6a0b643338661165201ec5b2411f805a110c0a8807f12fa28ec379894506620cd409a88311066206c3f8816d0a4a14bc52e811f122e0c7c51284b7061a03441be411f87620ae40c8807f14ea01541718366823b01540b58779004610ec08e811f031e2e744aa81b1015a4cc450882a5055227a44de838b26b1063e3628191037206fc0e0892f12d225044829381031e0c5c32386611276257410b8a9911560a941549535126e24cc4ac863f03f9047e0c88443005a047c0dc81bf02960d944b4411f80aa2e744aa8379294d047602a816b0ef20644221802d02a6047c15b811d173a28b41b583a902960d9208ec3bb02a6110c01681b9029607e40e08153003600b415b80f1037207dc108818f13f624ac51b809f01a63e944cd89fb12560db418b80ff02390ade1dd8319069104764958a3701a62c0c40f80b90f620472108c153005a110c0a583bb04220d0c38189fb054a2882108c3bb03f30ddc4e2411f80aa05ac3bc8191023e291c52b81b903820f044bc8915062e063c50193810cc2293415289d714c2288c15b836b01a601ec40b8b02831f199c9c0411f805a054c221814f03f20d6415c816b0d8a064402a8023023e2e740dc81c1133624ac1d881350fe60c5c07f8833105e1eb43fc8211031e029c1de8a20823f0d6402a816b0ef2008c21d83c114c2047c51683a9015a0c3c9988a108753) (q (ReplayFast.packedGroup 6 0xf8c1f086710bca270c112823702420a7c46292ed04150a7e4de8443086626dc2a482478a52495a090c3e107ca19c42f289c3137a26e427286d50ce61dac2218433087617bc09089c10f224bb42bc89cb136e15241b942379ce2472c2ed91c2844b0f841f285e51386102c0ed827b0b9e0c4206ac2b303fe110c21d80ab0036008c03f80892c2a01d411287910af20f941f086730ce2179406a85f715662b4c55282af0aba13949309263246248e206ac3e107ca01d403f86710bca19cc112831503fe064434d876b00e226fc46e8801048e08dc10a80d515660abc14f424780ea02ac00d802300fe023433886730f2207fc36a81910ed6102c04481db0b9e09ec1728ab1055e078c1238a2c85cb58541f184e507562a8c46281e3145509ee0ed926724d2011c13495bc844b0c540ff86d50156006c011807f011258540c88075011a102c0388a630f4a297c15782a909ca281c58c8a310cce23745348801042a17dc11b81db24d219cc02395bd24cd07fe055801b00464e4c03f41918156006c011807f011a123c0c88a7101560acc4e44191957601d43c88adf04f602ac00d802300fe02242218433087600b41ed81b5037615fc0a589650a9e4eea03fc1ff00eb01fc0c88075015627241548a1f0cce19d20ffc22505ca07fa16dc7a1175a299a0ffc225015610cc21d81dd07c20f9433885e513861e7c24789c70bea26c2090c9ad1392271c0ff83130bde1b844e088d70b9e2eec40c81db134a0484164422585b602ac112867106123e6c782828d0532268a184c0bb01723eda16dc0ab00fe08944e482db1206008c21d92d5015a0a143388349076e26e41ab80bb208e157418489cb0f2226b21abcf991f223e6c229855d0aae156c30596e927ed0d2601194f6864715542ae83b713710c262aa83b7137215744e5878d28ba271c4d484e5074e0d3499e42db937a0f8424782cdaeca26c214fc76b146229a44f787910f422b4c567869b137e23549c482db131e0a7caeb8a4d06ee09fa14fc5550aba0edc552427b8aaa15842ae8997076e2aa2112c27b05660f84112848f2eca296213dc7a30449091e13d89e913e627ec50988d511ae4e2444782db12de0b341a28387048e24da13dc38504f501fe3398623015601d403f819113920f0415782a913ee287c530863f146228d45648ad10612078c35585f30b5608542e288a50f66200c1648237068a01cc14f832312510c462f789c085cb57041f083e50ce21794219843b09221e7c2fc8a810c022b3a166c01b005a0c6416f82dd03621b0415dc94b01e50a7e99981908483006c0118089024e01ba0fec041291504861f689c8823b1ac400d80230baa0222080c9d314e627ca06bc02308761352055c1fd01560f8c1f095c1010e123c06b8aa909a24f3c088811d03564d7450f81c9038a4d641c582a513ed035e05581fd07c2123c55d95c1010e24a403883e526ce2b4422183e30202139c06b8ad7062e04843ed87dd0fc64bf44708241053e2aec221843307c60de4a978699146a12ec16284b4853f17bc56486bd09765d4425a424195ae0c5c55d84e702021b2422184330a922a6c34f84932a2e546c1a484c90ed62e742aa85890bb201fc1e087651d5a1bbc44c40d7ab82021c494801b005a26ec4d78c2516762a6c51a8ac9059a035cac241fd81560f941f09367150e09040fe8aa909d613a426e892915ae584c54d41fd80360f8c01181fc848302ac54383e507c24d9c568801b07c6008c12083f5155207f6b0a8b33011607f2120ca8707c248ec2f885f5184a2b5a055c0750b5202aa0fec2ef05fe09020a3ca91028e13dc2798ab6828f24841d58926823b110c1f1843b07c213449e781110afd038650882a513d102ae219843b09220f840558087084102ae21d80750ce219cc1f283e126ce110c01181470f421e441eb83db03fe02ac056857f053e14b4070824906222ab455085611309038621d8147088601d43c880ab0afe14b433883d7004602b414f81c501c219cc3d081ff07b60f941f093670576047423d81fd13c904760ff807507b60c4408e8a6b04fe1edc4e942bba3d60d5c1d2891505ca290a055c14700ea0f6c07082bb0f221114221870907ae1e84219843b0ce219cc1f283e126ce00d400d83e3004600b40d8854f01564e94a7b8697053e52547ed827f12760a9449b40ab80ea0f6c0d881ff07ae0edc13f80ab278a4fac12489e505ca24321dbc3e307c2044426c42bb888600b40a881b1029d038603a8673028e1e840ff83db07ae1e44338876b07ca0f849b380e1278a132c9eb84f50a5a2a94556891f15422a9c50786f109fa0aec46583b68a5b0f8c1f084d0899701d40a383db01c21e443d0867307ca0f849b383e30cf6172c26584f509a209fc5528aa713ca2a8c2f7920a89eb110c21d819d0afd132e03a814707ae0f6c4e2447b954a2ab45508aa7141e2a8c4c2864d0bde158494240e180ea19cc0a387a103fe0f5c33893c501c107fe1f286990d361a8c2e58ac481c310ec2218075028e1e44260857907b61e8433983e507c24d9c1f1831104920474070952b0cf64b74ba884ba823b110c219854915f6495438b926081c3110c0a3843307c6038453586c10a9e12d2070c0750ce619c4221843b028e1e44260857907ca0f849b387a107b60c44124974d0896008c96a803501c2) (ReplayFast.packedGroup 6 0x23ec11bc02d0886053c00d894d130203e452089df06ea28349af82af136d089604f80750142110c21983e307c21cec2a581ff897607ec0f1c1290841027e03a838d0712006c050807b07ca0f8c01680f1013e1ae425e873d03fe15ec2e9875713da078c2e18e4b1c921ca20ffc07500f6028400d8389071a00bc04f86b9005a03c41f184bd0e7a0f943fd409f805a006c078894d13be2bfc04f8fc31b92371c12b87391fa106e60168443029e006c0e081b903fe03c44a689811482277c57f9364842b028403d8075088600b410a879d07be06e418c8225029607fc4a685a51fb5085603d8075042a2a3c11b8a9d2c320f7419280550ee62a5a11bc0a1042a4d3c03a878b063e19bc3a24215846e0852120c71f06020a5a11bc07501425864112c01b005a4fd210acba700e907fe35c801b07c600b40e0854301e212f20c8c075023b0f8c15f4103977a01d2074c0e90d7203ea050c0750f3601540df838f00f6028435c86af151e2a5c3b98a9d2a4e4d6450682a9136d028603a879b00aa00d40df807b16f2028407d8a8f153a1dcc4bd8a9681f70f8c2a384bc814301d43cd81bb071e01ec00d83e3005a05fc9a096b701de2cc44ef82a5141901ee03a802f00f608b405086bb07124d245298319020605fc3cd93410e8a18ec07d410380ea02849a484a5003600b415d40a1832207fc03a801b094a00b408e80f901424d3c03d84430206551c7ed4103845a110c017801b005a0dec1c6814f040a040c87b41ff80ea006c252802d023a03e4050934f088612b40c88aff01b206d44ba814b1fb62c1c1bd81351445064603a879b094a028408e934f00f607fc9a0819083ff0e340c8411d837606c408e81ff095610ec01180ad00f608b400d80892c3d07fe21d8023015a01ec116801b011207dc05d80b91f4907de77980b71db1047600d802d094a06ec07b40a1837e129403a80a100f601d40fb81c103fe040c08e41ff8f3a16949a041f780ea01ec1c68103038204720f1c3e507c638ec71e872883230abc49b411d845a00bc00d8205094a00b407c80230112047449e933512090476116802f0036081457f8f0f1f8201cc04f890c820708b4017801b040a0f94075c11f0d6e029e31d85d281434d2400d802d037e0704079407f8dfa0eec1bd833c80f701ec03f876b00ea4d6c05080a7023a19d432189f317060a9450d40a780ea4d6c1f283e126ce00d419084a5003610ec0168b7307120e3c1c683d51466258407c89f301b203ac04f84011b92086ca2c935e814301d403d935b07ca0f849b38035064201fc3b584a50886006c1f18023087600b40818b7901422dcc2008389071e0dec1c683d5043603e40a7935f10de53dc0fb819f28b206d41b0934f06fe39e46f28255126d028603a807f00f6040c190876b094a00bc00d811d0142029c1c4838d0602083411e411d8c7619d2053c07f00f6040c3b584a50322028601a807516f24d6c190876b088600bc00d8023087600b41f096dd07be078c96a82fb077e0474106806f265e03cc0bf81bf0afe051c0fd8421014203843b985891336288405390ce83f710cc21d8490823b4cb403a410380ea1dac017801b0cf21adc35d8103023a06440f1932d0419078e3b58321170208f20c8c03500ea1ce433a411d87ca0f849b38035064210ec5b9840107aa2422081c0750d761adc33c935b07ca0f849b38035005e006c18f93592a4e191c1a2838f071a1ce4106857b13de274c4e7893713da2db4186821706da20740fd407b80ea0f941f1811d13961b3c37b831f00f626f401a866102061a5c4e188a70d6e1abc35d88d51382271c4d285ef09e254ba081c6470dee1b3c1f283e3006a549c33086971346270c35b86af042e2704a9a89c680f701d408e89cb078201fc3b595150aaa0c7c32386f70d9e0f941f187890f2625ac4dc8103006a0354a9386610d2e271c4d189c30d6e546c10b89c100f621da08ec07500fe04744de801b00460f84247808d059903561cf848f01aa270208ec77312f6271a06ac3e7136102ae191856112d501fe03a879b00a901d60c880750156006c011807f011201c4b0a81ff044a03543cf87a1023a26bc2ea86990482078c26d89b90566297a0f1c9bd156228b453182150be6078c11b42418156006c011807f01120354b0980750f4226dc1598a5c846f0d7c5ad40d5844a0354055801b004601fc04680750ce60224b0a83e5154e08dc2478ab725da136c54b423781aa02ac00d89c7005e2b1411b8241041508de05580d5138e07fc2f981910d46085403f80750ce601c4157824113e628cc0f18b5b068a0a0a112c1ff01aa02ac00d802300fe023403a86730322102c01783e10ce2123c112827b046e0a7c12385bb0416271c120c07f01560acc1208a6c853f01fc055802f003604741e34247888610cc1f28ab7158a4bb42a48247152d089603a80ab0036008c03f808d0ce2123c06a867301125854221843b044a49b42de829f05660b6c5368aa70f2204542bc9262853f01fc055829e844b07fc055801b004601fc04680750ce60f8406a840b0bb648f42de8225053f271c08e89c0844b0f8491e82a9276247ba0ffc0d5015601d40ff89c3159e1e841598a6883ff0f941f081218ce2179206ac1ff032202ac00d802300fe023403a808901aa26f4b0a89b909ca19cc1f2802f0036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4632074c02d088605444bf8a09147a0dd421a40e18b3e00a206cc2f926d9035e5c3807300ea1bdc9b0803516f202d44d38c131ce201cc03a86f726c200d45bc89a70d76047c321827c814f027c053807a81572a141f38ac4814301d435b80a080f700a403d807501561ae452e86b701d902ae05580b5891e00a2055c07b0142299c014807514b20f9c08e8a5c814301d41f29820813f0644014407380ea1e64014c07b00ea028401480550f2a29b403d80a10052015403a809f0e421cb4531844307ca0f8c21d80350f0e1a5c36993a514be053c0704029805201ec050809f00ea0f941f1876b038200d43948073177229b437b8b792a4e4cac35c86bb140e07fc5128a6714da0f941f082a9135a4d9c534867516ee16ac10b86470bbe54ba039c76b00ea1abc039807b014207ec536876b013e110c219854b0a82072a039c07b014201d49ad89ad25ae245c039801b004602240148bad14ce027c017802d0a8e4c6452e8a25041603dc9894029813e01ec03a844508660f94014843b0e6201540e0803528e50286050807b00ea08dc155935b1772549c508877f1435028604f807b00ea0f941f180550e6a1cb439080ab006a2de434b80a10a8e02d46ee80bb1b3a4bec25d40b5888610ec9d286cd0da6149405a80d906ba28ac51980d701c3139475840d992c224f44b4895106261a842ae84e50665035e51b855d145502d6516835d12a9028604f934f00aa035c05586d30d9a1b3c06c80a1145a2a3c55f8aa1156e0c1c2f481af1311028602a86cd01ae02ac04f852500ea028418981f50169028636786cd05fa00b40508b0f237a0e0a06cc6cd0da606e40ee8a9081af035c06c86d30d9a2bec06b844308764e9400d802d015603dc03d809f00ea1cc439a84331d1a390c7588eb70392541422981871bca395c13a92d281b301d404f87210e5a2efa06bc0ab013e01d4396801b07c600b42a38ba8815701d404f87210e5a1cd403d83e507c60af434b82f105c202ac06b85470395035e0bf934e8157110c2198ad926a9029e15989b6814328cc528830715b60d1ca91883d2712575c4798555022a08944c9409f81b2015404f8075006a1e543c380e101f6029c05080aa816b03a40dc89190dc21a7c51440ab80f601d422183e3087602ac58781c90afe03a494782b1042902ae05a82b1055627cc4fd89d7139e1f4c37a821b06260f4c06b883d0c8e0b5a050c0750d760e5456c831b01de0b8406880ab05620aac17e86830142273a05ac3ad074e295a055c2b1055627cc4ef890d139e4cdc10d981501fa0c12053c0fb01c2036403a809f07ca00bc00d80b50d760e5405398210411029e03a86bb00aa1e1c3ca803507ca0f8c16f80a705e21c7c34b857b0dde27cc4cf89fb13d227b40558a12816b03ec03a83e5005e006c10280eb013e036407080fb02060904017801b040a015403a87870f2a00d403d83e3020206140a384f50cf61cac05a8c1503924a3c57b821593e627ec4ef896f13ca0c4c2f44101805e006c102805507ca0f8c1a287330e4615ec3688b690201051e06c80fb02060904017801b040a015403a8795042a02d604f81850886006c011802d16c20544044814703323cf484780b51fe50906219801b087600b41f080f70252128a053c3e5014d03ee03a8241013d03be07780fa81570eb446a93890d8e0acc05540e180ea027c0708241872e4cb2070c0d900aa01d41f280e1304201ec4ed80d900aa027c03a802f003609041ca8733041a15ea120c0d900aa19cc06c805501c201ec4ed809f00ea00bc00d87470d0615ec104820d054a2b6450381c9302a086ca60829481c301ec4ed8075005e006c35b86bb0e5e1cac1068af681b3027c03d80750ed6091c5dc82412a4e03644ed82a5140d036603a807b1772549c070877f01b1091e03a935b00ea1dac04f8237048201ec5cd89ac84830e5c9a0423785560acc5ca89a2844b0edc55342158ce62cba0fdc6d503f507fe0a381b9952258540dc41dd956e136c55341b989e22e5a06cc2b113e5027e03d81cb00f601d400d802d013e06e435c872f0d5e1aec02a8bb901f207740ff894514ba29b4512852b09e203620ffc77f2a4e13fa0eec07b177201d45319527086106e604f8075037207fc03d8a63068a01d41f283e30ed61ccc01a872316f21b443668abf15662adc1d6831307a6210446c81dd0b962ac20eec69d0bde1b7a0dcc09f00f601d422183e507c610ec1f081b903ba00d43918b790da61b449d2814f14d219c47518ec90bb63b3a0eec07b00ea01540ee939100e906e603a81b903ff01549c881fb80f601d40eecbc11771070636686cf177106e604f8075088610cc1f283e308761ccc01a872316f20c049d284910ce25bcc15982b10156112a04fc09f005a01d4221954681b3036489c409f886610ec04f81dc829f297c2ae8a74815702ac4e540a180ea1d0c3a3866d0481027e03d81fb010e04a47ed8945056624ca03dc07503724cb404f81b9014200b422183bb029e01ec03a81ff0382006c01685a5177a25340798fda83ff027c1dd83bf004610ecbfe82fb014201ec03a83e307c2071403782370d7207fa0dcc09f077e0eec011843b2ffa0bcc17e80a100f601d41f283e307120e343948246813f01d410a838d06f60e24050807b07c6008c21d81b9013e06d40568225048f) (ReplayFast.packedGroup 6 0x157e0be81ca8ab700f4ba0417b818e5c5c0bd4557883223b22a8c5c32d725382011c60b00450f7618183dc8a9f1194a6e8414848b091452445458816599a2a1c1251fcd150622884a729521034a284537881a57fa160c059012a119420694a9013e5214160452f80d611f495297072dc22b1a0f5c2310b7e07aa259d4bd0dd10e7ea07839e89632b7407c92db01e108a625984b104510c4e18994c30a7114b6094837289d7116427543c78a1e0f1a25ac52d096a3f4a296c04f208605647f4413b84be04ea295d6a70ec21c0408f44f1851213c2291c09908d6185414485228a53221447f41318c2a0a24a3e81308a475ba49fe44ffa00648647f840ef82c6504c96480ee89eb172457c44f18c2a4864407865489d700fc138967089bb0dec5c044b5a292057488341bf8a9206fc2a8443b8876271404e811e870b03141b942ad855a12d4027913686db09b41b640ef88a203ba19ccaaf07090c9622b832482f705ec19c44d988ae536a03dd40f00f5094612886a885cf025c1734207a5a2081a23dc45508f50b6e22c82da8627115c18941ef83de524205ac8210169135601a94808997115c47c44c988a618a225ec4590d01085e10b81ac896b0ab40ae804f21f5128e251816702be3f72251d01322d6057490742c5992231843b88c8e855b40947e381591fb90a9e153901304aa4782153c25304d6400a151c549058a4d1a150c2a1054e267415189a0854f0ab415389cc854327644d582a1140912860d096a4840f4c6496f820687ff00ec02280411db10f7e1ff8b5f1fd5070e1ef81c286bf44bc1af8fcf02ca40fa24fc1c52992072a249d3dd302e30a21e6c3cd014d112e74d8b43089511ee0209378889b60c4c1398331741112e1299010888b26d46858d6f0ee2344a1b1c6d32cb10d6ec14959f22e60574911434f86b656041b18ce5069e339a1adc3cf06b65602221c2510c7910ee383833c869b1df41a68e9a886310c4604443582ca0fd2219d2cf01e910c661587711859101e0b2977e88071144201439780920e5a12dc25b1fe246e412f91b284b7096cbcf4403a2ea22240774401895a2d121d9c41907c10dc6118940481f7058c07d425b84b609c48f0412d865e0dc2091c04d05aa05f4091956e81f7162428583f4819705fc094804b0a2e031c06583b3025a03ea1fac4ad008a0ada1b8c25302be0dc4b90883687db115496943e787a20ad21cfc39f1dd50f960b3815d20ed0d2e027834b20c10f8e23082d782ea0b5a1f0c5c103fb11540fe42bb88b214340ae956680230264008425984e2599a092c04b0252489c0b895eb03360492008c043039e0cbc12c82bb018200421eec0492ef10f5eae1944f08290f4ebbf883906e1044e08984d6878f0cbc9be43b784ee0dcc015912881b3066406c43af834e1d7a1d6c18707571194262858729390e96b1d83a4874f0bfc1768063019e063a1d2d5b50a4619fc2e8439fa81e08c476e40c98192031c2914397813a031c0184395894e0ada1c9c4a1019d0e3ec0d9031095a3f221c5c1d325d10e1e7d582531f590e1678981671e2d0e0e0ea815d307d0de60ae81d486eb071c19381ca86e70b540be957086db1c449e9435fa6a2058cbaa435d82fa24fc16a81292da90d5e135825523d90d260949686868f043457d4341896652ca19cc7972c9605dcb51433384ee5dda192c4a70b7a0fa2191cfbf03123f3218ac2d502fa55c407a802b094a5b0449f43138a1a14da0a6c17306720532188c1011f55005e00b958c8563186c15843098c2a5a3a183c49d09a1083e36d86d7041d0b9695c82cd82ea0b32170c0c102ae037a16fc515023d0b6e0b3977e85af145ca1d42cdaf9a16740ce953d021a529c2be42bf884a4eaa15ec5db02050046008842d2bb10aee0ab80c1012e073c19787a90fd24eaa14ac47f05290ac628d811e853f09dcb0642958a36187c08f428b850a5a5a13dc5b927e5091e2888481023d09060868150829f031c1d9814e846f025ca77410380b2040a00dc01b0b4d08a600d8a3e844b006c5854217803650fa10ac01b2115044e00d81128407006cbeb41ff80364b020fdc01b080507d600d97d883e7006c30b41ef803659e20eec01b28fd070600d93008373006ca9b41918036544a0c7c01b2a75053e00d912c828f006c332411f8036113208ec01b03e500c600d8030822b144c28a95d12c8d040e14786150a79040612982890c2a519207ec259283501de023807681f75a94a1140ef895a14ca076c707068103ae023840681d309640f740e187821e2ca8a40d982e22b2a03bc4530c1e073c962884f108e203441380770f4d035e1c9909481ab118441d873d2d1902d600d94cd0c2e208a055c01b044608a401840a780364f8c7b38764814300f402780a2813f142ca00407b9f3608c47a34075991632242f98bda80e7026c14c4055af0e5e3489f402f9fa2095c7e1402da1c602dc823402988a65b0a011d4e125ce063a00dc075005201cc03d801b26b6029c15980d4803700a42d2809f016a01cc03a801b152e4c24055401b813e02d403d807300aa1dd400d80a1093d006e06b822d170e027c05a807300ea1bdc9b0803516f21aec01483af2a4e1e242c2870b088600bc00d8023005a0f8410180e110464d2c3b2866f02a203644778745041a4ebc12780e905165d9cbd28d212cde)) (q (ReplayFast.packedGroup 6 0x3b7412992b903025fb413b8ee914ca0c8e37295e884a73b6476d80c10c8e3b843588edf065e0ea4129880b0d661fac1cd425b84621704303939f07dd041e1ff86470cea0c8c05c8fb92ed6093c12d8181142a0f6cabe810703950c8e1ff8ed71db23b94776809508de12ac30584530b7a5dac590826d0a12055477042e1813a145c26a95d48207533419f95fc81d303a40818fb3207e40c481285db08261b5a081c64702fe169417086730206408c6f090291f5e40bc05c86d91dc604a497d92e1057e409cb6795e8857f19cc2d2845d0a2211cc95c939b093e25dc26a410382fe0b8433985a508ba191c0818fb7206a02e41468eeb02520714bd281872aea1f2c42b911722ba1304823851108e64e6c14d85788207119c33985db02063ec47de84130db20afc3138fb510b61d342c588c710fe1e0c15586568207176c05c828d082e01642d2817f02050b86170902b20523ebc14697a50e7d0b862d2817f05c2413c7db9035012a02e41468eeb02520714bd2818708a655d43e487cd0f965b4446388570a12240488b915d0e96130401684730af10b861708fb11f72104c188c6e724620a9434a42e18b4a05fc14680590de6040e09481c5030e15bcb1840e985c203a47d9903f1f9640c48128059051a176c20985530a7a21542138849149103a6bd28103204637847e390291f5e377c05c828d1dc603a48138323062206045224311a00616948098311100e22fc30f8673205d0c8e25580451fe217041f7884f101a13fa188c46107520ba47ee832d02ea5754a82930329350b962e082310c060fba074cfaf08de40a481184610c8e144423992b90ce60a6407482a7205e012c36c85d9143217ec6214103af4a119c0818fb11f6e176c15f862710b6231cb548faa857f119c95c83111f59040e14681031f9e40d42d282bf208e52a442e87cf2aea061c0c48fe502ea145cb95968526ea071c1dd93cc857f40d495c901b05ca402c7f283a9065e055c404880b10960afa081c28d00b2119cbd285db2c62040c29e885510b621742138849118e1f3c32b95750e96061cb0183232f4a51a480243239f9a0c8c37d81750a2e4dd47ea4417882e18f2170c2e11f6640fc82090310bbe4092170d7a508ba0b84bd286fd209e3edc7e7903508a60a34a34884f108e231c3e38853120255d48ae874b030e580c01646fd8bb61bd47d28fb9008a48c422985bd2d651bd62ed8059051a57bc29e8d4710aa109c7e893a9206d1bce05c828d1dda16e477246ef81723b72313d5ef11923ed21b4d5ef008e12aca5f42e1a04640ac7e390291f5e011430584530b7a5dac255809508de1694a348b21109e213428485810fae189c38597592baa06047ee901306d20b82373c5bd08a65eb22b8c57128d1105e20b84131dc91b8e21092108dc3166422e84730a22580c2bc81a126f64f3c35180c329551b7e25b8d228dbb59b46f046db808e518c1f59035094e40fa0bdc09d02f51b5625b8d3e8d53411c8198325207917ce96283e90be63fd2281c4a70a0517ce2538ff28bab2bcc2e782c7871e1aa2147c2571fb1096e1368fac83cf102c2ea40fd8b4e5f340ce866d299a04342be40e984b63fc48148fc720263ebc80180fd00860b1c14780e9039e21cc40485f303cd03f636a8fae81d303f4a7d80e88daf040c80346d5a0263fc407e90028da31c2cb55438d871a09fa363c50b0a451b1686a828921410e8e38583a285c702b400982e28d57094c30a86aa8d7f185476f46bd84d6599a0bcc09701323c920a7c51702f2053a35ac15b03a91ace76d8ed91dbe3bbc772828f2e42211ca3446b1acd23b6c0ab8ed882bf60fc0ae815f1dc11ab68d385c122bd10ae197826108551aae04c850f2aa11aa625b8d248d4f2d7482346a59f924e547ef46a383024702083c1072b920e8a03fc1750b3a0674a9e939b00fe071a34fcf53306e3cba34ec2750ab5187e30a861e8d2f1b6466746818d724bd2336c19d2d0919963a690528cab001c52d451fac1611f4035966d01360a5c176822708122b7410a414b95ba134c28f814a8c9b084c7a7463d82063b7a30fc28f27f910ee382861e863b0e6418e81ca867b0cf4382843a8c6341ac9ca90808c53061caf5461f8e0e047a30bc40d282d11fe0c085112736167423f93a50e510e9e18083a68c03012cb5280888bf718dc08f4105892e152200bc105002d17e621293f08bef4f5485945f5850e0a3480745f18a1a3f8a2f7c8db23d64fea24cd495093203ca2f6c7992be913c63a684f0897308c425c40eb881e03aa2f4c967206d177e14685b88bb34b5c98c92df25a252922eac5d72bc508460b1870f282608443e0842d2eb914e6a6f88b12d8d10062de840081bf14340609441276e14e406e80df153e0c2c41887df2a71174e1ec83d506090afe3f582bf149117163ea84fb01b90c4e1ed85a1098508de38b850d046e209c42a8883062516fe022841929a916e62098d468b570f6c261417382e6071a2d3c5a1033a5f340ba85a7021a071c3c5857c8b4f14440ce97cd2baa0434b9b459b8832165e2de81fc8abf010426444c38252157a107c03f04ce028a0c6c2b92009062e2b2818d0316130c1074593a89e23222bad03f1fca598c7e744358a1610d22b9c40f28c215c6a2795ee8adf21743e795748ac70004b814561894e2d3a192c4190649) (q (ReplayFast.packedGroup 6 0x57e099815e86d3012c2ec431588ca5cea160c451058104ee0ad813a861f0bdc1ee42f388ba0c3a173d2d70d290b1e2288616853f119cb5441ff88be07fa03bc09700ed027e232809e853b182cbd3410188ce0402129c64109a908de29284a2804302dc010420d88e6167c02580652be2107cafb95e52c9e124419584cf08be19d4b088689252904360ae847a80af04a40bf80570d661a72010c10701d200842cf828d0a4a11bc04a86470312129c05c8eeb05323b7c9d88eed021a3b6c9ca84b719861634163410d8c2a114428682e7104e20a45908ed9108e20342dd83a91dc224fc18a838b053d00863238021041a1a24af2402181d21494323802105e60bd4bf197d5053a484c129402188e6167c0748647053200840ce851d2ad2062c2bf810d2c221d64bca4021af4a167c025828d04a608dc1b486730bb210147f280212016414c1ae812d203510161c2902f06b640421c2c58d0d2d0da6827902b06b6403211bc12908de025430583691be640a402c82370a5a130c1ea8385003e18021b4c28d276216e48014253894e5e942cf828d0a4a12dc1298cc30b1a19cc817901106b6414a129c36904a6413c37a902a84a711bc04a860b04a50da67f286f51fb9094e228850d05ce2c0459041898312094a106c06508f2012c323859f083e57dcaf295f12c9e34d419584cf252a117cb08867484130824a2f820c86b7104c15e424188b21c7211bcfe508ae149480d835b046d062e0ce851d04810536290814c82df176ca0f4107820e0da405b828d01d211442538405008e008c20b850b0b0e15040b7904f205257dcaf284c10bae19cc33288c282df011c23780950462170420c816f07e22c84172825b108e184430986c90bba1924433818b0ad1105e02384a7208e1bec20c95e50bae0b92202c4a708a20a347fb8e710a16161c20c8405082e57dcaf284c10bae19ccbcd88c2882f39c420c85870a1611447f88417089e512402481290c51101623780951ff6602c3058b20820f187c0838369816e03a437780470172129c0118eeb1dda062412d86d9058f19cc7784107816e0a342cf80e9020e0b1c9ca963302525e9427f867308a2011c25383690db640a48298fe5108e163428687c7056e1014aba44ff81d215c402c8451094e008ca25904e858f0a34074810708e6167cc0d82c708be1244205841f0ce6114436d8847109a214c96383692052414c7e791170b1a489426095691fc90da602386e70db2096a163d81b051a03a408385cf00462bcc1b4904f2056106420f82c6820f167c7388451094e041cb19853b02523fc42dc84ff0ade3fec42a8187110a07140a986730e3e14ca083ce710832041c20f8720868f1a541a380f28e4334d422f85d48e3f16347ff471d82c6558a384c5db082634ac69b84ed15e91b9e373902e8e0b16a47784703a0923bb4ae188472c4e4032380d5c30d4e211a37ed02f0dae3f5237dc6e7204d0906ab482410afd1bce20c85d48dcf0164228944a8c5318a47eb46d788a2091229dc50d0a163fdc9ca8fd68a6b116489a44258a76109429a46b38b4a144423993a5057d1a7622e939b0bda19d234ad3190dca03d231ec45b0d39187e2928603816e03a213ac27514b5094623382508adf15bc27f45df9dda3b8c29b8ee88b6b4b147764241a99a09022b8cff12f4a5abc8154553b02634ea27fc4132bdd0da62068af3209e3f441b48ffa882f041c73843ff808a12ac06092f907dd0f8e1dd8ee50822408a1ddc41b081a3b8a1cdc40d20550cfe2069026865b114caa4431f83024e6214dc5a52eb20a6c18f81c686475754a8287370976126c1f1425388363baa0c4c419083a3b92083cff10ae23f02074c0e9020e0624b1993288313117408380e908e2191cb19817f0b4a0c8c19f867303123ec47db8fbd0db2094c7da874d0b160cb437292d72839094e6e2845d08e2144495c833527360e1c372864313e213520c4c25308de19cc23885a508ba02e47728d871de20b8436c8edb07363ba43a6858b0a1e06242b48897118e187c76f439b88e211742d28d8705c23b6c28892b9066a4e6c77092f11dbe1b9498f84d4867f11c49dc840b02fe58cc1cd833f1f6d0e6eb19825308e24ee420580b92c663bb414693b11dbd0cfe6e28ed71f72077c30584530b7a4b347d3833f108e5c147da433f88a6117419a939b094a1c2cad683e8865b35c455a852a864703a423881072c660cb419193b902fe19cc20585a508ba191c19f8fb11dae3ea47de803b0b821b6412d84a522f22b54b8e8fb50a5618ec3a6858b1acd0cfe37780b90b82011c7728d871de208c417086d91db6096c30384a5115a45e44338ee90b16475a196c0e908e24ee4205810702fe58cc19f980b065a3ea4b578fb8865b025423786ef065a5db219fcfb71ce2413c579809508de0cb63058453258a213c423858115e2209a0fdc4790a22047a083c0e9020e191c7d9903f1f9640c405c828d1dce579420f95f70bae16d425b981b008a10641728a7719663fd48e2804b1a6a07ea083c471243e041c191cfb704a702e4775410787fe4ee420585a508ba191c083867304a602e47d88fa51b8a3ef4255811b05c21b647d3825b1f520cb495c81812fda09dc53283231f690cb67d694b11f561f6440683a884a70ffc20586471dae3b647728d871de212ac17086d904b6) (ReplayFast.packedGroup 6 0x9e05c802680a7169422e856902ee0d72013c0b7004e049c23a8eed1dba07ec77183bb00a6177c23485b50b3e211c42983f9098255a476d80771dbd064622e819083f7009c09381fb1dce009c0938eed1dba129ca70884f0b02170c13494370ce23bc20fdceed1dba170c02385a508ba09a477581890b9e08fca6a82310152182461381fb0ce23ba42c58ef0828f1c3c2af4127816e049c108902b07363fec023904f15e6173c11880a9028e4104163884f0f5e19c482b85e90c0d051e827902b0ce2415c0a385e92092181ca8894a8842358cc90f841f0de6413a093c2870422167c3388af30b9e02a40a38126842f1c3c9de4127af4a2bcc22985f3108e214c2e781270af609f429d846900b20fe464484a709ca31ec3728c94828f117428881470dc1084614397a5050e08442d286710b9e085a1a4c84f108e1ebc42994a91fee0dc4826421795e6049c2bd827d042e14dc644858b1ffd08462298af30be6211c429821106923fdc80484af208d0d26429845308da52a428594df200508467fa84c304210a1eb19921f083e606c57985d50832121473894e1109e160413494370ce2414a130c70f0b1a2ce2013c0b7004d084693894a9248507d6137821082d3129c255914480cb129c22980950a1615041609703013e113ca5484c5000a1c5c38a870d02d2183442a84950fe22192013c0271dda105c80680a500ca07d41439041024a08247f38e97025a19c482b4065a01a3f44255828700ca40ac02c8469095611d482782612082518436b884720921f1c429859f0ce255d41fc905706d2061c2608d0d07090986827902b08ba19c482b83690db202cc82486e10a22199c50c8146816752a4a63965a80cb487c20f95e5096e1842013c02703120194b1997a480cb012c205847527721214c0d840d0832114c04a84f5024e402c6f98def2bee160c036860f254202cc2a9806508da0d7ca6240b38b3e0cac1d740658aa62b742c380b3066e150a013c02700ca0294b19812903ea0494104827f0bde049c290853b089e085c2cf867106d21d14aee8aef193613f46474217a08e14748044209825201340be812305aa0dccbf880f515f2007c5ac86b90c020f54b4e924e83eb04a42d2817f08ba4bec0e28671077e07d413f8b23093d07d60bf836f02520134bc882d506e60d24584802b042e064430e847e804f009c032cedf0a3a3baa013c065004e12dcc0d827f08a60984a34884710a617bc634841f0c06049c2cf867108d201641fc8c7906d2139463e402780ca09fc025921f08ba13d433884ab0c0617bc3708511028e009c4ee8b2b04110196250981b096e012c229847509ea0114a348847109a214c3eb80650a76180c2cf867106d2049c234805907f21304ab488a30a420304b804127a0521474801406588ea019420f95e50b0657c41b1806d14ee049c0fa85d31a0e0aac308c6631965128690f867109ea128430186cf0dc113d67e1851d1f9d128601a845d0ce2060490f845328d2213c2c086111656180c370851123764e6c27a814725621284982460388a6180c28e9047048a40a2308c1810b4a114cb8883350e165b1c301d003048a4022130c4531f863f2c7e28fcf0c1e098438b85bd2db60c922f0c17d2a9917762c682b68bb3222c2c0942a8b73104c2f04517813a145c08f45998042410c7e9904b0dae40b2136d0551fa6407c828826d0b7d160e20f94428aff49fc13790428ae3129c2a8456f88a615422b4c45d08ea053a277c4ef09c5154e20c90468a8710647f2453baf4a40fc2f190068a67134408497908a435e947ec85e31fc9147620c85e289ff051c2bc437786ee2c6a27ac45d066a1a049cd44d58b3214449e19602899f103420c925084bb11740c187970e524e6a01cc25d0071130e80384af8c1e16f40238dcc890b106481f4461a04e0df481744178832413a1aec517013a2274334435b8322196caf24107904e041a1acc2630082537c739434188ae528a19fd77706825982174c4af21fd008605b8020820f211cadd40218172118420b802108de0254083833f06b63ba425384510a16161c76f86150a4621c4a6288291de220342c18ee106b20ba21adc107082e0cfc02684610a4a00843238405025204941ad848505aa0d740be84f4890b5e9424286150a1611bc04a84a708a22184a628857295208da242d003089e3f621add027208e0d6c804433f820e11842928021014a191cc0d84b7067e142c2c3848508a20a3414c8edf1986148c382448588c2161c29280a5096e606c20b845f0042191c20297a505320a345058cb3198612142d4852b0dfa1d34663433f8c8e3ba47e68451080a409c19f90471492513c3134107814a041a251c991093d11e620c9282882f02dc2308479082e00843814479816e11e2202c04b080911e620b80212092118429280a5020e012c3238405209e5e9481586f5089e150a20bc0b7082e1184229860b0042025423c9327108e0c94ae18eea88f302e47744417814a041c010804b08c21494229860b08de02543238405082e142c9938861108e215c19294a9016e40a220bc0b7082d11860528602882f409c82386a900b2479a202c41f00ca57dcaf295f10aa6022a010c0a50041037e0ac80de80ef097403b42e5808e0b9212dc04704b50b8623082e0863b0f6418e43dd8246571a1c5c40f2819)))) (q (q (ReplayFast.packedGroup 6 0x7a600890db219a191c20c81e921825794b1980b30bae4bcc172909083d3004407481e92c620034851828d84aa1a3c14f41e98022216c463829f2145044600881111f66436c13790cd03cf106404841118c8e188c33a811108a600d4aed91c50b524a742059409033e11dca71949300be5ff430596af03d2079c7608e71207e465cb52826f05b2597c8a241e78622079c81241e9a07a49c40f3c26f0121044622995db050a50243118647083e5794afb88e90bae54fc02586910cd6044430597530c5622c443586510e960cc4589945309a502de1378ee6812b025408f402980524b9ca6940a589460712010c4112051004601080b7002202940748370831b1a4433e85c7149d02e62ae8c5e812b0ef42bc851b0dfe047a010c011016e40d404a818d004240e481b860b01723b940f38fc90d4a58cc28681e92045079e05b8011031a40dc81a85bd004240e425691750996008c80a83bb1fe5025600880b7206640d405b8011031a008481c90370c1611bc22b80950a16217c42a8843108e4b342de8b531dca45d481196331f91063601080b7002240d400880b706e640140c690232f4a0af20c6c0b700220dcc80280b91dca0634819847303ce02cc7f941e788a211bc05b801101d61a4c91681e7204506361b9846f016e0044285828d1fe611440c6428d816e004481a828d06e60eee05b80110a4a02e477280b30412408c2b98fc887373b7477180eb1dd50a3600880b72c5a142c1b980b700221d342c4828d202a1c4c3c088ff11fa2214433886b0172475c9fe8ee51fbe109c2038531252e3f221b9c0b7002240e21b8c021207107a6237809508a253745a940f381e603d4062974a81ef01240949433011e03dc11681e886c7142c95e435f8c9a3d7a1aec03d02c651aa1adc88908490d2622e8548868f195c32987730eda5042189d50f0f4903ee20780fa85f72e04ad74037a5ee00da166c4c517090b0690c92a7041d0afe22c9500800b0a2422c864f000a60da122c47d00d6568ca3688f52b6a0cc4b8540658c1e537ca844021816e019401080112c6602e47724065816e0044122801100c9014e23a8052848b19bc81b420da48610747b741fb8bfe165209cc42b09b103f6228941881db5f4c82040218cde02e405b8021002240dc032d7a5206a178c802405988ba0d6a013cf5129723e22010c0b70042004477240218042004481b801108a2149481a8fc9071e16f402283f1109e1604a5c90048043004490f9030802302e4013802100b202dc07e80112c6603b4032802700423ff481684a7081a19cc82c81fb20a103f605b8011009204a4b1980ed00ca009c01090431ffa40b42d2817f00ae133c023867320a20d1c2e084a506920fba076c011004e008402c80ed0a4a082409280b700ca009c010900f203e3fa42fa812d0ce64162076c0b7025258cc0328027004202948218e03205a16940bf92fb0ce6071415f9059053217d4a5e904b0b1613146644011804e008400880fd00b202dc076802700420dc2076c02700423f4c013802101da57947fe85d720a201142288231027103f600880270042016401380b3016e03b62928027004211442cc902d08e6167c1b940b3841a1012008c02700420b0407680270042004402cc0b71ddd004605b921f004e00847e98ffd205a0164122901f01663fa4008900e8167009c90f85a501fa02ca122d21f048903b6013802101da0b0605b904281db02dc07641158b4a1cf413b97e103025c44bac9519022903b6032845f004e00840528eef243e414414c900f0bea091480f80b30ce611cc166905906d23fa436c832f143203b465440b38042009c26780b300c909160108027099e019495c80b38ce6009c010904b1fa6414482c902d09561b640594127894a16e2032c0b7024e009c0108e0120aa114c122904305f60b048168065209611cc2cf831306e50bee01380212f390b0616083712086129c1ae83630b0e412a160d6330f32167c20282fa848b009c01081270b4a02e477782451fa64bec3cd8674848b009c0109055058240b420685a508a60914524904b108e11cc2888853222e19d426087870af109b62559148824f02dc09380270042380482a845306be40b4136904300ca412c23983732f3a0c4e82890550b7a0c9433a884f06261604b77901e86e7009c0109043081a01642348fd3008a2924423884d10a61f5c88b84c12ad23fa425a948e80cb103402c84530042009c6fe806484db1174010802706be40b482a812706e611cc28888d1295606040bf8b2b04da414430485bd0152047a1b9c021004e1174aea8fe908d2114c82594a90a1e2154a14900e86bf009c010835f06e31064828435f804e0084160835f2f3a0d8eb19841f041a17521afc0270042049c1609043094e412c2c3979d06bb58cc20f86de85830084013921f2f39049e09385a50b3e16a405b80270042410c82a904b20b240b438782c0824f167c01080270b5216940938027004216a42d29633080a02dc17d4127816e049a17dd04320aa412c82c8fd330363ff4b17888906f9049e777841b20863bbc82a904b20b2129c01d8126850f0a1c4a940278cde009a143c95f09ca253a108c58d244107ee36c825a83870cc424e84d3251e0bbc17d81c282ef183c03c40edad9a03b408f41278e1e2d42032c24500c901de06884a90da9) (ReplayFast.packedGroup 6 0xa6434e8cb904ee090a003c52500b6001c23a93b8800f001c02e8420800f017434986290072012c30b8413000e17a4262866f0ce217cc30f858b0db20da4084848f1aaa16f42688b111ac504265418d2d02125d84089407f89a2135c33f82ef0dd5001e02e86930c52185c209866f0be6183412b860f0c52117403f85bf0db61c7c31484530b7a23b430782572972001c45888b5100a212c12683e9065e12940f2869c80bb18a430b860d00ba1c7c33785f30467183c12b85be81d31b9448994aa80bb0174b19862680bb185c31486710c3e08d420e86d90cde17cc2de868b259900e6074866f09c200e43498617081a0172074c64109c200e434980e908a203ac314405d8be6114c2e192c50087213cb48860c8073010c31384e10c52107401c864100ba5abc2f9405d8086189c270805d0e061144314944d109e1ebc2e08233083a19cc30f86070db2185a01cc66f0086189c270805d0e061144314944d109e4adc2e085f30072183202ec0430c4e18a402e85f32b7e183202ec66f0a4a016e074864080871384b1986290e3e185c11885c10086106425583ef109e4adc221860c80131314232840d094e161c2858451108e2134429886710fa4b1c56183f7062a159428085030a620024005805b00ba0ee4378869b062e5054431882b0b5a19da0eec50b0ac60ada0ecc30103b106360c6833f0f2e17240ee473f8bb60402123c09b048d1cee01f8a6e8e7308fc58e401180225d122fbc0110bed1b1600886c48c630044318438780220e1a1f2c01107c90d2e008834a8e6b004484447338022258a397c011166d1cb60088e0c8e5700447074729802238ba392c0111c551c8e0088e2c8e430044718471f80223e9238ec01120f51c5600890868e1b0044783470980223c22383c01121b9065600881948e0b0044863470380223eca37ec01120e11bee008906c8deb004483446f380223822377c0111c151b9e00890c88dc3004485d46df802241d236dc0111f4d1b5e00890848dab004477a46c9802241e2359c01120e51aae00890808d53004483f46a5802238a234ec0111f591a5e008909c8d2b0044851469380223eba347c01120c51a260088efc8d03004485f466b80224302334c0111c3519960088f008caf004477d46558022362a329c0111ded1946008908e8c9f004482e464d8022385205ec011017919060088fba8c5300447db462780223b5a30fc0111f79185e0088fb08c27004484146118022436a306c0111f55180e008906a8bff004483745f5802241922f9c0111f7117a60088fb48bcf004487345e3802243d22efc0112155175600890d48b6b004486f4599802242c22cac011215d160e00890b68ae7004485345718022427a2b4c01120bd155e00890ce8aa700448614549802242922a1c0111e05150600890e48a770044874453780224312290c0112195147600890f08a37004485644fd80223be227bc011214113d600890d089e3004487644ef80223c12276c01121dd13860088fa889bf004484c44d98022425a267c0112135132e008908c8987004484844af8022434a251c01121e5128600890a8893b0044875449580223c2a242c0111dfd11be008909288db004486b44698022389a227c0111c7110ae0088e34884f004470f44258022388a208c0111c21101e0088e3687f7004470b43f9802238721eac289077711ac355437f88d613c21b9d6271ce50dc61b88ae9190a13dc63b437186e22b9c2768c7c86e3138426f8aec83a313bc0e842e58e0e20fa16cc27f176d0af602385568517115c2b841e9808e114c3ff41b388d657e209bc3c30161004e00f801301e104463f687eb101a1f0432a954a816f004408881b31f1602dc78081371ede01acad1955d1f0e3cb423580970a1e3e2422985bd1d2104de008811103663e2c05b860b1e02119c09b800d00a24a6ca7b955d050a3e1c796850f08a642e47a841378022119c1f981111ef606cc7c58f01246e04dc42a88bf1586565c7c384c1034a590414588bc826f004408881b31f16114c05b8f010f7a201c4248a491e2e3b9c049804114b65b4428494711e5a04dca988f50836700440888f010ce63e3c0d98f6f1ea2185414494351f0e4ff445f88c1100e215c7738255108a00347bd9237158506ce00881111e0219cc7c7806b2b4655747c38f2d0a1e00443a681111e0201ac23b8f510c2a44c42c58f7a822307a408886472bb606cc16c9245238a0af216cc1b303d2117c23b86470ce6524ca7182bd204a45f4924924108aa143c29191f0857b11dca7195db0136579412285e72ad506ce0f495db050a502423b809b0c8e0fcc23382bd08be19cca4994e3297a14ac16c85db0366467493b9045012e143c22a94e90c2a480a0d9c1e9057a19cca49940907e652f432384770136117c29582d90bb6576cb898035033e017cbfe81b3253a102c172874d24aa3afc81e86d908aa03ac8e796a50c020da461a81b505663462172c5db28120fcca5e84672bb60a146af8d6d0cae22fc460884910ae0fec00682e524aa40f426d95ba85cb1314aac828d23e506ce2ed940929260fcca5e864708ee538caed9713091e06dc0d99649119a1c2492a837f173d0b661f9927124ae49f4bb384c50e9a35642478d2e857b07a4088927908ee524ca71925924e6466482088c90a1e115442a947d23fd)) (q (ReplayFast.packedGroup 6 0x6e4310867d033a05543a041b988ba11cc33d81b9033b11749cd94ab02fe4bd2074c1a5016a1284074825508e61174288811f09461c8c2ce8675075e0a5430e865d2c0615e40ce86130686040c0c082251d2e09fc59f41038a2211cc9d281ec81d3069405a84a104aa128c22e849d242212bc074840b0db2040c4f884a50d4609fa081c255013a184c012845508f65fac05d873302b61364386852d1d2d02d60df92b9034a040c34b859d04d602d433686df02b6146c1e8851103e207cc4ec932d01d226520f9c015003a06940d881bb2c064d6404480bb09f907c6bac8643126906fe95c81a502061a5c239859d07f602d428893a508ba047c0f982b1077a18640df822503db0cd424b81ec837f11cc22e8511023e4e9412982a30c6e0d3a081d2b9016a19b4239845d034a040c0df81f103e60ac42f186e106ae1b5c3b1832f078216820f8c103257206940f8866f0dc107c60d292b9016a19b408181bf0cde097c2f186d707a20cbc51c89d507822c345309342837f040c95c80b50cda0694b0181bf0cde1b842f186d707a225c419781b1147106fe08192b9016a19b42ce851108ba06940f985e30dc20d5c36b832f02b6168411281f1300902d622e8473016a0cf41e2960282074ae4239845d034a191c14c81bf056215f41a980b502060674b01457d88e6117428881bf023e4ae42ce93a51d3609541448637187a094c9cd8c4501d208943bc877d19610d4e33681a50c8e0a641a98715065e056c14484430afa2d221a9c25f0cda11cc22e8511034a191c14c81bf023e0d4c197815b0b420894bac86391669089622e84730a2206c4b0183c104491686288859d08e64e942d08c57189e1df41298c5c8b43117423985110bf50d4e12f81a50e3a11cc288859d274a094c0d2845d273605fc9088545045d06fe95c845d0a2206942d085af04be0a241e885e9139a281499681bf27362874535835313f90cee19d88212c0517a614483d114024c6c50245af8b320a2407485830db228622d0c09d0e2a3a6c0ad8289088624e42bec17f0df9120605b866f0b69041606181048357060418e41a5a86a12042be95a303564f44b089641034a561c2d782968afb53dc2d081a50afa1d742d7964100d20a5a2dfc32115560d3a2d7c671286916b677692ad1dbd15ae25384ae8a5f161c1ca416d82da453c29d8163009e5a2493b444f813614ba21fd04d087e01860309289089e19bc945444f82da453c93284ab250e113c926840f209a56ec42788c7053e4822227c53b00c24a2422f95db281257dcaf285310cde54fc3488b1280c314ec0b6914f089e493420f8061209a012c13791db0b864ddc90f9276889f4a1c29d95db050a103c3f3416d8a7605b494493df1f2e576cb248285081623aa21fc0bb1f2d05b629d866f27be3e5c2d7965e82a3111c21f955d0332007c058815107865e5206ac407089e102c20f846d0a42033437c853d0a7611cc2b140cd88aa0104290846d09da15941aa95bb28ce51a42dd84a5099e1bf4066851b1d36097c06a871502b605b4051800d2d361eea2b2c52109da213c463829f0a35158e20f852109da176c205800708da101c2278647094e14f429d859f03161c542b1923302ba213c423847b0f5e214ca4682af2f79158e23684a7081612f4003453d870a001a298c47111190406080877d0eee30e2294c6b12cd23b82221c32f02c200f414483a90bf260da1fbd689023611dc0cc80b12aba01a400f867307ee110c19b829687ef0fdc7c28f8305b61624294853087ef17ac2aa84770966161c29e8f9d1ef20fdc7d1453d8b0e1c4c16d888b10fe14c47cd83d10f0914c63a6878088873d7c7b28f5d1d36110c7b445279b5e37046df8da30a07162c36c83e78e9a0f9a270c47701361346129834888c7121491481f68887161c1dbc74d076d104e2d28a9487ef176c2628d53091e34aa1f3c48f1ae24e8c96f89131a2e0acc21842d187b205f496782d10b52072a168c3d908ee05f496782d12ede072c07a801325ba4b54624889a879711dc9dc41918136064432f946d0dc50ee617f8067086d0ede23584c50bb6232442d8859118e22542b2856b085a061ca798658870f5cfc28c413babf604ea1c2c00924650a36146800d0a790cb6196858708ee001c22c850b08e211d4231868109ea175400380930bb613dc36296ea867f02ec003432d88ee11cc196853b067e19cc2a0433f88ee11cc23a85e7000e09bc2ab81e700590cb6239858908ee16342ab4313852606047b183d9063a0c54957852682ab060422e85a50cea28541898154862f11dcac380b12b5e071a18ac1812746072c96b96132af90c4ea7683db2afa14540e381cb2c260c4a126c3cb014d090e436889283cb543c3b483cb0161044e0358112823702dc7c64113ae0e1022084c09b000d0406607876f1819010e22880ea806f00dc1964039ad5e194a003c629007217cc30b80070e06115c2de80430649016e4448324807300e43378640807300e4339861e8073185c003870300b6189cae1884d10fa213c3d788130c5208d4253841900721b64b218607022e046c2dd871f076e183434e838705120f9a02dc6470072016c059869280b7185c31486730c3e00e41b4804b000e1c0c20c864707e6176c30682990512016c247838480bb1144363405b8d26191c01c82890202) (q (ReplayFast.packedGroup 6 0x18dc1338135026e067c22f809b08ee047c0088513079610842698112826f11dc47a80ad00a204dc1bc811b2cee0f2a09bc26708aa010400880a307c21eec7c88f7310a62b0c7bf413588ee5a240cc955d023602c4100801f2cba5a540a480d902a60f8478d41338022093c22f87091dde3e547d18f9b013611dc08f8509025a4a7420581351ed25e0408d85170d6a04ca09aceef08aa09dc7ac97eb1e8d04ce0088f950266046c79a870908ee3bbc12780df1ed203547ac41339dde093cbc083791ed20f8413b8f46825b00447ca8db91b7a3bbc38485850b4a3e0c08d8419070a040cad38f76820b017427e410380820de41ca40ff813611dc08f40f1aaba0912074c33d035204da06fc73d08ee19cc04d845f002216940c0852b004a5fb206ac04108aa028cc1b87c30f760a14406929f027503463388f5880ab11ac74840258dca113200ec4850cde5c247bf8f8301d63db2008c01d034a00940038673168211cc2cf802508be1244205801d00aa069400380410022116406884a70b1a0fac25e884d0c6221f436c8501098255a480b40d1803a0694b0f401d80aa00440d28025000e116422f859f08e6149429886730cde12440c5840b0166034406a801d094e13d434085d50e3a03ac32882090d8a13dc096859881ab1164292815d07ca1b5c36486ab041203ac359401d800e1164205804107d62134963884f0f5e231c23d82a5055e03542c682bf0dae1b2400e86aa81ab2134963884f0f5e231c27a8681003a1752068c5630bc502ce020822f0bea1bf4286815d094e177202ac1a5004a001c22f859f08e6004402a84910816597412a857280ab004425680d1034a0094003845f0b3e11cc339849108165974127825504ce015400380bb0a4a12dc04a84851682194c2c686d9040e350a04ac45f0a6215c202ac01108e6167c012845f0922102ca30884d258e213c3d788c7034a001cb2e82af054a19bc339816307e610840c5801d0dae178c10885d4803b102c003845901aa119c2ed801c804b069404a8133272a001c012805504de004422c81a5016612b49bb81f50b7a13b2059c26f0022069431886fd028e17d202ac0950eb6069400393950022009413780550bea175427a81632c0d01560d2800704de1d6c9ca8133002201540b1863103ce17fa02ac1a5000e1d6c008826f0b36129c23d938b0176103473884ef016614da012c1a5012a001c9ca80110a4a009424e84af00aa106423d80b584aa128204ac1a5012a184c35581a50e3a0044192884f0b0252e436f4095834a001c05d81a5012a001c05a826f0022057406f804114b61efc4258485034a001cb1986812c7213d206fc1a5012a001c05a826f00220574253859b08f6103429b963309dd02d60d28095016a037c38684af2c66103438240df883612ba05ac1a500220254003815d0a4a15ac003847b23d6099c05d84d904121c3204ac1a5000e069404a86fb002212b425780b52b6212f4b2e858d23d60f6c25140b5834a02542578419093902560d2833f0022069404a85f50c060c944278581297215a204ac095016a00440d28007008a12a4060815904de0aec23d8a5b09f61efc3ea835c816b069427a40958022115c04a80b5095a01142de83f1109e211c4268581253e1f5c96394b901bd02d600881590a1a100411980110aaa02540ac85bd08321f9490e83ff07622a7c46780fe812b056428687170801015e2c686fc804b00440d2815d02c6184c9ca86fa803b0d1c3024011834a001c0d2802500ae12bc27a8057003a00440d28095243e19c490886810baa102c188409580ae02ec0d2848480af02ec012801d002211741b591eb034a025405a80e91d2e1c3402b84192cce1bea074c0b5012a02ec012801d002211741b591eb034a03a40f3870881d302d404a8025003a004422e836b23d6069490f80572422169c205834b0b2d02d604a80bb004a0074008845d06d647ac0d2858309de015c90885450c0502563388010804b19cc008401d834a004400386730ce2184438385b504de5cf405b4011834a004400e802501761202012c01d034a004434a87070c1e098c020861129aa1064b14401d834a001a008c1a5000e004407480b50b3a09bc00e8181067609fc4f389d5004a27641a689f50a8e277404a81af2c064cec15589cc812b27644f385550392242c279858f113e21d43aa89e30aee02544fc4025830206c45c09603076a4d644e682a9133900760d280e904de11cc008809d002a009405a85110b3a4e942aa975915aa1ae4372801d071a279c49a89f1009e040c1a5874117021bdcb018a2f0342069cb8680f08207255c4ea8935068a0e244e8830d0d420b2ca83881f026a22844b6858f036a4dca00ec01115aa1b9428897590e160694074826f013a167400e803d009e471c4a9894312be183c3bf851a803b48440088ad50b3a072c0e384730dca1444bac870b034a03a4137801d020612fc14d912b0cc210240f185f50abe180a081cb4125f61bf207fc0ff032902563bb81fa8023117469a845d0b3a025408280410372133420584730a22047c30e860901d2069401a847f020600440a98386820b06e4239845d0a22047c04a861d0b3a02d40ce81050cba13520dcc47308ba144404a859d09fd067622e859d03021a8c08182f726f502562ce845d016a11cc2888095023e) (ReplayFast.packedGroup 6 0x11ac30584a50046019c76e8d831b02361c6c2809b02a604d408d8451094a04ec76d809702be595c441837d1de216a41ed81c703963b940d180e3000242f4771413b88ee0364aae81993001019e23b8153026a046c1bc80d92aba0664bf9806900ce02c417183c316b20c1207ec50b08d6182c22d8093008203f4b6b842f0f8a211c051862507e104d609a8293015e120c0818133094a004400e813b16b25f5425b8f6305a20bbc0a494552b265d9423d8153029b0e0c0cc82e28293102cb3b847b2aba0e0a09dc483079659dc210929b015a198c0cf9456826b040c23a81350cca4ee420584ef003a1c3402088ed09f904d6081801d0e1a116c24280110a8612942858671092a085c443884b003a1c34242832509dd04ce00e825504de3d5a082d66d003a36dc6d78da112623662000c40d0012000416341039dca00747768453094a3bac0c485bd07d2213c2c085ac813f1fbc12540018002027a078cc8d12260b12074c43b068500fe30a82890bb60a3200ec66f007e00743398494803b00fc27e803f01d211c4344801d0cae1c2403d84ee81d300fc384862708aa010400e86570022150c32a84fd0426046c2d285230a1e0b8436a407b881e1cfa01fc6730136117c00884770cde14ac01f811b079601ec7778ef11dd23b942818eea80f719bc01f811b079659dc94d82852d1219cc04d845f002211dc295801d0082115403d80e91eca3d7c7b485031d3503a623b866f007e046cb4483cb2cee1084b3680ad0b4a102c35a826b08f612942708331022501ee00e80110d3e092201fc673003a0044292807b033200fc47a80f1067203a41248f971efa3dc438984a70b1a0d6c91940e98a1603a2078c5251de23ba47708ed92ab20f8c21a407b88a21494337801d002201ec7778ee91db63b94235809702be129c35f94c480f70044b3285250ce600741c180e91f2e3df479784a70b1a01ec25e40e9808219bc074835f1f0503a633784a70b0e539415b88830816106420688671f3606cc7b9403f88ee117c00e819902e203a4565401d8022007401f8ee90a863d046d48dab0ce6026c23b8277087e01447c380f11e320b547be84a70b1a01ec25e8f2f033255740a69471128e54ca078c03f00223df401f8011003a3d046d48dab0a86026c23b80511f0e3ba40b18673087e117c2c6807b24420fd47978509033205340a880fe80f710647c8405184ee063408a403f8022117c339803f0826111c28985150cde1d8402897e10666574432a85270795014601f845f082619bc2848673003a3b747a48f4708aa148c79c403f8ce6007401f8f491e7e16247388f3d0a1636546c88edd0ca610641c281032b4e3cea01fc66f08be19cc08d8051007e18d407f807b00d603c203dc67300f6046c01f9765020a0fdc099410582361624285813302063d3c02e8f8280f719cc7d1811b00a218ec33982771eb611ac778850b08a20a2412a86152c4e42e43dd81cd282644a4790405184ee19cc22f81050cde1914b1f811b0c12186c228803f02a201447788f5b1f46010403d412d84aa0dca028c1790236142c2c4813300820de40288f9b1eb23cd40968255167a0aec0be972680a31624285845108d61d3402e885f22623d5442a805100d658c47a6413382663bba082c6730cde046c0828eef1de204ce02e8ede820b19cc337845f0022046c01f809b08ee14ac31980ff006a17242e385bb04ee0414099819928ea561c05882fd052d04ce2c4850b06f2100c0998f9b1eb23c7c096825502fa2cf2099c74d00ba3c440be82d5168e0e8415282e516a9041602084511b823d6c7d1947500f70954b1383791ce500fe24a81050e1100763398011003a3bc4774866f00f63bba00ec03f003a04ec24a401d8022007401f80b708b204d410787bb10ce0b0432381db047e11dc22f809b0a563d6c7a98f5508d61d342c4823106c630b40c3848f11ea5d9460b403f807e0074133866f0e12046c7cd8459026a028c3df884b0e12117c0088f950a1617041aa812d0e3101ee1bf8ede803b117c008801d08261424337807b0c4e150c384845508d60ae427e407b83b6117c00e8413087a08fc33785a52fda129428a873d002219cc1e581e50dca102c03d8eeb1dde3ba41cf8ef104b61d3461c8779092501ee1e5840b03b608fc337807a803b00740ed86571dc219bc1e5840b047e01ee099807a803b19cc337801d092a1c2409dc0110a860dfc27e401d88ee026c0ed845f003a3bac2e080110cde08fc1cf82650ce63bbc7748ef10a561d345f1863f1865007622a8271003a00447c8866f1f2a04ec035955d1efa1ad41d9401d88aa076c337823f031619bc205801d0ce60f2c0a4401d8816115420c801c8277076c1cd823f0cde004409d9765031704cc0c5807b10a2046c3e28534831719cc0ed823f0cde04cca31807b02933e74275811a82773e440758f70826f3d6c2758f52826b11dc337815306f20664aae80b10402007cb4a814880f719cc22f809b002211dc295826703b60f2c2d2840b026a3e547d1807b17b6162c7c1413584ce11540208093026a08c42e0946317ba2f8c9d0884b0c661924325936f023d04d60088f911f3a1d34648858b1efd04ce3398267002219bc09a8637026e04cc0c3818b0276046a0c5c45500820de405183e10f763e447ce8867028f11ac1b1413b8cde))))) (q (q (q (ReplayFast.packedGroup 6 0x28a00fc02700225994032837908b200fc23b803902fa024403c804d05aa12c407c80f5003e02fc161812b2ffa02b494d8f63278a0f740c381b70a3e16ec04b809f1f063ddc2c382cc813f11ac01380112cca019422c813301263a4204bc01d1e663e7c7ba809f027901e601f8065004e116400d801d00f236cc7a282c1026a3e7a03cc06500f2019401f817d003a009c22c801b01261f0c3dd880d2dae025ca188f471b2604d204bc0650266007413e82a90e710246032802706f2004400e8f93012e3d0439d80910f85025e0088f2f1b5200fc0be80272cca01941bc845908ee00e402682d501f203d400f80bf02565ff4056929b1ec6061c28f8f95027a027c7b84091802200747c98065004e11641694079808229ba013c01b003a3e2c03c87c30b02009a03cc01d00ca010400d8f510236369c6d28f8b007e11dc5378153026a05347b1403f803601940998011003a115401f8f931f163d5c78e850b282603bc3dd8589296e019e7d086711f3d00fe01f8067003601940998f512c3a3d52033c03f00ca010422a801b0266183c03380a30f861eec3df8581253e212c048807900d623d4aae818729723e24a208f308123019422a801b01260044b1c81071f1101e6a5c8f7280cf183c01f80650082006c0998163009e3e240cc96c5126223d4106403f80ca010400d81331e2e3c443078f1b12624b2c78a88bb00d61f14537955d06f1006e03280410122025c00d8f110c1e053c2de8f1a803701e404d80390036019c23b801108ba00fc14980a7006a1694b8e80af2d1201940998d991eb64b3c06b831280f300d41e5840b007e02bc149801b0122019409980390c1e0104082969300f1006e01c801d007e02bc23b867108ba026c2d2829302fe5c7401a801b0e8219e435d8432812300fc04b845d0072004400e8db31b6e3c7433880af0b4a0a4c0bf80912e3a152c96789131f02070c57d40918072007404b8f1d030636dc6d9803f08ba11dc2d28f630a960c54171812b1f020cc457d403f803a025c0488f1d08ba11dc01c80110b4a0f2c0bf971d0a96102c28980e30bda00fc9478112829f019409981570f5502460a880650266055c0488151029e019422d809708ba04cc049803900223e4478d846b0b4a05fca86415788160f2a0a8c0651eb23e6cb94804111d9053e3059770807f019400e8f571f3e3e6401f8f748293169423b80b104020c5c37483b503020b6204bc06502660074b4483cb009e102c210847b28da12ac1428f811e9e4ec47bf40658072019404b8ef1029255f4773414980223ba400e8eed08ae025c778806502923b6476f860f013216a41ed814f1db605640ab9441030e23d4771941502a1055e00e8eed08ae0044774929f02a3220cab18ee4829f06640b9409782923b6400e8eed1dbe183c12b809900223ba404b8ee708ae1c3ca1588b1116e50549638ee3276601ac0ac955d1db5025e01c801d1dda01940a48ed91dbe16941e5971108163b9438584532d9251a2032c1491db23b7c04b8ef100ca5a247708ed900223ba400e8eed1db614a428780c1065e05049e4836c80cb3b8400e8eed1de21c4412b80111dd23b9c22b850b02ca16242118064812f053c0a88096829f054476d8ee1003a3bb40088ee91dce115c2858717003a3bb476f825701320044774819911ea3b8c232950b029d054677081491db23b7c0088ee90a1e0304197815702821fb440683a9029f19c477741499dbe007477681491dca3bac0c4967f276105260a88ee708ba3b7c0a484770072057c0b08edb0702053a0b0cedf003a3bb40a88ee71dc6114c0af870b00223ba4232850f0a71057e01c85a52e3905467728edf003a3bb477594b925ce0c920a4c01d1dda00cc0268edd08a612e4775405b80b6539209acf63052602bc1684107a82a3e42081c50b0a5d000e38b860b08b257343168003116103f622880110f861eec2c096d727c20922071c01d0ce9019e2d1957a807300e40818067026a1294008845d0082115407e826f020e56ec23d88470b4a038cb4481d500523e54bb89718805356ec4238455012600a4b69870b0a121462071c0670206129407e826f020e1694add884708aa010422e8039026a00442a187090c1600a4b8c870b01c5041e01c840d090a102c1e5806681fb00747c08039002200747c981351f3e040c252840d2b76211c42988c91f3100e600e80391eea04d47bb860b00223dc4235810308b61a240498067094a5a241e58f290816143c08340398206019c09a84a5003a03f4205804102aa47ac23d814902a2058435a96890caa1c2401c81df03ed05467b4976b1ec905260818067003a1c3474b96890d6903f6af0806681c7575436a4097ad123b6a001c45700065b5a033c13502361294008801d08a2019c7cf8f951dde0104137809701461f04963942f1f05025e3848eef0236058c1bc813b1e3d019e09a811b003a019c776870d096e038c008801d00ce3e4c23581350236142c77680411b6a36c43868451094a3e042c3942f070a0e544418f7508163a4a033c4b700ce182c00880fd1dd211ac0038135023600447748451094a04ec76d8097298a3b9207ec067094a04d408d801104de03f4b038f9080cf04d408d8011096e019c774854301c704ec1bc406788d604d408d850b08a2019c003809304de3a442de84ee80cf) (ReplayFast.packedGroup 6 0x18c17c82f506020bfc0058011275e04a496c840b0c020864048839700c2130cbf5869480c301042538057020611ec133846e80170054af280110122004460884b700820054af284192b76213443e806700161a3c2a981630205002e20c95bb109a21f400a95e505fe004426b82ed00da1bd400586ed00c2566cb21848f1145002e20c95bb109a1f5c4238853002216a433885e70bb652342638d410016139c1ae406d883256ec426887d0082161c08184c50b7234e40b185a90df9019e00895e500e200fc33590d90b7219c437c405782ba0044354872d0e560e143644015802a018c10f92d8807319cc3974015802a00e410f82ed05fe023c20f801109ae5e1437686eb0cfa048200ac039043e018c17682ff00e200440338015011a001c019804b00ae02ac04b928f09ae19fc348853100da1744375845f007e1cbc03b86030dea10640814077895201dc69284f91a91025eafb8091012e19c4376809f0956138a055c063043e023402580070656004401c82ed05fe117490f83490a96135c03c81810e6a0a040e84057802a019c01c815300ae4ffc9dc4057800e015c30881630c05015e033801500c6087c046804b0066001c008803905da0bfc038805709ae14c4036845f007e058c2ff864f0df6106413995bc80af57dc04b86710dda015a04bc5e50cfa1bac02bcc1109c500560338011022e005401c821f044e0bfc20f808309ae02ac04b8153000e02cc02b8090816711742c8854a80af001c20f840b002202fc06183db0166015c86c858b0df1015e0b1805681875efcc2040bf82a6001c20f8011038e061c05f90d90cd613146088cc10552306205fc1630dea3a643474097802a020c05580bf083e102c0338011022e00e417f80c3012e1174a8286712bcd030e00a80830156107c033803905fe033422e95050b22033c2a583490d2206045bf80c2819b005404180ab017e004420f840b022e025e0038041182256ec42687d701ba05ac37986ef0dea14f434740678b5206dc0de92d7012e019a059c0110082115460895bb29762134365887d0a0e1b640b68521080e0e1437c4097807200442d2800705fe052cafb80910b52087c031848f011a012c04b8b75013e058c86c866b1822562204fc6fd1822566a04bc5cf0cde577a048c02d0c2211a421283850a6d019e0de80070b524b5c2d285850022005401c821f00c6123c2468489011a012c033807f16ea00b430886031ce2142c91484a908060784592407f8b9e18cc1d2811e80cf001c02783df1822566c3014015843e018c00a808d091e087c03f806700220bfc00a95f109ae018c046809d05f206b411182ed012206140dd809f0dda025a04fc0152be219c433995df01520e443974097aa3e260c25f853a8123102c084809d038e4e8c1438365009e0f6c059816a80cf0054033407f8b4a112421c80150072087c11382230a960d2403381bb15b2024403f8643054101fe00a931d00fd024600a86b70e6e01fe054820b0e5d01e635786ea80cf0be417682f50602508a01cc067083e087c113822300c60be417f801125b212dc032845d0b4a179423a866f271e196c28b81ad00f2022403f81c700721cbc05480ab0b22047a03fc53f0376060408f827f054101e600a8083023e14fc0e2406780c64ebc25b93b908ea019490f85e480cb1a4433e84ba80531034014403f816e16d201cc2ff00de082c025804d0215009e2078027000e10ac00285d50db200442f384c50b16169401c836900fe4b4426f85c11aa100e66988d55156a121c9b5830709a1009e00380cd0bc500760088248801f001c002c0bb0007001427e8005000e0074386826f0022150c307803f0cae003c3328003092a176416d4003803a00140078665007e195c386800704de00442a180030ce21c22007c005003a1c34003860f007e195c00781f70c7a1f0c2c0826f004d003e22e8005007e195c003801d0e1a09bc0088543007220ec36a86b50a1e0cbc08881410082003cb918274807f0074002870d000e09bc01c803f0cca1694b88870b0082121426484ee807f0074002870d007e1254307800704de00442a1942b116e4b1c1be84a7090900fe00e80050e1a001c13780110a8600e4abe866508c6007400280392afa199401f870d2c96194c1458484807f001400e870d0c1e001c137845b06f2010405187c30b02009e96584ee80375ff40c7929a800b001401f801b003f11dc09d97f3033205c41718f6280370014032802708b200fc09980930022007436986830d9e36dcb368dab1b32183c6d09415116250ac6e085a9033203640b881c706ee2eda002c065004e1164008801d06f259940028db72cda36ac6cc8da108ca0d62002c027002201941bc80051ea63c9400d8f4b003e161c7a7401f9b2e00747ab8027007e0194099801f26d23d6a00fc17d0b520f6c0e38b6b0396068c15982ab259e2c9c10d8b4c80370014032802706f200747ab834500f23d6413f8d9700223d4c01f801b02660a4c7b180af138a0bbc00f8f5b0e8a04dc41a85bf1e7216ecb39401f803a3d5c03c80d0800b0194013837908b204cc008801d003e02447c98f331d2e0cbc00283d300cd024600f8065004e0de430784590266010405187c30f761604406929f01221c5c09c862f0b7a3cc2048d4b91ec901e6032802708b204cc049804101fa)) (q (ReplayFast.packedGroup 6 0x29424f83192ef5002e0058537004e58cc007400b8016009c009800f2c661b9a009c66f0019002e013800f2c6617340088013000e19ac34086690aa6003c285858700821064005839502ce015c03985948027009c0bf85a500220034003845f000a19cc298806125f6148417386810aa601bc070874e801b00e4013800d07f2109cb14800f0092004c00885a502fe04a4030867100a64bec05281c5077e0f642e98123047a5cca009c00d095e001c02085d500da003401c9629243e003a006c07d001a009c003800f0b4a05fc094801525f61a940378079292e294c00992d880fb003401c8610801b00e4013841901021c1c2de801121b2001c0208355109e211c03e92b710a602ec001803f2c6619ac561800d03d619c426180670bed020620c8027001e0124003800b0082115490f80110b4a05fc094853325f601bc385897b15f612941f5884f108e4adc429807d0e421504382807915861364c0692b280fb010413784c880f3009c2d292fb02fe04a40e283bf06de004406581ad024617b4052406f804e169497d817f025207141df836f0022012422e971d2baa5d644c881ad087a11241878303018a043c1149717292d00f620f80028073001c01c803d000a09bc22c802700de19442e180790e3a057410793db03fa1f0c252840b256e03da03cc027244e12942a884f680e7009c0be81290092031cb7e977b066e553c0cb8aab284501be037801104de002c0398077899611bc3268411070901ce25380270252012429285c329c24e2c427815302ce015c2c097f1018e5bf4913977b286e066c0cb8b592e1a2aaca1181cb0bc216a474d406fac66009a01ec03904de1494013803d2c3658cc09280671a120f942cb84f4807b149401e800500cf0824013403d807209bc00280110a4a009cb19812501220f942cd4039804e12bc3928729002215041c287052c660012013c011004e001a016c671087d009e002802d007200f437a86ef0de60e14347841f0b0e009c25b8c110c06106469185a9119a027a016c03d0072009c033802d0832597412a854880cf058c0209229020609bc1338419093a39c4048866f080900f60138611007a009c0b580390832011434a88ed0cde1c1a01ec02700cd00e601c803d00de19bc257406f8bea13d400385bd04de4dda01ec027007a019e19f803e807b155c2fa8007007a058c2ea806309ed00a6205802880c71164096404384de0d0201cc0272c5100a62c2832d0921009e0138043000e018c01c80bb0082000c90f806700521754036c681071613d2014c5a500821174255806d09e200a429b406d8b4a010422e84190992166c032870b02a627aa033c5ff0c06079c2fa4039804e001c03180410086004403386f50b4a180c05d8003243e19c434786fd0bea58e401c84c9109a054c385887d024e1532033c00508ea010422e85a5243e124420580650d0213d449884f680cb1154255946908f6213c02785812baa1b4428b406388aa00442a086fb00c6127405d8003095e487c33884ab0e361c14251884d10fa16e2031c5410a3a127422a80bb000612bc90f871b0b261c12021c00704de02d2013c00f0086001c22a85a5243e009c27a85371492103442887c500c639c408a86bd0b05018e003845504ce0964050972b0b05009e337921f00c601943738673004d0196021800708aa00440328681099612ac20c871b04b619cc36c856480cb03ac23786510b261c6a031c5a50cde487c021800708aa004422e8115064601940338063117e1ef442480a11492478a033c5e70dae0d5c2ef83c70dc1019600386c9054e165404a83c70aa5018e207829f09ee1af434b404380221bd4007921f0bea19bc34786030bfe232442d88c7053e15a201cc26f0b3500ae29085e301d6133a00cc68109ea194402185d48017002c00ac0152bca006420c840d0a6d006603080152bca0bfc00884d70b4a117422a806305da00e4015801903a6086411081d70112045c032806700da1294bba95bb10a21f1403994ad00de013c10786b280df169422e95d52e5615ec03740738c9e180cbf5856880df53ac39e872f04fa5e2a036c2f50602152cb3d854c80cf0b5c13c834b01b501960a981810e6a11ec0fe84ab0c9e170430140398b4a004403182f905ea0c0417f8067035a019430081c50392054c0c08b810e6a00e40fe406580ce018400a806300ca0604039822b00de020c03640738302054c00a95e505fe004426b85a508ba0bb4043823906561cd428c81fd0a8e01e4397864303a101be0a9845500820054af2806f0e6a11ec05184ab0f7e1a3c3278b4b0c0501be0a9806300de093c0fe85bb0416005c073803080df0814baf807c80cb0bfc00882f9035a01842d2801500c6071c03780770102021c115807300ca082c102863f165501ce2d282f905da0bd418082ff15aa02cc10a406585f201840328073074e12ec224868c80e7018c33f849b0ba200c403980a90cde1cba040c5a500c60bfc9dc808d08824ffca22820280ef018c041808100ed019e03080150b4a1174031809d02ea5414aea80650d7212ec24d93030062012c0338203010601de115806da77211d414c4067802a579417f801109ae16940e5897b06f6137439a87310ba21cbc141978a80c31694008806305f20bfc0bf812925b2071410c83970359002e22a80152bca) (q (ReplayFast.packedGroup 6 0x3a455c8399201e0f64065413d88a600ec20d96bf108e214c20a90030102175c80585bd046a4e82091c5ef0af604f416a804d002212c480483d7200602042eb8123201504f60be85ee827724b4045413981fe036432f8674826f123cbbe4133a78a0222045c08b026640dc80295bf000904d617682eb052d022e8028133206e00142de809d050a022c818807d1bc6379412b860f2762508420581011f91027603e805f013901c69e28070826740140459031002219cc819903b00ba19bc81c408b800a022c81b81332b7e4012045c13308ba1694054808b079104ce22e85a50152102c03e8de31bca017c01e809d2046001409990370cde40e4802807b04a240540288ff282670a14693410180be012404b809d011a0c9c0014057807a015a045c07d00221694337810101f1000e0458002811b023400140898112000a047c08f000504be0978002825b08ec0014085810a000a041c083000504a6094800280930124001404b8096000a02fc05f00050426178810881e34bac078412b88ae0982000c451000103ceb8a80f28223162c08840e3881a0772062c0c501c501ce11a8072824f170c0f44125aea61ab2091c235115d022e02f808a811b017c046408980be0222058c0b11d5104860588ea6823f02c472a408180d60204204411d81623a8208dc04d02f5043e03e810e81ab01ac03e80d4822b009c32f81148203040401540f980fa19bc05880f9021e01bca2a4115804e00ac035807d0cc60356063840909160cc406a40a58e9a029200ac15b0029029e23580a682030cc4087402583020094b8840d980fa0364085407f820210c200fc0112275002e005807e800f007c00341138292001a088c3b7000d043e089800681d3002c074410b886e001a07fc0ff000d04261688006820f04d400341058796001a028c00b00a103f6123800681f3138400340f78966001a077c245000d039e36e800681c7147c00340e1889e001a06fc00b04510376005821481b7557400340d983fe001a06bc00b04a50356005956a81a3530400340cdad12001a065cf63000d031ebfa8006818b580400340c3affa001a05fc291000d02d6b848006816359b400340afa8b2001a056d677000d02ae3a4800681534a7400340a7abf2001a052d131000d028e00581c0813f02bc003409da5aa001a04dc00b0239017e02f80068063002c0184097815a001a04ad29b000d02460cf8006810f068c003408188fa001a03ec477000d01ae035800680f315740fd4077a0b240bc1b3901080e301c4003407382de595200dc007001611dc00d40719d1e4f2c21b406f8772001a036cae515c613945704069800e01a410d929a80cf002c00383cd049a02c202cc007261a4a6a029c44500a61de43b9877f1a3d014e02987770efa35ea029cd1b0ede3472002d03500ce39c4008925f000a19bc339926924d60dfc8fb4005800e004492f80592d12463428780671ce2099c049926708b65d4c002805524d1001600392670022497c02c9689231a143c002817f0b4a019c738826708ee3ad47598f6302560b8c0e5818707b2486c02991f6800b44f4002800700b25a248c6801124be019c73882672812061c1f64067800e016423b80112d12497c8c68067227a013c03692670ce619bc935926901be486c22191f680db001c22d826f25a6061c9d3800480cf47dc0038eb51d6601642d2845500ce499c1378477079659dc05681872ffa4a6c020817f2d124634008925f0a1e102c30780530f56486c2dd815507ba3d8c190837480cf001c02c9689231a004492f850f0ce619bc93591f70a4649a2030c37f0cde49a202cd03524ae0164030825523ed0186003801124be19cc9358589008211642858eb501de44f400f918d02ba028c3dd866f24d2589c8fb4059800e495c02c921b0022497c2858eb51d66499c137806124d204d489e80ef0b1219c4935406184de016490d84590126004492f850b2dae11aca8587bb0e1e02eca09926b000644f42d485aa80b3001c23b8eb502ce016489e801f231a00548fb405984d61164008925f0ab61f0496382db24d619cc0fc926680af17f4003405382b60cbc088813e807f001ca9f85b32b6a03fa01cc00b0ed21bfc16f402b91ea001a013d46d000d0076ba997a923a5006692e9143239a49bc9879192802709b492d400d801a004c0038191000e002c02c82f28027004c0074015800e097c06a4013800e120c9dc86710cde102c21f801325360a1400c91eb0492001400a9207240a47d4388855e8033002c003801325360a14241845d0ce210fc14980a72772102c01a85a50cde02ec0018015240e39f4137831303de09f200ac0070082115412a80151d924a0c0f78176802b001c9d897eb1d9a07bc8ec4013800e120cb3b93b8801f001c3378483209240249dc860f04ae411c205940b27625934001400d802240f40038ebf0cde49cc93880bb000607bc92a91fd057a473a005c09b000f003c006866f001600542078013000e01040138071007e00640158067024a0072015c011001a19bc0098071007e19cc2ea846d0072155a00cc011001a001c22a800b07e60054339866f0056006425386d9081e096c03b401d87ca040c7fc801c8073017427b40158026002c1f9800709ea004404840138b4a009c0078049001a19cc008817f0252018497d806f0e7a) (ReplayFast.packedGroup 6 0x213443e884710ce214c94f862324ea466c92d927b248e01c42bf850f0b364ec42dc8465158615b40ad875302850076001840b013a0a1400e40138006102c04e828500260076720903e8027000c205805f01b60104009803b22ca23b48cb4013816e017c06d807d012e061c001840b002604a4024808900d2030c31180351d8a496c2bf801d015d00ee05b805f01b601f404b81870006102c00981290092022403484a50186188c01a8001006e39ec8f980cb003b026400e40378082183c00a94d524463b040be80f28027114c311801305d20034000838f00824b4c01b9144800701f402f8097030e036c05b84530c4600fc001801305d200ec006850f0002238c1c74003807e01f402f80970122036c061809d006a014402e809900962524001808d018e045c19397671bd252b472c405d80fa017c04b818701b602dc04e805d23aa15bc900405d850a114c311800d00020174a70884f2d764594969900680bb45649698ff480a302dc8a48e45017e448404c856f222500fe0248129000500ee03e805f012e024404e80b7006a004c72280bf224204bc04c808f222608b4093401d817612ac25286230082102c00e81fd02a600bc0b4803791da4482017c0490252022407a8069063608f2016c03500fa2d6425b8109015d009e05d8021802200d403e802d0c8e009c6f98021208e402c30a8289005e19cc829805d06fe4ff481f8e71117e033402888071fca0ea480d402fa0161854323803b0002413c05687aa804f009c016803b083a00bc000976b20560d9c806402f805a107432380270ce601dc01780730db2022a017c03500fa039c813900308d61d3402e837f0612409405c8ff1117e014440383a9202500ae0848e96804f009c035802d0c8e00ba013c02b005a191c01385a501f20cc4087402788be022c339806b01b601f40618027005600b4323803f01de020407f95ab026a4f1430486ed006e1144ae184a7108e1a9c11a89b3183e4c9cbd14037a07a3f84822850f0b160292016c037022a00dc016807b204a19bc81e80ed108e214c05a4037805a410c01b807b8792041201bc02d20861694035802b021e00bc19880f8805b00b4035802b01b6061c08a90511fd21074b318fd300fa01ac0618027201e48b4062804d1ff900b629280d501160f5cae184a700f6213c426866f0b024b1c01b802c81ab40b404595c3094e213433792c7205619c423040b9a04a03347ee4037a092022c01b812a816b10540454021881602d401040ad8c46021cba940a39f9e40fcad88fe4810f01f4037800f00220004043805f013a012c04c80a301b6030c08593c50602023404480dd02520e4c06794f5091603fa043c0bb053a022ca05903f0e02414203dd04320960f5c8164071a48e496c2629274801f003c0aa800f020a00e613f807d002202b404a80c302164f140e9802f0792012c0448071040a04a4baf402f812a01f40858227012e01bc08797d101a9003e017827f00fa1174008867100ce1494066800d013e0454007804108a6041420580350b4a000410383c9015a027404c828502725b7406585090a2a19e401c874111da014c745402f8a4a0334006809f022a1174338800f0082114c082840b0b4a000418a802f079202b433c8685013a172c14281390a1200e447685bd1d165d5c73c4039800a3a0405c8120801f114c082845d0022000401c800f013e0454338840b006a022c1e480ad013a026414281390196142407380b91bb100e603e845d019a055413f829d08a6041420585a50022000404580e107e603dc03d8113098a119404389e1190200e464385591052153c2c0809d009618ac2dd807080f7412c124900900f6411a070c45d01c2409c80480572b7e411a070c45308ba038404e8057050a400c7ee9013077640b2070c29d08a600eca0587ab221a414480583d51fc900be01a80cb005e0266025809881731194307942721722154b5040ab98ae02e462a40a98cce00e204cc12f025a0222017c10502460f22000c00104de04ec00085ef0af6093c01780bb00fa017c04e804b0216030c037813500e20c0410d822100362c4489980db019d00be0008255049e00bc2f78e85015602ec000402f800202a40178011013102a612a91fe81330954903402f800200bc01a80410bde15ec06581070326058c081840b0836012c0978002805f1b0c6bf8385016100062f7857b049e02a401b80351bf6410404584170022412428585870002032c08382cf07b200bc02283f50ac2054c1d14001a092022c80680991bf237d482a86152c4e0004423902b2b86012c07040a988ba17bc12785a50152048c01b8dfb079202ae01a818100fa02ac2d2845d00be030c0aa80e9063a032a01bc257023604ec12b80fd006e11746ec8dd500fa17bc127813d00be027402b80c3050a402c8018ab9201e036c2d280cb01d206aa09ec13b04ae03f401b802f08a617bcaa4884710a610548018123822a055201bc02f200e0044804812307ae00dc801828f00d6036a091c07d00be025c80581870832598c06d828e81fb095c6e98dd71bb2375409d807d0bde15ec12780fd200e048c080803d2016400c19280090237004480440fd9bb2375422e811b01fa09742d885b72251046e0c1845d05aa01346ec8dd500fa12c4804813d00be0274080803d0236030c142900b2006)))) (q (q (ReplayFast.packedGroup 6 0x4c00a84b5055a04447e680171fc500562538015008a3f340718fc6802b040c2f88394802716342538419008256ec25e884f118e004c081839522fe468c214842d1d39004e0b184b5055a0444880400b800e00440018673004e017c06d845f00ae01f404b818700ce19bc004858d08320124094808900d20364284800b00820e540a9849901921a0c33d80d115f1002e0948049011201a401f801100be036c03e8097030e002436c858d001640b41f390268017129c228807d00be025c0c380c3002200d40058deb209602bc07580991fed002e1d582430b71002620c843f0012416481783ab288e2322004c587094e3a6425e91868007001c0018011006a01f40059041004237e48248df51bf6114402f85870186025c06d81871fce4fbc7e88049025200fc044803d00d2413c81580af00120264a338ffa8017000c005804108aa02ec761801124e600d403e805f013a02dc061809701b60a1493f81872332027c065850f000247fc47198370056451a005c007001602ec02f80db08aa000c0088001002a468409292290132012c0094015894e01040ae82bb08f6161c23c400b800e129c22a804107e22134963800b002a02ec001801100fa017c04b80db030e468474c94e5048200ec88240158006001c005845500024ddc05d805f0132012c06d801380464412005c4a702ba00049ed4007800601f400385bb002a002c75b8019231e022c05d805f012e061c90e8013227d006606d801d0115002e04580bb000e117c008805f01b601f400c804b0015006602f80db00fa117c337810b0602027406193c5026a025c048803501ba022409483930c6603fa00ac0030029001e0018007002b496433780270029001e0038003002201f4228801924c244fc285808b003a025c06d8187231e00044714019806e022c22f80190176015a00cc66f000e009c339845f00fa017c04b81870032450c00b9192803301f402f8097030e0014045845f08a2006400f91410a16148c88f40198022005c8c580fb22f5005eb31802927dd005605b925a800f001c00a8013011602ec03e805f013a012409480c3011219bc9e240158116115400180111d6e39e4758811d1cda19cc12a81cf1d7a1ff40304007811611540018011000e3adc7578e791d620474339850b1d7a04c43378eb8800f013403e8007002619bc037801505aa05f449f82772a66030cae2401580fa19bc037808b005a030c04a8135278a006c00b80bb0111004e003808b0082000c008803500fa498492c91f9231e057400a80631d2e041c93640038026001400986230032000c2de804300a2188c0434051811600d400080bb26ee026472180ca808716f400986230032022c00180350086000405d805f007e026406d840b019607f40ae8e56808700640268013011601f405d805f013a04a406181328033004c0458019003a036a00cc07d0032061c00e80968033000c009826f0082014402a8a5b0f764a7c00c85c322ae510488840198082000c009826f00a2015452d87c30b02188c9bb8043286e4504338801880ab004c4c540518006004c028815d00aa170c8ab40558006059c0ae801308a609bc0498623002200d48c58e5722da142c08380552321014613780bb007e102cba981fc8027014403e8013004e017c04b8091013a0a14061804b013200d402d8129007e02242058069015e5e849d88df280b7014403e80030026009c02f80970122036c0618099002200d402d8069015e372c6e480e7300637aa02dc0510006004c013809d050a017c06d807d012e012c0088089011a06d4205803d01464ec41928dd71ba6400c004900880a301f400184a70026009c02f8097030e036c0258099013a114c008804104de008c25b8051011a102c01e83eb2cba11ec423815d055a219c1d5910080a301f404b809101b6030c311803500d22af405786790d0a1a1c36685cb019e026c63d8c7706e231f42de811709d2391ca568e5e8047010402f80db00fa030c2538011006a04a401f8089081601a41f5847b015e05743618e5b023e35f400440138006004c01180270006142c2c3862300fa017c04b80db030e016c7388325108e219c1d5803b055a014401e80a680b7000c02d8e708047000c00984a729c2213496394e5108e219c01b80230c4601f4013805f012e0eb4028c03b055a045425a403b806a01f402f8049025200fc0618089007a01a411e8109046d004e2538011006a01f400985c3051609a4a70884f108e160494f9437087e16a401b802700be027404b81870076448c0248129007e0224205803d045a01a411e9497251a03dc178832906ea073457d80e5006100eea2093771fc500de06d802d804e017a009c0110026456c06d8ff7003b02ec02f4013894e004403e802700be025c0c38013222a01140ac944127de598c06085c50fd1004e0088e6f006a01f40808ff7081609bc08640038006008405d800388a6188c008803500fa017c04e80b7012e036c14281870122000c205803d0026007402095bb10a21f1401d800108f60284028805d0c1e00b4a6a9196805b188c02f80db003a004405b809d050a01f404b81870006102c01e80130076000423d80350122114cadd88510f8a0284028805d0c1e04a4024800d013e211c061815b006e5c64016920e80bb00d48b28e7b02b6041c8f2403bab76) (ReplayFast.packedGroup 5 0x46fa00aced11c8e01946f9400b8012000c0828027000e055403e805f007a016400880f7018602742d2800a8027102c2e782830026322464192ef09b6139c64a8c7b2c262baa005c40b026a4f1413f80390b9e01d400580138b7a2bcc2e08e972cce4462005d79919065dd426d8c7a8013001c0018105004e19d43b5815500be00f402c807d002203dc061845d013a02a42d280cd000a000407493c504fe00e42e791c900ea326462c80791905001e03e802700be030c04e866f278a000c2d2866f00fa009c02f809701220274066810b0442001c0258089006204a40d794450165001e0018105004e017c01e80590b4a19bc03e810b0602027411080130ce604d4376845d0186033407480110152001c00480532b063a6c1a782dd290e05fc0174007800e000c082802700be00f402c85a50cde01f40858301013a08840098673026a1bb404b81870186117400880a90816033401a863f04f205140c0831f2fda037c28484a50016005400bc00522aa414c91a91aa802b0ff41188fff009e4472005c40b00220094005801504623fdc0279114802b5cc4823400b801639c400a804f224a0dfc8a94015a0160dfc828400b8462002c0458ffd02223fc2005d5bb009e213c88d910f2216231c1a8400780060414013805f007a0164337807d02160c0404e82210026001c0054013806a01f439b86350c7609ec06b400b88ba01f402f80c3019a03a42d286730022041401e80f7013a02a4004807f2b0610fc22580ab17b62f841a68bd68013117403e805f01860334074809d0cde04d43398097036206d417d975901120e84b2380490fc1001e01386730006041404e85a50cde04d4376805f00fa042c110830108ba030c06680e9012e024401e8059002203dc0548285081600d4127863f04f2190c0a2834503020c7cbf6851327e6129406f80cf0d321b040188007073a00cc04183cf056a204442495bb07de022c03680bd06161f4440d82cb0592034c08c85c1164e2c14596400797f22fdc5fd8bf517fa1dcc27280788007004403e80070006117c3398067004e017c04b80db00ae061c07b866f0012002c00980152f4a40a42ba904720a604dc01f4015894e005421f919f2496163420684bc802b129c2c38e992302494c15f94d1028d004e94292511d324142005c0b724f5002600180270022017c06d807d08be19cc02b866f01ee025c0c380070832002405b92752336410c940924700e2143c2c58465246a1b642b391491122224c0248129109221b404495bb0a0a4b7c252821d1145002600384190006009c008805f01b601f422f867300ae19bc04b8187013a0a14004858d0016)) (q (ReplayFast.packedGroup 4 0x27414280cd0a4a00441b084a50002042c0078671001a02c476a85b9056a2054440400b801e3b42002c003004e001c03e805f012e061c061845d002202740548105081616940668525006a002c04f8671001a04e40008509000a00640098017002a162c065812f0132022413e949701e100660038027013a000400180cd0a4a003403e8011020a00f407b805f0186117405485a50036173c13e91c90032322200dc0350132003c75b80ca8027000c013800b0ce2117402f809d020a027c09c8509000e01f404b8091030e030c20580cd006a004c04c800f0196398cbd592351bf5004e013805f0006033403e80970122002c338845d013a041404f81390726001401880c301d2001c0008011007a03dc2d2803504fa076400981ab019500160038027013a000c0058001019a14940068671020a017c01e805900fa004407b80c308ba02a42d2804b010a173c13e800500ea0064393858b23910066641855d193100160018027013a002c003804b04fa04142e780850ce2117402f809f0272142400080cd0a4a003403e8097030e030c00880a90816169401a8005002e0054738858b019603c418c8c4a8017000c08280cd000e055401c8009081600040058e71008e006c00c804f22a256f48a9401b9ce2011c82795bd20a100660fe847b0b86) (q (ReplayFast.packedGroup 1 0x22403494970002006c004400180061694013805f00fa025c0488007000a04a4024817f2f22072c9d1808900d2525c01a80c3064202bc005822d079e) (ReplayFast.packedGroup 0 0x616940138007000a05fc02481290396)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35114 : (runProg 6 (evenMask 217) (s35114,get4 s35114 0) p35114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 41] [4] 0 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h70 h80 h85 h88 h98 h104 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s35114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R (R Z6960 u70 70) u85 85),(R u1 Z3 1)⟩,⟨Z927,Z4374,(R Z7621 u85 85),Z927⟩,⟨Z1801,Z5356,Z1801,Z1801⟩,⟨Z2667,(R Z6095 u70 70),Z2667,Z2667⟩⟩,⟨⟨Z181,Z3732,(R Z7064 u116 116),Z181⟩,⟨(R (R Z1146 u70 70) u85 85),Z4572,Z7842,(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1999 101),Z5481,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2934 121),(R (R Z6436 u85 85) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z522 27),Z3891,Z7183,(R u27 Z522 27)⟩,⟨(R u91 Z1391 91),Z5029,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2244,Z5692,Z2244,Z2244⟩,⟨(R u121 Z3143 121),Z6742,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4220,(R Z7366 u116 116),(R u80 Z713 80)⟩,⟨Z1533,Z5163,Z1533,Z1533⟩,⟨Z2433,(R Z5953 u70 70),Z2433,Z2433⟩,⟨(R Z3288 u56 56),(R Z6866 u108 108),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,(R Z6991 u70 70),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z4420,Z7718,(R u91 Z973 91)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z5388,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R Z2748 u85 85),Z6152,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u8 Z262 8),Z3762,(R (R Z7100 u85 85) u108 108),(R u8 Z262 8)⟩,⟨(R u24 Z1202 24),Z4624,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u121 Z2109 121),Z5511,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2950 57),(R Z6576 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z590 u16 16),Z4096,(R Z7221 u85 85),(R Z590 u16 16)⟩,⟨(R u91 Z1425 91),Z5076,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z5753,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3187,Z6763,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z757 80),Z4258,Z7389,(R u80 Z757 80)⟩,⟨Z1551,Z5190,Z1551,Z1551⟩,⟨(R u80 Z2471 80),Z5996,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u120 Z3308 120),Z6882,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3616,(R Z7024 u70 70),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4480,Z7782,(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1897 101),Z5426,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2793 120),Z6192,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3821,Z7139,(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4676,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z5551,Z2170,Z2170⟩,⟨(R u121 Z2982 121),(R Z6660 u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z643,Z4144,(R Z7276 u108 108),Z643⟩,⟨(R Z1498 u85 85),Z5097,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2365,Z5797,Z2365,Z2365⟩,⟨Z3206,Z6801,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z822 80),Z4292,Z7521,(R u80 Z822 80)⟩,⟨(R u91 Z1586 91),Z5249,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u34 Z2557 34),Z6028,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3376,(R Z6903 u70 70),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,Z7042,(R u65 Z116 65)⟩,⟨Z1104,Z4526,(R Z7824 u108 108),Z1104⟩,⟨(R u101 Z1939 101),Z5457,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2837 120),Z6282,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z488,Z3864,Z7162,Z488⟩,⟨Z1356,Z4944,Z1356,Z1356⟩,⟨Z2227,Z5587,Z2227,Z2227⟩,⟨Z3075,(R Z6720 u70 70),Z3075,Z3075⟩⟩,⟨⟨Z688,Z4180,(R Z7323 u85 85),Z688⟩,⟨Z1514,Z5132,Z1514,Z1514⟩,⟨Z2392,Z5837,Z2392,Z2392⟩,⟨Z3258,Z6833,Z3258,Z3258⟩⟩,⟨⟨Z896,Z4337,(R Z7579 u85 85),Z896⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5325,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2618,(R Z6068 u70 70),Z2618,Z2618⟩,⟨Z3437,(R Z6926 u70 70),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R (R Z6966 u70 70) u85 85),(R u1 Z8 1)⟩,⟨Z932,Z4384,(R Z7626 u85 85),Z932⟩,⟨Z1817,Z5366,Z1817,Z1817⟩,⟨Z2700,Z6101,Z2700,Z2700⟩⟩,⟨⟨(R Z188 u72 72),Z3746,(R Z7082 u85 85),(R Z188 u72 72)⟩,⟨(R u24 Z1152 24),Z4588,Z7847,(R u24 Z1152 24)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5488,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z2938 121),(R Z6446 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4058,Z7187,(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),Z5057,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,Z5710,Z2276,Z2276⟩,⟨Z3155,Z6746,Z3155,Z3155⟩⟩,⟨⟨Z739,Z4228,(R Z7377 u108 108),Z739⟩,⟨Z1539,Z5172,Z1539,Z1539⟩,⟨Z2438,Z5958,Z2438,Z2438⟩,⟨Z3293,(R Z6870 u116 116),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R (R Z7005 u70 70) u116 116),(R u65 Z30 65)⟩,⟨(R u91 Z982 91),Z4436,(R Z7723 u116 116),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),Z5400,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2775 u56 56),(R Z6156 u116 116),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z326,Z3789,(R Z7104 u85 85),Z326⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4644,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2130,Z5529,Z2130,Z2130⟩,⟨(R u57 Z2954 57),Z6592,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z602 80),Z4116,(R Z7241 u108 108),(R u80 Z602 80)⟩,⟨(R u91 Z1429 91),Z5082,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,Z5761,Z2341,Z2341⟩,⟨Z3194,Z6770,Z3194,Z3194⟩⟩,⟨⟨Z764,Z4268,(R Z7393 u116 116),Z764⟩,⟨(R u27 Z1558 27),Z5194,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6010,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3321,(R Z6887 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7028 u70 70),(R u65 Z63 65)⟩,⟨Z1065,Z4490,Z7786,Z1065⟩,⟨(R u101 Z1902 101),Z5432,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2817,Z6222,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),Z3825,Z7143,(R u65 Z441 65)⟩,⟨Z1329,Z4688,Z1329,Z1329⟩,⟨Z2194,Z5559,Z2194,Z2194⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6676 u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z665,Z4152,Z7281,Z665⟩,⟨Z1502,Z5103,Z1502,Z1502⟩,⟨Z2376,Z5804,Z2376,Z2376⟩,⟨Z3210,Z6805,Z3210,Z3210⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4308,(R Z7549 u108 108),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u91 Z1596 91),Z5282,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,(R Z6036 u70 70),Z2585,Z2585⟩,⟨Z3384,(R (R Z6910 u70 70) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7048,(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),Z4536,(R (R Z7828 u108 108) u116 116),(R u24 Z1108 24)⟩,⟨(R u37 Z1971 37),Z5464,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2845,(R Z6350 u85 85),Z2845,Z2845⟩⟩,⟨⟨Z498,Z3874,Z7166,Z498⟩,⟨(R u91 Z1378 91),Z4958,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2231,Z5673,Z2231,Z2231⟩,⟨(R Z3101 u108 108),(R Z6726 u70 70),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z692 u16 16),Z4188,(R Z7330 u85 85),(R Z692 u16 16)⟩,⟨Z1518,Z5137,Z1518,Z1518⟩,⟨Z2406,Z5844,Z2406,Z2406⟩,⟨Z3263,Z6837,Z3263,Z3263⟩⟩,⟨⟨Z905,Z4344,(R (R Z7584 u85 85) u116 116),Z905⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5333,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R Z2644 u116 116),(R Z6080 u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3445,(R Z6930 u70 70),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3546,(R (R Z6970 u70 70) u85 85),(R (R u1 Z18 1) u33 33)⟩,⟨Z936,Z4396,Z7700,Z936⟩,⟨(R u34 Z1822 34),Z5376,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u37 Z2712 37),Z6113,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z193 u72 72),Z3752,Z7089,(R Z193 u72 72)⟩,⟨Z1193,Z4600,Z1193,Z1193⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5493,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z2942 121),Z6514,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4072,(R Z7208 u108 108),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),Z5065,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),Z5727,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3173,(R Z6751 u85 85),Z3173,Z3173⟩⟩,⟨⟨(R Z747 u16 16),Z4242,(R Z7381 u108 108),(R Z747 u16 16)⟩,⟨Z1543,Z5177,Z1543,Z1543⟩,⟨(R Z2458 u16 16),Z5973,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨(R u120 Z3299 120),(R Z6874 u116 116),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R (R Z7016 u70 70) u108 108),(R u65 Z34 65)⟩,⟨(R u24 Z1002 24),Z4448,(R Z7727 u116 116),(R u24 Z1002 24)⟩,⟨(R u101 Z1889 101),Z5405,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2779 u56 56),Z6160,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R Z350 u72 72),Z3810,(R Z7121 u108 108),(R Z350 u72 72)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4652,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2150,Z5539,Z2150,Z2150⟩,⟨(R u121 Z2974 121),(R Z6636 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4126,Z7245,(R Z615 u108 108)⟩,⟨Z1461,Z5088,Z1461,Z1461⟩,⟨Z2350,Z5771,Z2350,Z2350⟩,⟨Z3198,(R Z6775 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z806 80),Z4276,Z7397,(R u80 Z806 80)⟩,⟨(R u27 Z1565 27),Z5206,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2519 121),Z6017,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3337,(R (R Z6894 u70 70) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R (R Z7032 u70 70) u116 116),Z88⟩,⟨(R u24 Z1096 24),Z4504,(R Z7792 u116 116),(R u24 Z1096 24)⟩,⟨(R u37 (R u34 Z1910 34) 37),Z5444,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨(R Z2828 u56 56),Z6250,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z459,Z3841,(R (R Z7154 u108 108) u116 116),Z459⟩,⟨Z1345,Z4704,Z1345,Z1345⟩,⟨(R Z2217 u108 108),Z5570,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6692 u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z670,Z4160,(R Z7287 u116 116),Z670⟩,⟨Z1506,Z5112,Z1506,Z1506⟩,⟨Z2380,Z5817,Z2380,Z2380⟩,⟨Z3232,(R Z6812 u85 85),Z3232,Z3232⟩⟩,⟨⟨(R u1 Z842 1),Z4318,(R Z7553 u116 116),(R u1 Z842 1)⟩,⟨(R u24 Z1621 24),Z5310,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6048 u70 70),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3394,(R Z6914 u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z7052,Z141⟩,⟨Z1112,Z4548,(R Z7833 u116 116),Z1112⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5468,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R Z6386 u116 116),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z506,Z3879,Z7170,Z506⟩,⟨(R u91 Z1382 91),Z5013,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2235,Z5678,Z2235,Z2235⟩,⟨(R u57 Z3106 57),(R Z6730 u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4198,Z7348,(R u80 Z698 80)⟩,⟨Z1524,Z5151,Z1524,Z1524⟩,⟨Z2415,Z5851,Z2415,Z2415⟩,⟨Z3268,Z6851,Z3268,Z3268⟩⟩,⟨⟨Z909,Z4358,(R Z7599 u85 85),Z909⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5338,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2650,(R (R Z6087 u70 70) u116 116),Z2650,Z2650⟩,⟨Z3456,(R Z6950 u70 70),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R Z6987 u70 70),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4410,(R Z7713 u108 108),(R u91 Z964 91)⟩,⟨(R u34 Z1832 34),Z5382,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u101 Z2732 101),Z6134,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3756,Z7093,(R u37 (R u1 Z213 1) 37)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4614,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z5498,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,Z6524,Z2946,Z2946⟩⟩,⟨⟨Z569,Z4082,Z7212,Z569⟩,⟨(R u91 Z1421 91),Z5071,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z5744,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3180,Z6759,Z3180,Z3180⟩⟩,⟨⟨(R u80 Z752 80),Z4250,Z7385,(R u80 Z752 80)⟩,⟨Z1547,Z5182,Z1547,Z1547⟩,⟨(R u104 Z2463 104),(R Z5980 u85 85),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R u120 Z3304 120),(R Z6878 u116 116),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3604,(R (R Z7020 u70 70) u108 108),(R u1 Z38 1)⟩,⟨Z1018,Z4470,(R Z7777 u108 108),Z1018⟩,⟨(R u101 Z1893 101),Z5417,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2788,Z6167,Z2788,Z2788⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3816,Z7125,(R u24 (R u8 Z359 8) 24)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4666,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2166 u108 108),Z5546,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2978 121),(R Z6648 u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z637,Z4134,(R Z7272 u108 108),Z637⟩,⟨Z1483,Z5092,Z1483,Z1483⟩,⟨Z2354,Z5789,Z2354,Z2354⟩,⟨Z3202,(R Z6793 u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z813 80),Z4284,Z7513,(R u80 Z813 80)⟩,⟨(R u27 Z1572 27),Z5215,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,Z6021,Z2537,Z2537⟩,⟨Z3359,(R Z6898 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R Z7036 u70 70),(R u1 Z101 1)⟩,⟨Z1100,Z4516,(R Z7820 u108 108),Z1100⟩,⟨(R u37 Z1914 37),Z5448,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2832,Z6272,Z2832,Z2832⟩⟩,⟨⟨Z478,Z3860,Z7158,Z478⟩,⟨Z1352,Z4726,Z1352,Z1352⟩,⟨Z2222,Z5576,Z2222,Z2222⟩,⟨Z3069,(R Z6714 u70 70),Z3069,Z3069⟩⟩,⟨⟨Z678,Z4168,Z7314,Z678⟩,⟨Z1510,Z5116,Z1510,Z1510⟩,⟨Z2385,Z5822,Z2385,Z2385⟩,⟨Z3240,(R Z6816 u85 85),Z3240,Z3240⟩⟩,⟨⟨(R Z878 u85 85),Z4326,Z7558,(R Z878 u85 85)⟩,⟨(R u80 Z1644 80),Z5317,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2597,(R (R Z6052 u70 70) u85 85),Z2597,Z2597⟩,⟨Z3418,(R (R Z6919 u70 70) u85 85),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z165,Z3722,Z7059,Z165⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4556,(R Z7837 u116 116),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1995 101),Z5474,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2930 121),(R (R Z6424 u85 85) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z510,Z3885,Z7177,Z510⟩,⟨(R u91 Z1387 91),Z5021,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2240,Z5687,Z2240,Z2240⟩,⟨(R u121 Z3136 121),(R Z6735 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z704,Z4208,Z7352,Z704⟩,⟨Z1529,Z5158,Z1529,Z1529⟩,⟨Z2429,Z5867,Z2429,Z2429⟩,⟨Z3276,Z6855,Z3276,Z3276⟩⟩,⟨⟨Z920,Z4366,(R (R Z7615 u85 85) u108 108),Z920⟩,⟨(R Z1787 u33 33),Z5345,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2657,(R Z6091 u70 70),Z2657,Z2657⟩,⟨Z3465,(R (R Z6955 u70 70) u116 116),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3515,(R (R Z6962 u70 70) u85 85),(R u1 Z4 1)⟩,⟨Z929,Z4376,(R Z7622 u85 85),Z929⟩,⟨Z1811,Z5360,Z1811,Z1811⟩,⟨(R Z2670 u56 56),(R Z6096 u70 70),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z182,Z3742,Z7065,Z182⟩,⟨(R (R Z1147 u70 70) u88 88),Z4578,(R Z7843 u116 116),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u101 Z2000 101),Z5482,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),(R Z6438 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z531 27),Z3910,(R Z7184 u116 116),(R u27 Z531 27)⟩,⟨(R u91 Z1392 91),Z5031,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2245,Z5705,Z2245,Z2245⟩,⟨(R u121 Z3144 121),Z6743,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z716,Z4222,Z7367,Z716⟩,⟨Z1536,Z5164,Z1536,Z1536⟩,⟨Z2434,(R Z5954 u70 70),Z2434,Z2434⟩,⟨(R Z3289 u56 56),(R Z6867 u108 108),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R (R Z7002 u70 70) u108 108),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z4424,(R Z7719 u116 116),(R u91 Z977 91)⟩,⟨(R u37 Z1873 37),Z5390,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2753,(R Z6153 u116 116),Z2753,Z2753⟩⟩,⟨⟨Z272,Z3763,(R Z7101 u85 85),Z272⟩,⟨(R u24 Z1203 24),Z4628,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2112,Z5515,Z2112,Z2112⟩,⟨(R u57 Z2951 57),Z6584,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z592 80),Z4100,(R Z7222 u85 85),(R u80 Z592 80)⟩,⟨(R u91 Z1426 91),Z5078,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,Z5754,Z2325,Z2325⟩,⟨Z3188,Z6765,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z758 80),Z4260,Z7390,(R u80 Z758 80)⟩,⟨Z1552,Z5191,Z1552,Z1552⟩,⟨(R u104 Z2475 104),(R Z6004 u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R u120 Z3310 120),Z6883,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7025 u70 70),(R u1 Z43 1)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4484,(R Z7783 u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u101 Z1898 101),Z5428,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2794 120),(R Z6208 u108 108),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3822,Z7140,(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4682,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2171,Z5552,Z2171,Z2171⟩,⟨Z2999,Z6664,Z2999,Z2999⟩⟩,⟨⟨Z644,Z4146,(R Z7277 u108 108),Z644⟩,⟨(R Z1499 u85 85),Z5099,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2367,Z5799,Z2367,Z2367⟩,⟨Z3207,(R Z6802 u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4296,(R Z7532 u108 108),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u91 Z1590 91),Z5251,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u34 Z2560 34),(R Z6030 u70 70),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3378,(R (R Z6904 u70 70) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,Z7044,(R u65 Z117 65)⟩,⟨Z1105,Z4528,(R Z7825 u108 108),Z1105⟩,⟨Z1958,Z5461,Z1958,Z1958⟩,⟨(R u120 Z2839 120),Z6284,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z489,Z3866,(R Z7163 u116 116),Z489⟩,⟨Z1357,Z4945,Z1357,Z1357⟩,⟨Z2228,Z5596,Z2228,Z2228⟩,⟨Z3076,(R Z6722 u70 70),Z3076,Z3076⟩⟩,⟨⟨Z689,Z4182,(R (R Z7325 u85 85) u108 108),Z689⟩,⟨Z1515,Z5133,Z1515,Z1515⟩,⟨Z2401,Z5840,Z2401,Z2401⟩,⟨Z3259,Z6834,Z3259,Z3259⟩⟩,⟨⟨Z898,Z4338,(R (R Z7581 u85 85) u108 108),Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5326,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,(R (R Z6074 u70 70) u108 108),Z2639,Z2639⟩,⟨Z3439,(R Z6927 u70 70),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R (R (R Z6967 u70 70) u85 85) u116 116),(R u1 Z9 1)⟩,⟨Z933,Z4386,(R (R Z7627 u85 85) u116 116),Z933⟩,⟨Z1818,Z5370,Z1818,Z1818⟩,⟨(R u37 Z2703 37),Z6103,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z189 u72 72),Z3747,Z7084,(R Z189 u72 72)⟩,⟨(R u24 Z1154 24),Z4592,Z7848,(R u24 Z1154 24)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5489,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z2939 121),(R Z6448 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4062,(R Z7202 u85 85),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),Z5058,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),Z5714,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3158,Z6747,Z3158,Z3158⟩⟩,⟨⟨Z742,Z4230,(R Z7378 u108 108),Z742⟩,⟨Z1540,Z5173,Z1540,Z1540⟩,⟨Z2441,Z5960,Z2441,Z2441⟩,⟨Z3294,Z6871,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R Z7006 u70 70),(R u65 Z31 65)⟩,⟨Z985,Z4440,Z7724,Z985⟩,⟨(R u37 Z1880 37),Z5401,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2776 u56 56),Z6157,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R Z347 u72 72),Z3792,(R Z7105 u85 85),(R Z347 u72 72)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4646,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u34 Z2132 34),Z5532,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u57 Z2955 57),Z6598,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z603 80),Z4120,Z7242,(R u80 Z603 80)⟩,⟨(R u91 Z1430 91),Z5083,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,Z5763,Z2342,Z2342⟩,⟨Z3195,(R Z6772 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z768,Z4270,(R Z7394 u116 116),Z768⟩,⟨(R u27 Z1559 27),Z5196,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2490 57),Z6012,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3322,(R (R Z6888 u70 70) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7029 u70 70),(R u65 Z64 65)⟩,⟨Z1066,Z4492,(R Z7787 u116 116),Z1066⟩,⟨(R u101 Z1903 101),Z5436,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2823,Z6224,Z2823,Z2823⟩⟩,⟨⟨(R u65 Z443 65),Z3830,Z7144,(R u65 Z443 65)⟩,⟨Z1330,Z4690,Z1330,Z1330⟩,⟨Z2195,Z5566,Z2195,Z2195⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6678,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z666,Z4154,Z7282,Z666⟩,⟨Z1503,Z5106,Z1503,Z1503⟩,⟨Z2377,Z5805,Z2377,Z2377⟩,⟨Z3211,(R Z6807 u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4312,(R Z7550 u108 108),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u91 Z1597 91),Z5283,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6038 u70 70),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3385,(R Z6911 u70 70),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R Z7049 u116 116),(R u65 Z127 65)⟩,⟨(R u24 Z1109 24),Z4542,(R (R Z7829 u108 108) u116 116),(R u24 Z1109 24)⟩,⟨(R u37 Z1972 37),Z5465,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2858,Z6358,Z2858,Z2858⟩⟩,⟨⟨Z499,Z3875,(R Z7167 u116 116),Z499⟩,⟨(R u91 Z1379 91),Z4960,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2232,Z5674,Z2232,Z2232⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z6727 u70 70) u116 116),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z694 u16 16),Z4192,Z7344,(R Z694 u16 16)⟩,⟨Z1519,Z5141,Z1519,Z1519⟩,⟨Z2407,Z5845,Z2407,Z2407⟩,⟨Z3264,Z6838,Z3264,Z3264⟩⟩,⟨⟨Z906,Z4346,(R Z7585 u85 85),Z906⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5334,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R Z2645 u116 116),(R Z6084 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3446,(R Z6931 u70 70),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R Z6983 u70 70),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z4398,Z7702,(R u27 Z941 27)⟩,⟨Z1826,Z5377,Z1826,Z1826⟩,⟨(R u37 Z2714 37),Z6114,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3753,Z7090,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1194,Z4604,Z1194,Z1194⟩,⟨(R u57 Z2067 57),Z5494,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),Z6516,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4074,Z7209,(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z5066,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z5735,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3174,Z6753,Z3174,Z3174⟩⟩,⟨⟨(R Z748 u16 16),Z4244,(R Z7382 u108 108),(R Z748 u16 16)⟩,⟨Z1544,Z5178,Z1544,Z1544⟩,⟨(R (R Z2459 u16 16) u40 40),Z5974,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3300,Z6875,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R Z7017 u70 70) u108 108),Z35⟩,⟨Z1005,Z4460,(R Z7729 u116 116),Z1005⟩,⟨(R u101 Z1890 101),Z5407,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2780 120),Z6162,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z352,Z3811,Z7122,Z352⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4656,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2162,Z5542,Z2162,Z2162⟩,⟨(R u121 Z2975 121),(R (R Z6638 u108 108) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z618,Z4128,Z7247,Z618⟩,⟨Z1469,Z5089,Z1469,Z1469⟩,⟨Z2351,Z5774,Z2351,Z2351⟩,⟨Z3199,Z6776,Z3199,Z3199⟩⟩,⟨⟨(R u80 Z807 80),Z4277,(R Z7492 u85 85),(R u80 Z807 80)⟩,⟨(R u27 Z1566 27),Z5212,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2525 121),Z6018,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3339,(R Z6895 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R (R Z7033 u70 70) u116 116),(R u1 Z89 1)⟩,⟨(R u24 Z1097 24),Z4506,(R Z7793 u116 116),(R u24 Z1097 24)⟩,⟨(R u37 (R u34 Z1911 34) 37),Z5445,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨(R Z2829 u56 56),Z6252,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z471,Z3854,(R Z7155 u108 108),Z471⟩,⟨Z1347,Z4708,Z1347,Z1347⟩,⟨(R Z2219 u108 108),Z5572,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6698 u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z671,Z4162,(R Z7288 u116 116),Z671⟩,⟨Z1507,Z5113,Z1507,Z1507⟩,⟨Z2381,Z5818,Z2381,Z2381⟩,⟨Z3233,(R Z6813 u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u65 Z859 65),Z4320,Z7554,(R u65 Z859 65)⟩,⟨(R Z1629 u16 16),Z5311,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2592 u98 98),(R (R Z6049 u70 70) u85 85),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3412,(R Z6915 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3718,Z7054,(R u8 Z158 8)⟩,⟨Z1114,Z4550,Z7834,Z1114⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5470,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R Z6388 u116 116),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z507,Z3880,Z7171,Z507⟩,⟨(R u91 Z1383 91),Z5014,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2236,Z5679,Z2236,Z2236⟩,⟨(R u57 Z3112 57),Z6731,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4200,(R Z7349 u116 116),(R u80 Z700 80)⟩,⟨Z1525,Z5152,Z1525,Z1525⟩,⟨Z2418,Z5852,Z2418,Z2418⟩,⟨Z3270,(R Z6852 u116 116),Z3270,Z3270⟩⟩,⟨⟨Z910,Z4360,(R (R Z7612 u85 85) u108 108),Z910⟩,⟨Z1765,Z5339,Z1765,Z1765⟩,⟨Z2651,(R (R Z6088 u70 70) u116 116),Z2651,Z2651⟩,⟨Z3458,(R (R Z6952 u70 70) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R (R Z6988 u70 70) u116 116),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4412,(R (R Z7714 u108 108) u116 116),(R u91 Z967 91)⟩,⟨(R u34 Z1833 34),Z5383,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u101 Z2734 101),Z6136,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3757,Z7094,(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4616,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z5506,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),Z6530,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z580,Z4084,Z7213,Z580⟩,⟨(R u91 Z1422 91),Z5072,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z5750,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3181,(R Z6760 u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u80 Z753 80),Z4252,Z7386,(R u80 Z753 80)⟩,⟨Z1548,Z5184,Z1548,Z1548⟩,⟨Z2464,Z5986,Z2464,Z2464⟩,⟨(R u120 Z3305 120),(R Z6879 u116 116),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3613,(R (R Z7021 u70 70) u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1029,Z4472,(R (R Z7778 u108 108) u116 116),Z1029⟩,⟨(R u101 Z1894 101),Z5421,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2790 120),Z6178,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3817,Z7126,(R u24 (R u8 Z365 8) 24)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4668,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5548,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2979 121),(R Z6650 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z639,Z4136,(R Z7273 u108 108),Z639⟩,⟨(R Z1494 u85 85),Z5093,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2355,Z5790,Z2355,Z2355⟩,⟨Z3203,Z6797,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z815 80),Z4286,Z7517,(R u80 Z815 80)⟩,⟨(R u91 Z1580 91),Z5219,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z6022,Z2541,Z2541⟩,⟨Z3372,(R Z6899 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z7037,(R u1 Z103 1)⟩,⟨Z1101,Z4518,(R Z7821 u108 108),Z1101⟩,⟨(R u37 Z1915 37),Z5451,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2833 120),Z6276,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z480,Z3861,(R Z7159 u116 116),Z480⟩,⟨Z1353,Z4728,Z1353,Z1353⟩,⟨Z2224,Z5578,Z2224,Z2224⟩,⟨Z3072,(R Z6715 u70 70),Z3072,Z3072⟩⟩,⟨⟨Z679,Z4170,Z7315,Z679⟩,⟨Z1511,Z5127,Z1511,Z1511⟩,⟨Z2387,Z5829,Z2387,Z2387⟩,⟨Z3245,(R Z6817 u85 85),Z3245,Z3245⟩⟩,⟨⟨Z883,Z4328,Z7560,Z883⟩,⟨(R u80 Z1648 80),Z5320,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2600,(R Z6058 u70 70),Z2600,Z2600⟩,⟨Z3432,(R Z6921 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z175,Z3726,(R Z7061 u108 108),Z175⟩,⟨(R (R Z1143 u85 85) u88 88),Z4560,(R Z7838 u116 116),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),Z5475,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2931 121),(R Z6428 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z511,Z3886,Z7179,Z511⟩,⟨(R u91 Z1388 91),Z5022,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2241,Z5688,Z2241,Z2241⟩,⟨(R u121 Z3137 121),Z6737,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z707,Z4210,(R Z7363 u108 108),Z707⟩,⟨Z1530,Z5159,Z1530,Z1530⟩,⟨Z2430,Z5872,Z2430,Z2430⟩,⟨Z3277,(R Z6863 u108 108),Z3277,Z3277⟩⟩,⟨⟨Z921,Z4368,(R (R Z7617 u85 85) u108 108),Z921⟩,⟨(R Z1788 u33 33),Z5349,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2661,(R Z6092 u70 70),Z2661,Z2661⟩,⟨Z3491,(R Z6956 u70 70),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R (R (R Z6964 u70 70) u85 85) u108 108),(R u1 Z5 1)⟩,⟨Z930,Z4378,(R (R Z7623 u85 85) u116 116),Z930⟩,⟨Z1813,Z5361,Z1813,Z1813⟩,⟨(R Z2672 u56 56),(R Z6098 u70 70),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z183,Z3743,Z7066,Z183⟩,⟨Z1148,Z4580,(R Z7844 u116 116),Z1148⟩,⟨(R u104 Z2042 104),Z5485,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2936 121),(R Z6440 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4052,Z7185,(R u91 Z541 91)⟩,⟨(R u91 Z1393 91),Z5033,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2248,Z5706,Z2248,Z2248⟩,⟨(R u121 Z3149 121),(R Z6744 u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4224,Z7368,(R Z722 u70 70)⟩,⟨Z1537,Z5165,Z1537,Z1537⟩,⟨Z2435,(R Z5955 u70 70),Z2435,Z2435⟩,⟨(R Z3290 u56 56),(R Z6868 u108 108),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,(R Z7003 u70 70),(R u65 Z28 65)⟩,⟨(R u91 Z979 91),Z4428,Z7720,(R u91 Z979 91)⟩,⟨(R u37 Z1875 37),Z5394,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2771,(R Z6154 u116 116),Z2771,Z2771⟩⟩,⟨⟨Z300,Z3783,(R Z7102 u85 85),Z300⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4632,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2117,Z5516,Z2117,Z2117⟩,⟨(R u57 Z2952 57),(R Z6586 u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z593,Z4104,(R (R Z7223 u85 85) u116 116),Z593⟩,⟨(R u91 Z1427 91),Z5079,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z5755,Z2329,Z2329⟩,⟨Z3192,(R Z6766 u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u80 Z759 80),Z4264,Z7391,(R u80 Z759 80)⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6006,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3313,(R Z6884 u70 70),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3620,(R Z7026 u70 70),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1044,Z4486,Z7784,Z1044⟩,⟨(R u101 Z1899 101),Z5429,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,Z6212,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R Z7141 u116 116),(R u65 Z434 65)⟩,⟨Z1307,Z4684,Z1307,Z1307⟩,⟨Z2175,Z5557,Z2175,Z2175⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6668,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z645,Z4148,(R Z7279 u116 116),Z645⟩,⟨Z1500,Z5100,Z1500,Z1500⟩,⟨Z2368,Z5800,Z2368,Z2368⟩,⟨Z3208,Z6803,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4302,(R Z7546 u108 108),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u91 Z1591 91),Z5255,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2563,(R Z6032 u70 70),Z2563,Z2563⟩,⟨Z3380,(R Z6906 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R Z7046 u108 108),(R u65 Z118 65)⟩,⟨(R u24 Z1106 24),Z4530,(R Z7826 u108 108),(R u24 Z1106 24)⟩,⟨(R u37 Z1969 37),Z5462,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2840 120),Z6290,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z492,Z3868,Z7164,Z492⟩,⟨(R u27 Z1372 27),Z4949,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2229,Z5606,Z2229,Z2229⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z6724 u70 70) u108 108),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z690,Z4184,(R Z7326 u85 85),Z690⟩,⟨Z1516,Z5135,Z1516,Z1516⟩,⟨Z2403,Z5841,Z2403,Z2403⟩,⟨Z3260,(R Z6835 u116 116),Z3260,Z3260⟩⟩,⟨⟨Z901,Z4340,(R Z7582 u85 85),Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5328,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2641 u116 116),(R (R Z6076 u70 70) u108 108),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3441,(R (R Z6928 u70 70) u116 116),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3524,(R (R Z6968 u70 70) u85 85),(R u1 Z10 1)⟩,⟨Z934,Z4388,(R (R Z7629 u85 85) u116 116),Z934⟩,⟨(R u34 Z1820 34),Z5371,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u37 Z2706 37),Z6105,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z190 u72 72),Z3749,Z7086,(R Z190 u72 72)⟩,⟨(R u24 Z1158 24),Z4594,(R Z7850 u116 116),(R u24 Z1158 24)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5491,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z2940 121),(R Z6508 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4064,Z7204,(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z5061,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),Z5718,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3166,Z6748,Z3166,Z3166⟩⟩,⟨⟨Z744,Z4232,(R (R Z7379 u108 108) u116 116),Z744⟩,⟨Z1541,Z5175,Z1541,Z1541⟩,⟨Z2447,Z5966,Z2447,Z2447⟩,⟨(R u120 Z3295 120),Z6872,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7007 u70 70),(R u65 Z32 65)⟩,⟨Z989,Z4444,Z7725,Z989⟩,⟨(R u37 Z1885 37),Z5402,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2777 u56 56),Z6158,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R Z348 u72 72),Z3793,(R Z7106 u85 85),(R Z348 u72 72)⟩,⟨(R u24 Z1212 24),Z4648,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u34 Z2135 34),Z5536,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 Z2956 57),(R Z6629 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z605,Z4122,Z7243,Z605⟩,⟨Z1447,Z5085,Z1447,Z1447⟩,⟨Z2345,Z5765,Z2345,Z2345⟩,⟨Z3196,Z6773,Z3196,Z3196⟩⟩,⟨⟨Z776,Z4272,Z7395,Z776⟩,⟨(R u27 Z1560 27),Z5199,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2499 57),(R Z6014 u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3325,(R Z6890 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R Z7030 u70 70),(R u65 Z69 65)⟩,⟨Z1067,Z4496,Z7790,Z1067⟩,⟨(R u101 Z1904 101),Z5441,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2824,Z6232,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z450 65),Z3835,(R Z7152 u108 108),(R u65 Z450 65)⟩,⟨Z1331,Z4692,Z1331,Z1331⟩,⟨Z2207,Z5567,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6680,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z668,Z4156,(R Z7283 u116 116),Z668⟩,⟨Z1504,Z5108,Z1504,Z1504⟩,⟨Z2378,Z5814,Z2378,Z2378⟩,⟨Z3219,(R Z6809 u85 85),Z3219,Z3219⟩⟩,⟨⟨Z830,Z4314,(R Z7551 u108 108),Z830⟩,⟨(R u91 Z1598 91),Z5292,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2589 u116 116),(R Z6040 u70 70),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3388,(R Z6912 u70 70),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3699,Z7050,(R u65 Z130 65)⟩,⟨(R u24 Z1110 24),Z4544,(R Z7830 u108 108),(R u24 Z1110 24)⟩,⟨(R u37 Z1973 37),Z5466,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2887 120),(R Z6376 u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z501,Z3876,(R Z7168 u116 116),Z501⟩,⟨(R u91 Z1380 91),Z4963,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2233,Z5675,Z2233,Z2233⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z6728 u70 70),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R Z695 u16 16),Z4194,(R Z7346 u108 108),(R Z695 u16 16)⟩,⟨Z1520,Z5148,Z1520,Z1520⟩,⟨Z2408,Z5846,Z2408,Z2408⟩,⟨Z3265,(R Z6849 u108 108),Z3265,Z3265⟩⟩,⟨⟨Z907,Z4348,(R Z7586 u85 85),Z907⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5335,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2646,(R (R Z6085 u70 70) u116 116),Z2646,Z2646⟩,⟨Z3447,(R (R Z6946 u70 70) u85 85),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R (R Z6985 u70 70) u108 108),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),Z4402,Z7704,(R u27 Z945 27)⟩,⟨Z1827,Z5379,Z1827,Z1827⟩,⟨(R u37 Z2716 37),Z6115,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3754,(R Z7091 u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4610,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2086 u33 33),Z5496,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2944 121),(R Z6518 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z560,Z4076,Z7210,Z560⟩,⟨(R u27 Z1403 27),Z5067,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z5736,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3175,Z6755,Z3175,Z3175⟩⟩,⟨⟨(R Z749 u16 16),Z4246,Z7383,(R Z749 u16 16)⟩,⟨Z1545,Z5180,Z1545,Z1545⟩,⟨(R (R Z2460 u16 16) u40 40),Z5975,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨(R u120 Z3301 120),Z6876,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R (R (R Z7018 u70 70) u108 108) u116 116),(R u1 Z36 1)⟩,⟨(R u24 Z1008 24),Z4464,Z7731,(R u24 Z1008 24)⟩,⟨(R u101 Z1891 101),Z5409,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2781 120),Z6164,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u8 Z354 8),Z3813,Z7123,(R u8 Z354 8)⟩,⟨(R (R u24 Z1223 24) u56 56),Z4662,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5544,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z6640 u108 108) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z621,Z4130,(R Z7258 u108 108),Z621⟩,⟨Z1470,Z5090,Z1470,Z1470⟩,⟨Z2352,Z5776,Z2352,Z2352⟩,⟨Z3200,Z6777,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z809 80),Z4278,(R (R Z7494 u85 85) u108 108),(R u80 Z809 80)⟩,⟨(R u27 Z1570 27),Z5213,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2529 121),Z6019,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3341,(R Z6896 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7034 u70 70),(R u1 Z92 1)⟩,⟨(R u24 Z1098 24),Z4508,(R Z7818 u108 108),(R u24 Z1098 24)⟩,⟨(R u37 (R u34 Z1912 34) 37),Z5446,(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨(R Z2830 u56 56),Z6260,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z472,Z3858,(R Z7156 u108 108),Z472⟩,⟨Z1350,Z4722,Z1350,Z1350⟩,⟨(R Z2220 u108 108),Z5574,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3052,Z6708,Z3052,Z3052⟩⟩,⟨⟨Z676,Z4164,(R Z7289 u116 116),Z676⟩,⟨Z1508,Z5114,Z1508,Z1508⟩,⟨Z2382,Z5820,Z2382,Z2382⟩,⟨Z3234,(R (R Z6814 u85 85) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z866 65),Z4322,Z7555,(R u65 Z866 65)⟩,⟨(R u80 Z1635 80),Z5315,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6050 u70 70) u85 85),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3415,(R Z6916 u70 70),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3719,(R Z7055 u85 85),(R u8 Z159 8)⟩,⟨Z1115,Z4552,Z7835,Z1115⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5471,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R Z6406 u85 85),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨Z508,Z3881,Z7172,Z508⟩,⟨(R u91 Z1384 91),Z5016,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2237,Z5680,Z2237,Z2237⟩,⟨(R u57 Z3118 57),Z6732,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4204,Z7350,(R u80 Z701 80)⟩,⟨Z1527,Z5154,Z1527,Z1527⟩,⟨Z2421,Z5854,Z2421,Z2421⟩,⟨Z3271,Z6853,Z3271,Z3271⟩⟩,⟨⟨Z911,Z4362,(R (R Z7613 u85 85) u108 108),Z911⟩,⟨Z1773,Z5340,Z1773,Z1773⟩,⟨Z2655,(R Z6089 u70 70),Z2655,Z2655⟩,⟨Z3460,(R Z6953 u70 70),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3568,(R Z6989 u70 70),(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z4414,(R Z7715 u108 108),(R u91 Z970 91)⟩,⟨(R u34 Z1834 34),Z5384,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u101 Z2738 101),(R Z6142 u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3758,(R Z7096 u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1199 u88 88),Z4620,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2102 121),Z5507,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),Z6532,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z586 u16 16),Z4088,Z7214,(R Z586 u16 16)⟩,⟨(R u91 Z1423 91),Z5073,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z5751,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3183,Z6761,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z754 80),Z4254,Z7387,(R u80 Z754 80)⟩,⟨Z1549,Z5185,Z1549,Z1549⟩,⟨(R u80 Z2465 80),Z5988,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3306,(R Z6880 u116 116),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R Z7022 u70 70),(R u1 Z40 1)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4476,(R Z7779 u108 108),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1895 101),Z5424,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2791 120),Z6180,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3818,Z7127,(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4670,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2168 u98 98),Z5549,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2980 121),(R Z6652 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z640,Z4140,(R (R Z7274 u108 108) u116 116),Z640⟩,⟨(R Z1495 u85 85),Z5095,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2361,Z5793,Z2361,Z2361⟩,⟨Z3204,(R Z6799 u108 108),Z3204,Z3204⟩⟩,⟨⟨(R u80 Z816 80),Z4288,(R Z7518 u116 116),(R u80 Z816 80)⟩,⟨(R u91 Z1584 91),Z5220,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u34 Z2553 34),Z6023,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3373,(R Z6900 u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7039,(R u1 Z104 1)⟩,⟨Z1102,Z4520,(R Z7822 u108 108),Z1102⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5452,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2834 120),(R Z6278 u116 116),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z481,Z3862,Z7160,Z481⟩,⟨Z1354,Z4730,Z1354,Z1354⟩,⟨Z2225,Z5579,Z2225,Z2225⟩,⟨Z3073,(R Z6717 u70 70),Z3073,Z3073⟩⟩,⟨⟨Z680,Z4172,(R Z7316 u116 116),Z680⟩,⟨Z1512,Z5129,Z1512,Z1512⟩,⟨Z2388,Z5830,Z2388,Z2388⟩,⟨Z3247,Z6830,Z3247,Z3247⟩⟩,⟨⟨Z887,Z4334,(R Z7563 u116 116),Z887⟩,⟨(R u80 Z1651 80),Z5321,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2601,(R Z6060 u70 70),Z2601,Z2601⟩,⟨Z3433,(R Z6923 u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z176,Z3727,Z7062,Z176⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4564,(R Z7839 u116 116),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1997 101),Z5478,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2932 121),(R Z6432 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z512,Z3887,(R Z7181 u108 108),Z512⟩,⟨(R u91 Z1389 91),Z5023,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2242,Z5690,Z2242,Z2242⟩,⟨(R u121 Z3138 121),Z6739,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4212,Z7364,(R u80 Z709 80)⟩,⟨Z1531,Z5160,Z1531,Z1531⟩,⟨Z2431,Z5890,Z2431,Z2431⟩,⟨Z3280,(R Z6864 u108 108),Z3280,Z3280⟩⟩,⟨⟨Z922,Z4370,(R Z7618 u85 85),Z922⟩,⟨Z1799,Z5351,Z1799,Z1799⟩,⟨Z2662,(R Z6093 u70 70),Z2662,Z2662⟩,⟨Z3495,(R Z6957 u70 70),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R (R Z6965 u70 70) u85 85),(R u1 Z6 1)⟩,⟨Z931,Z4380,(R Z7624 u85 85),Z931⟩,⟨Z1814,Z5362,Z1814,Z1814⟩,⟨(R Z2673 u56 56),(R Z6100 u70 70),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z187,Z3745,Z7067,Z187⟩,⟨(R u24 Z1151 24),Z4584,(R Z7845 u116 116),(R u24 Z1151 24)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5487,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2937 121),(R Z6442 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4056,Z7186,(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),Z5039,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2249,Z5708,Z2249,Z2249⟩,⟨(R u121 Z3150 121),Z6745,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,Z4226,Z7369,Z724⟩,⟨Z1538,Z5171,Z1538,Z1538⟩,⟨Z2436,(R Z5956 u70 70),Z2436,Z2436⟩,⟨(R u120 Z3292 120),Z6869,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7004 u70 70),(R u65 Z29 65)⟩,⟨(R u91 Z980 91),Z4432,Z7722,(R u91 Z980 91)⟩,⟨(R u37 Z1876 37),Z5397,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2774 u56 56),(R Z6155 u116 116),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u8 Z308 8),Z3784,(R (R Z7103 u85 85) u116 116),(R u8 Z308 8)⟩,⟨(R u24 Z1206 24),Z4640,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u34 Z2128 34),Z5525,(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨(R u57 Z2953 57),(R Z6588 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4112,(R Z7224 u85 85),(R u80 Z596 80)⟩,⟨(R u91 Z1428 91),Z5081,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2339,Z5758,Z2339,Z2339⟩,⟨Z3193,Z6768,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z760 80),Z4266,(R Z7392 u116 116),(R u80 Z760 80)⟩,⟨(R u27 Z1554 27),Z5193,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u80 Z2477 80),Z6008,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3317,(R Z6885 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3632,(R (R Z7027 u70 70) u116 116),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1063,Z4488,Z7785,Z1063⟩,⟨(R u101 Z1901 101),Z5431,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,(R Z6220 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3824,Z7142,(R u65 Z437 65)⟩,⟨Z1324,Z4686,Z1324,Z1324⟩,⟨Z2193,Z5558,Z2193,Z2193⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6674 u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z647,Z4150,Z7280,Z647⟩,⟨Z1501,Z5101,Z1501,Z1501⟩,⟨Z2374,Z5802,Z2374,Z2374⟩,⟨Z3209,Z6804,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4304,(R (R Z7548 u108 108) u116 116),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u91 Z1592 91),Z5278,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2574,(R Z6034 u70 70),Z2574,Z2574⟩,⟨Z3382,(R Z6908 u70 70),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3668,Z7047,(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),Z4532,(R (R Z7827 u108 108) u116 116),(R u24 Z1107 24)⟩,⟨(R u37 Z1970 37),Z5463,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2841 120),Z6292,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z497,Z3873,Z7165,Z497⟩,⟨(R u27 Z1377 27),Z4957,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2230,Z5661,Z2230,Z2230⟩,⟨(R Z3100 u116 116),(R Z6725 u70 70),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z691,Z4186,(R Z7327 u85 85),Z691⟩,⟨Z1517,Z5136,Z1517,Z1517⟩,⟨Z2404,Z5842,Z2404,Z2404⟩,⟨Z3262,Z6836,Z3262,Z3262⟩⟩,⟨⟨Z904,Z4342,(R Z7583 u85 85),Z904⟩,⟨(R u34 Z1726 34),Z5331,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R Z2642 u116 116),(R Z6078 u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3443,(R Z6929 u70 70),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,(R (R Z6969 u70 70) u85 85),(R u1 Z15 1)⟩,⟨Z935,Z4392,Z7699,Z935⟩,⟨(R u34 Z1821 34),Z5372,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u37 Z2710 37),Z6107,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R Z192 u72 72),Z3750,(R Z7088 u108 108),(R Z192 u72 72)⟩,⟨Z1164,Z4596,Z1164,Z1164⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5492,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2941 121),Z6512,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4068,Z7206,(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),Z5064,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),Z5722,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3172,Z6750,Z3172,Z3172⟩⟩,⟨⟨(R Z745 u16 16),Z4236,(R Z7380 u108 108),(R Z745 u16 16)⟩,⟨Z1542,Z5176,Z1542,Z1542⟩,⟨(R (R Z2457 u16 16) u40 40),Z5968,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u120 Z3298 120),Z6873,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R Z7008 u70 70),(R u65 Z33 65)⟩,⟨(R u24 Z1001 24),Z4446,Z7726,(R u24 Z1001 24)⟩,⟨(R u37 (R Z1888 u33 33) 37),Z5403,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨Z2778,Z6159,Z2778,Z2778⟩⟩,⟨⟨(R Z349 u72 72),Z3799,Z7119,(R Z349 u72 72)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4650,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2140,Z5537,Z2140,Z2140⟩,⟨(R u121 Z2973 121),(R Z6632 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4124,(R Z7244 u116 116),(R u80 Z608 80)⟩,⟨Z1455,Z5086,Z1455,Z1455⟩,⟨Z2348,Z5767,Z2348,Z2348⟩,⟨Z3197,Z6774,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z804 80),Z4274,Z7396,(R u80 Z804 80)⟩,⟨(R u27 Z1564 27),Z5201,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2516 121),(R Z6016 u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3326,(R Z6892 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3639,(R (R Z7031 u70 70) u116 116),(R (R Z87 u70 70) u98 98)⟩,⟨Z1095,Z4502,(R Z7791 u116 116),Z1095⟩,⟨Z1905,Z5443,Z1905,Z1905⟩,⟨(R Z2827 u56 56),(R Z6244 u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z455,Z3840,(R Z7153 u108 108),Z455⟩,⟨Z1344,Z4700,Z1344,Z1344⟩,⟨Z2214,Z5569,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6684,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z669,Z4158,Z7286,Z669⟩,⟨Z1505,Z5109,Z1505,Z1505⟩,⟨Z2379,Z5816,Z2379,Z2379⟩,⟨Z3225,(R (R Z6811 u85 85) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u1 Z836 1),Z4316,Z7552,(R u1 Z836 1)⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z6046 u70 70),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3390,(R (R Z6913 u70 70) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z7051,Z139⟩,⟨(R u24 Z1111 24),Z4546,(R Z7831 u108 108),(R u24 Z1111 24)⟩,⟨(R u37 Z1974 37),Z5467,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6384,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z504,Z3878,(R Z7169 u116 116),Z504⟩,⟨(R u91 Z1381 91),Z4964,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2234,Z5677,Z2234,Z2234⟩,⟨Z3105,(R Z6729 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z697 u16 16),Z4196,Z7347,(R Z697 u16 16)⟩,⟨Z1521,Z5150,Z1521,Z1521⟩,⟨Z2414,Z5850,Z2414,Z2414⟩,⟨Z3267,Z6850,Z3267,Z3267⟩⟩,⟨⟨Z908,Z4352,(R (R Z7598 u85 85) u108 108),Z908⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5337,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2649,(R (R Z6086 u70 70) u116 116),Z2649,Z2649⟩,⟨Z3449,(R Z6948 u70 70),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R Z6986 u70 70),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4404,(R Z7712 u108 108),(R u27 Z954 27)⟩,⟨Z1828,Z5381,Z1828,Z1828⟩,⟨(R u101 Z2729 101),(R Z6118 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3755,Z7092,(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4612,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z5497,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),Z6522,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,Z4080,(R Z7211 u116 116),Z565⟩,⟨(R u27 Z1404 27),Z5070,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z5737,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3178,Z6758,Z3178,Z3178⟩⟩,⟨⟨(R u80 Z751 80),Z4248,(R Z7384 u116 116),(R u80 Z751 80)⟩,⟨Z1546,Z5181,Z1546,Z1546⟩,⟨(R (R Z2461 u16 16) u40 40),(R Z5978 u85 85),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨Z3303,Z6877,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3598,(R (R Z7019 u70 70) u108 108),(R u1 Z37 1)⟩,⟨Z1013,Z4468,(R Z7776 u108 108),Z1013⟩,⟨(R u101 Z1892 101),Z5415,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2783 120),Z6165,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3814,(R Z7124 u116 116),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4664,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5545,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2977 121),(R Z6644 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z628,Z4132,Z7259,Z628⟩,⟨Z1476,Z5091,Z1476,Z1476⟩,⟨Z2353,Z5780,Z2353,Z2353⟩,⟨Z3201,Z6778,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z810 80),Z4280,(R Z7498 u85 85),(R u80 Z810 80)⟩,⟨(R u27 Z1571 27),Z5214,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2532 121),Z6020,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3355,(R (R Z6897 u70 70) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R Z7035 u70 70),(R u1 Z100 1)⟩,⟨(R u24 Z1099 24),Z4512,(R (R Z7819 u108 108) u116 116),(R u24 Z1099 24)⟩,⟨(R u37 Z1913 37),Z5447,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2831 u56 56),(R Z6268 u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z475,Z3859,(R Z7157 u108 108),Z475⟩,⟨Z1351,Z4724,Z1351,Z1351⟩,⟨(R Z2221 u108 108),Z5575,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3066,(R Z6713 u70 70),Z3066,Z3066⟩⟩,⟨⟨Z677,Z4166,(R Z7313 u108 108),Z677⟩,⟨Z1509,Z5115,Z1509,Z1509⟩,⟨Z2383,Z5821,Z2383,Z2383⟩,⟨Z3239,(R Z6815 u85 85),Z3239,Z3239⟩⟩,⟨⟨(R u65 Z872 65),Z4324,(R Z7557 u116 116),(R u65 Z872 65)⟩,⟨(R u80 Z1642 80),Z5316,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2594,(R (R Z6051 u70 70) u85 85),Z2594,Z2594⟩,⟨Z3417,(R Z6918 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3721,Z7057,(R u8 Z160 8)⟩,⟨Z1139,Z4554,Z7836,Z1139⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5473,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2929 57),(R (R Z6422 u85 85) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z509,Z3883,Z7174,Z509⟩,⟨(R u91 Z1385 91),Z5018,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2239,Z5684,Z2239,Z2239⟩,⟨(R u121 Z3132 121),Z6734,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z703,Z4206,Z7351,Z703⟩,⟨Z1528,Z5155,Z1528,Z1528⟩,⟨Z2427,Z5866,Z2427,Z2427⟩,⟨Z3274,Z6854,Z3274,Z3274⟩⟩,⟨⟨Z918,Z4364,(R (R (R Z7614 u85 85) u108 108) u116 116),Z918⟩,⟨(R Z1786 u33 33),Z5344,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2656,(R Z6090 u70 70),Z2656,Z2656⟩,⟨Z3463,(R Z6954 u70 70),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R Z6990 u70 70),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4416,(R Z7717 u108 108),(R u91 Z971 91)⟩,⟨(R u104 Z1851 104),Z5387,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 Z2740 101),(R Z6144 u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u8 Z261 8),Z3760,(R Z7098 u85 85),(R u8 Z261 8)⟩,⟨(R Z1200 u85 85),Z4622,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2106 121),Z5508,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),(R Z6574 u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z588 u16 16),Z4092,(R (R Z7220 u85 85) u108 108),(R Z588 u16 16)⟩,⟨(R u91 Z1424 91),Z5074,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z5752,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3186,Z6762,Z3186,Z3186⟩⟩,⟨⟨(R u80 Z755 80),Z4256,(R Z7388 u116 116),(R u80 Z755 80)⟩,⟨Z1550,Z5186,Z1550,Z1550⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5994,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R u120 Z3307 120),Z6881,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7023 u70 70) u116 116),(R u1 Z41 1)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4478,(R Z7781 u108 108),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1896 101),Z5425,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2792 120),Z6190,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z406,Z3820,(R Z7138 u108 108),Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4672,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5550,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),Z6656,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z642,Z4142,(R Z7275 u108 108),Z642⟩,⟨Z1496,Z5096,Z1496,Z1496⟩,⟨Z2362,Z5796,Z2362,Z2362⟩,⟨Z3205,Z6800,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z819 80),Z4290,Z7519,(R u80 Z819 80)⟩,⟨(R u91 Z1585 91),Z5221,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2554,Z6024,Z2554,Z2554⟩,⟨Z3375,(R Z6901 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R Z7040 u85 85),(R u65 Z115 65)⟩,⟨Z1103,Z4524,(R (R Z7823 u108 108) u116 116),Z1103⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5453,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2836 120),(R Z6280 u116 116),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z484,Z3863,Z7161,Z484⟩,⟨Z1355,Z4732,Z1355,Z1355⟩,⟨Z2226,Z5580,Z2226,Z2226⟩,⟨Z3074,(R (R Z6718 u70 70) u85 85),Z3074,Z3074⟩⟩,⟨⟨Z681,Z4178,Z7317,Z681⟩,⟨Z1513,Z5131,Z1513,Z1513⟩,⟨Z2389,Z5831,Z2389,Z2389⟩,⟨Z3257,(R Z6832 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z894,Z4336,Z7565,Z894⟩,⟨(R Z1654 u88 88),Z5324,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2616,(R Z6066 u70 70),Z2616,Z2616⟩,⟨Z3434,(R (R Z6925 u70 70) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z177,Z3729,Z7063,Z177⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4568,Z7840,(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1998 101),Z5479,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),(R (R Z6434 u85 85) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z518 27),Z3888,Z7182,(R u27 Z518 27)⟩,⟨(R u91 Z1390 91),Z5026,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2243,Z5691,Z2243,Z2243⟩,⟨(R u121 Z3142 121),(R Z6741 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4216,Z7365,(R u80 Z710 80)⟩,⟨Z1532,Z5162,Z1532,Z1532⟩,⟨Z2432,Z5942,Z2432,Z2432⟩,⟨Z3283,(R (R Z6865 u108 108) u116 116),Z3283,Z3283⟩⟩,⟨⟨Z924,Z4372,(R Z7620 u85 85),Z924⟩,⟨Z1800,Z5354,Z1800,Z1800⟩,⟨Z2663,(R Z6094 u70 70),Z2663,Z2663⟩,⟨Z3496,(R Z6958 u70 70),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35114 ok35114)
