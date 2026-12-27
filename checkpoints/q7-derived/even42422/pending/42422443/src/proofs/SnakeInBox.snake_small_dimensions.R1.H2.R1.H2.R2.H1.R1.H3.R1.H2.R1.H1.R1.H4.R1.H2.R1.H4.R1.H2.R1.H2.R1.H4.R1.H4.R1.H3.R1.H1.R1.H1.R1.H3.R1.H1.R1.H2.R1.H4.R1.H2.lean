import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s16774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 720650713344245768) (lf 57349) (lf 57349)) (node (lf 12483674284) (lf 999907975236206660) (lf 12483674284) (lf 12483674284)) (lf 70925010329633) (lf 3424633)) (node (node (lf 96217938927759) (lf 127550328700940) (lf 96217938927759) (lf 96217938927759)) (lf 417831) (lf 139654017630382) (lf 7084387479601361141788)) (node (node (lf 85232590957988797898440714) (lf 96766955749396) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12953575599) (lf 68727329235005) (lf 792714901700608020)) (node (node (lf 8191210140627843104910) (lf 1044923081460154400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 6375989319) (lf 3195163) (lf 130853897093188))) (node (node (node (lf 872488965) (lf 999873890375729160) (lf 872488965) (lf 872488965)) (node (lf 61027123585039) (lf 1071978764487606340) (lf 61027123585039) (lf 61027123585039)) (lf 57731139018789) (lf 1008892088102420508)) (node (node (lf 1812111379) (lf 17180917772) (lf 1812111379) (lf 1812111379)) (lf 3825541145) (lf 811059) (lf 9298167925027583557696)) (node (node (lf 51131384569883) (lf 140747421515796) (lf 51131384569883) (lf 51131384569883)) (lf 96718788228421268288241712) (lf 9445881521099734106302) (lf 84668569772058)) (node (node (lf 123708011454621) (lf 655396) (lf 123708011454621) (lf 123708011454621)) (lf 64327672045637) (lf 3424567) (lf 140746078945331))) (node (node (node (lf 79187223900077411688054791) (lf 1071931485487595528) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 4362477615) (lf 122052099670096) (lf 4362477615) (lf 4362477615)) (lf 1908841) (lf 1035930178541109306)) (node (node (lf 7822230220957885309074) (lf 792711604306575374) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12685107355) (lf 16712114405) (lf 891787497708085256)) (node (node (lf 103364630364308) (lf 1044919782925172762) (lf 103364630364308) (lf 103364630364308)) (lf 9445602264933595545760) (lf 141304358772929) (lf 12013043748)) (node (node (lf 88255274414891845003001860) (lf 1071953475719954480) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 8255135771) (lf 3162443) (lf 639585914816921608))) (node (node (node (lf 756683911430455428) (lf 87966299193356) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1482931) (lf 1044957166320730204) (lf 1482931) (lf 1482931)) (lf 2072805) (lf 9371657643955939688476)) (node (node (lf 10330428896601853558792) (lf 999877188910710798) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115557187741) (lf 113643749955258445950943288) (lf 135805256138764)) (node (node (lf 88521357615247) (lf 87966299226144) (lf 88521357615247) (lf 88521357615247)) (lf 7047012421) (lf 3244301) (lf 1044931877552939056)) (node (node (lf 97318121824393) (lf 8781695110963702595632) (lf 97318121824393) (lf 97318121824393)) (lf 105784551419033653416149022) (lf 3440993) (lf 8781289765007005958152)))) (node (node (node (node (lf 286727) (lf 74772159692808) (lf 286727) (lf 286727)) (node (lf 33538393350181) (lf 655428) (lf 33538393350181) (lf 33538393350181)) (lf 12987084341976450695248) (lf 3219847)) (node (node (lf 95668115996815) (lf 108857825738764) (lf 95668115996815) (lf 95668115996815)) (lf 1564857) (lf 8657952849) (lf 9150539909450900865052)) (node (node (lf 102265185861787) (lf 9932668948) (lf 102265185861787) (lf 102265185861787)) (lf 17114325179) (lf 17249050813) (lf 9932529684)) (node (node (lf 53328528793625) (lf 130852622024736) (lf 53328528793625) (lf 53328528793625)) (lf 6375989263) (lf 3178785) (lf 999907975236206643))) (node (node (node (lf 2483134469) (lf 8781541966586139164680) (lf 2483134469) (lf 2483134469)) (node (lf 16040468655) (lf 108857825820742) (lf 16040468655) (lf 16040468655)) (lf 134155989721314) (lf 1008898685172187176)) (node (node (lf 10134659219) (lf 666610815545278478) (lf 10134659219) (lf 10134659219)) (lf 16711622837) (lf 2007251) (lf 9372081002112122585152)) (node (node (lf 51129505521677) (lf 720660608948895770) (lf 51129505521677) (lf 51129505521677)) (lf 141300197744817) (lf 2105473) (lf 792721498770374688)) (node (node (lf 8265006124671624741008) (lf 753700) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16376307860) (lf 3277117) (lf 15570722920))) (node (node (node (lf 13355786375) (lf 9445732839631948070920) (lf 13355786375) (lf 13355786375)) (node (lf 106114751783057) (lf 1044957166320730192) (lf 106114751783057) (lf 106114751783057)) (lf 8121032745) (lf 1135012668878323776)) (node (node (lf 1677910023) (lf 8781442890692871716878) (lf 1677910023) (lf 1677910023)) (lf 9224227824150620029082) (lf 16980549813) (lf 12013600776)) (node (node (lf 52229017165851) (lf 108861986488346) (lf 52229017165851) (lf 52229017165851)) (lf 581699) (lf 1157564759124213952) (lf 417828)) (node (node (lf 15503532199) (lf 11811815472) (lf 15503532199) (lf 15503532199)) (lf 68725718556701) (lf 3408215) (lf 74772159496200))) (node (node (node (lf 106507) (lf 5369004044) (lf 106507) (lf 106507)) (lf 1482805) (lf 1957999) (lf 7822194192156302082076)) (node (node (lf 84122774184073) (lf 127552879132686) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021021) (lf 9445854497302812360888) (lf 78068748419086)) (node (node (lf 122606352326807) (lf 8781442900588476366880) (lf 122606352326807) (lf 122606352326807)) (lf 7047094341) (lf 3162383) (lf 12617932860)) (node (node (lf 128105521225897) (lf 891816086486958140) (lf 128105521225897) (lf 128105521225897)) (lf 123710025162911) (lf 3285391) (lf 666607517815701512)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8191147077034557440008) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685025453) (lf 753732) (lf 12685025453) (lf 12685025453)) (lf 140752589668512) (lf 3359103)) (node (node (lf 97317584773263) (lf 122052099571724) (lf 97317584773263) (lf 97317584773263)) (lf 1564851) (lf 8657903665) (lf 9371954882630858309662)) (node (node (lf 18143888236565) (lf 81370035126292) (lf 18143888236565) (lf 18143888236565)) (lf 1581121) (lf 69827243663455) (lf 1153002877057654804)) (node (node (lf 10625756967207516225564) (lf 96762392346660) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1728595) (lf 3227941) (lf 1466448))) (node (node (node (lf 4630814725) (lf 1044909887320621064) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 130855172161606) (lf 16040452263) (lf 16040452263)) (lf 128108608643271) (lf 1008900884195442732)) (node (node (lf 46732801155093) (lf 8781343811501069385742) (lf 46732801155093) (lf 46732801155093)) (lf 12416524441) (lf 2056419) (lf 135798813253640)) (node (node (lf 51131384569877) (lf 792718202181648410) (lf 51131384569877) (lf 51131384569877)) (lf 106115557105825) (lf 8658083937) (lf 10737836064)) (node (node (lf 1859747) (lf 17180917796) (lf 1859747) (lf 1859747)) (lf 122609976631447) (lf 3547567) (lf 127550328897587))) (node (node (node (lf 13355901063) (lf 9932275724) (lf 13355901063) (lf 13355901063)) (node (lf 864788446912544912) (lf 15972810844) (lf 864788446912544912) (lf 864788446912544912)) (lf 136904835915945) (lf 1144037460319125600)) (node (node (lf 14429659287) (lf 9530015758) (lf 14429659287) (lf 14429659287)) (lf 68723570860085) (lf 991351) (lf 1071931485487259656)) (node (node (lf 52229017165839) (lf 1071941381092147226) (lf 52229017165839) (lf 52229017165839)) (lf 11953940565910645915652) (lf 3227907) (lf 98418102403120)) (node (node (lf 1384489) (lf 11811913776) (lf 1384489) (lf 1384489)) (lf 12839492372788973043740) (lf 3195229) (lf 1071931485486940168))) (node (node (node (lf 1206988890263601156) (lf 11811553292) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 103916265447573) (lf 7449731119) (lf 9297933718055750565916)) (node (node (lf 101715094446217) (lf 8781650056275731136526) (lf 101715094446217) (lf 101715094446217)) (lf 9298023808194401632412) (lf 8389615675) (lf 98415820701710)) (node (node (lf 87421577519247) (lf 87966299488288) (lf 87421577519247) (lf 87421577519247)) (lf 1477237857080344584) (lf 3326223) (lf 1071960072789655603)) (node (node (lf 1044936280432255142) (lf 127555966140476) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 1144037465621446814) (lf 3359091) (lf 693629114774667272)))) (node (node (node (node (lf 1335431) (lf 8560136001704948105224) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 17180917828) (lf 1433647) (lf 1433647)) (lf 15369789603) (lf 711654512695427100)) (node (node (lf 96767761850510) (lf 753676) (lf 96767761850510) (lf 96767761850510)) (lf 1515577) (lf 1657395038999347248) (lf 9298167914032467279916)) (node (node (lf 15944730714125) (lf 9932865556) (lf 15944730714125) (lf 15944730714125)) (lf 35738221944865) (lf 141304358756543) (lf 846761396367941658)) (node (node (lf 123708011454623) (lf 5369266212) (lf 123708011454623) (lf 123708011454623)) (lf 117661972979858) (lf 3178801) (lf 16576643152))) (node (node (node (lf 1543626759) (lf 127552476479496) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 14898937936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 131407143297191) (lf 1144008873016803372)) (node (node (lf 83418980840616371454885892) (lf 87970459942926) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1531963) (lf 9224480056518695862450) (lf 693629112828510216)) (node (node (lf 103914386186389) (lf 846761398515499034) (lf 103914386186389) (lf 103914386186389)) (lf 141300197695665) (lf 8658067521) (lf 1071944679626792992)) (node (node (lf 55528894341157) (lf 11811717168) (lf 55528894341157) (lf 55528894341157)) (lf 6241869851) (lf 3162439) (lf 1044957166320730163))) (node (node (node (lf 2751668233) (lf 10334978060) (lf 2751668233) (lf 2751668233)) (node (lf 434227) (lf 140752387571806) (lf 434227) (lf 434227)) (lf 136355080077480) (lf 7822176175558769311768)) (node (node (lf 18143619751945) (lf 1152999578522910734) (lf 18143619751945) (lf 18143619751945)) (lf 95509714830349899919622172) (lf 2040055) (lf 12013043724)) (node (node (lf 52228882882575) (lf 127553684439066) (lf 52228882882575) (lf 52228882882575)) (lf 14362927238) (lf 3424519) (lf 11811577904)) (node (node (lf 31338833158153) (lf 140749300564016) (lf 31338833158153) (lf 31338833158153)) (lf 53332690001951) (lf 3211615) (lf 7305550239107557474312))) (node (node (node (lf 9961448981879698046982) (lf 103360267517964) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 466995) (lf 17047609574) (lf 8412526031313100505116)) (node (node (lf 1269787) (lf 87970862596116) (lf 1269787) (lf 1269787)) (lf 4228341791) (lf 17114816699) (lf 9529876494)) (node (node (lf 122608365592731) (lf 108862389141536) (lf 122608365592731) (lf 122608365592731)) (lf 5436465223) (lf 3473689) (lf 16576544836)) (node (node (lf 12550791341) (lf 1071960072789917756) (lf 12550791341) (lf 12550791341)) (lf 70925010329693) (lf 3506547) (lf 8781343808202534502408))))) (node (node (node (node (node (lf 155653) (lf 8191075019440519381000) (lf 155653) (lf 155653)) (node (lf 12483657890) (lf 1044943972181000260) (lf 12483657890) (lf 12483657890)) (lf 70925010313297) (lf 3449251)) (node (node (lf 783713206245908614) (lf 130849266237452) (lf 783713206245908614) (lf 783713206245908614)) (lf 417815) (lf 8657952873) (lf 7822284264148849655836)) (node (node (lf 102815008792731) (lf 8781442893991406600212) (lf 102815008792731) (lf 102815008792731)) (lf 17114341567) (lf 14020102025499227619388) (lf 846758097833058324)) (node (node (lf 8191210140627843072142) (lf 10738171936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7449731143) (lf 3244315) (lf 140754065293380))) (node (node (node (lf 2483101701) (lf 1071931485487398920) (lf 2483101701) (lf 2483101701)) (node (lf 11879702695) (lf 1071984262045827140) (lf 11879702695) (lf 11879702695)) (lf 64328208785445) (lf 1008893187614048286)) (node (node (lf 1812127763) (lf 127550328897548) (lf 1812127763) (lf 1812127763)) (lf 8120639529) (lf 111830139851395718072385586) (lf 9371954901322555981888)) (node (node (lf 18143888187405) (lf 1071938082557362196) (lf 18143888187405) (lf 18143888187405)) (lf 96718788228421268288176160) (lf 9445881521099733975230) (lf 1071941381091909658)) (node (node (lf 123708011454609) (lf 6174670884) (lf 123708011454609) (lf 123708011454609)) (lf 51132995510293) (lf 3506487) (lf 753715))) (node (node (node (lf 9597689991) (lf 1152996279988224008) (lf 9597689991) (lf 9597689991)) (node (lf 4362477609) (lf 127550328897616) (lf 4362477609) (lf 4362477609)) (lf 8121032805) (lf 1008911879311720512)) (node (node (lf 7822230218758660702340) (lf 792711605111881742) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16845873339) (lf 16712114389) (lf 98415418146824)) (node (node (lf 103364831715476) (lf 1071941381092048922) (lf 103364831715476) (lf 103364831715476)) (lf 9445602264933595480224) (lf 141304224751809) (lf 108856349188132)) (node (node (lf 88255274414894044026257412) (lf 108863462883376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68725987057749) (lf 3195211) (lf 693629111150673928))) (node (node (node (lf 756688309476966532) (lf 10737680396) (lf 756688309476966532) (lf 756688309476966532)) (lf 1532083) (lf 16980418733) (lf 6641584557038233780252)) (node (node (lf 10330428900450345598984) (lf 1071934784022380558) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 139101174472891) (lf 13872496543863466164280) (lf 130853897093132)) (node (node (lf 105014166282395) (lf 792721499911225376) (lf 105014166282395) (lf 105014166282395)) (lf 4765294601) (lf 3260685) (lf 891816085010481203)) (node (node (lf 128104984289447) (lf 12617023548) (lf 128104984289447) (lf 128104984289447)) (lf 105785658228184424664121374) (lf 3359079) (lf 6936642379230459625480)))) (node (node (node (node (lf 548871) (lf 9127100424) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 6174670916) (lf 26941055082509) (lf 26941055082509)) (lf 141302345490593) (lf 3375485)) (node (node (lf 95668115988614) (lf 999907975236206604) (lf 95668115988614) (lf 95668115988614)) (lf 1515687) (lf 8657952817) (lf 8265105201110486532124)) (node (node (lf 102265051635858) (lf 1071938082557165588) (lf 102265051635858) (lf 102265051635858)) (lf 12819226783) (lf 16980549821) (lf 12013699092)) (node (node (lf 53330676293657) (lf 140748226822176) (lf 53330676293657) (lf 53330676293657)) (lf 7449731087) (lf 3211553) (lf 1071965574978715718))) (node (node (node (lf 4630618117) (lf 9127460872) (lf 4630618117) (lf 4630618117)) (node (lf 131404458762415) (lf 13288308806) (lf 131404458762415) (lf 131404458762415)) (lf 1892455) (lf 1035920282936459304)) (node (node (lf 10403094675) (lf 81373390077966) (lf 10403094675) (lf 10403094675)) (lf 12953526441) (lf 2007219) (lf 9372063005305799114848)) (node (node (lf 51131384602653) (lf 84667764342810) (lf 51131384602653) (lf 51131384602653)) (lf 141300197744801) (lf 70927023841401) (lf 846764694902824992)) (node (node (lf 1335331) (lf 14898937892) (lf 1335331) (lf 1335331)) (lf 1761367) (lf 3309885) (lf 16577790056))) (node (node (node (lf 10134610055) (lf 78070694395916) (lf 10134610055) (lf 10134610055)) (node (lf 106114751733905) (lf 1071978764487606352) (lf 106114751733905) (lf 106114751733905)) (lf 8121032745) (lf 1008922874427998292)) (node (node (lf 2080563219) (lf 103363622961166) (lf 2080563219) (lf 2080563219)) (lf 1548349) (lf 16443547861) (lf 9127780360)) (node (node (lf 18144022421519) (lf 10335420442) (lf 18144022421519) (lf 18144022421519)) (lf 680003) (lf 1157564758855778496) (lf 6174433316)) (node (node (lf 11745419427) (lf 96763197915184) (lf 11745419427) (lf 11745419427)) (lf 12839492374438441861204) (lf 3424599) (lf 9126903816))) (node (node (node (lf 122891) (lf 96761587040268) (lf 122891) (lf 122891)) (lf 33538930286629) (lf 8523735147) (lf 8264916049926136627228)) (node (node (lf 88520954929289) (lf 130851414065166) (lf 88520954929289) (lf 88520954929289)) (lf 139101174472885) (lf 1153058410315284664) (lf 98415820439566)) (node (node (lf 105014166282383) (lf 103364830920736) (lf 105014166282383) (lf 105014166282383)) (lf 5436383241) (lf 3211535) (lf 16577429564)) (node (node (lf 128104984289417) (lf 12617121852) (lf 128104984289417) (lf 128104984289417)) (lf 140202699579551) (lf 3375473) (lf 8781316786604770230280)))) (node (node (node (node (lf 1106053) (lf 8560081958509419560968) (lf 1106053) (lf 1106053)) (node (lf 1450157) (lf 14898937924) (lf 1450157) (lf 1450157)) (lf 17181712544) (lf 3383707)) (node (node (lf 97317584773257) (lf 127550328799244) (lf 97317584773257) (lf 97317584773257)) (lf 1466535) (lf 7047094321) (lf 8265096202707324796972)) (node (node (lf 18143888236557) (lf 999880487445594132) (lf 18143888236557) (lf 18143888236557)) (lf 35738356260897) (lf 115457138711704186634747966) (lf 720660606197432346)) (node (node (lf 10625756967207516209176) (lf 11811553316) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 5839167571) (lf 3309861) (lf 974928))) (node (node (node (lf 10000343173) (lf 1071931485487497224) (lf 10000343173) (lf 10000343173)) (node (lf 12819226767) (lf 140750776959046) (lf 12819226767) (lf 12819226767)) (lf 131407277777095) (lf 1035922481959714860)) (node (node (lf 83417800140907063963435012) (lf 6493974567954688507918) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16711622825) (lf 2056371) (lf 2023475)) (node (node (lf 51131384569869) (lf 96767358402586) (lf 51131384569869) (lf 51131384569869)) (lf 141300197728433) (lf 8658083905) (lf 12013797408)) (node (node (lf 55528894275619) (lf 103365904662576) (lf 55528894275619) (lf 55528894275619)) (lf 118211661586583) (lf 3227973) (lf 127551335628892))) (node (node (node (lf 13356032135) (lf 720660604922314764) (lf 13356032135) (lf 13356032135)) (node (lf 864788446912512144) (lf 17180917852) (lf 864788446912512144) (lf 864788446912512144)) (lf 136904835899561) (lf 1135043455203901560)) (node (node (lf 14429708439) (lf 78071500144654) (lf 14429708439) (lf 14429708439)) (lf 68723570860077) (lf 1040503) (lf 98415820259340)) (node (node (lf 17044242358287) (lf 1153006175592775706) (lf 17044242358287) (lf 17044242358287)) (lf 1630279) (lf 3514795) (lf 135801497747504)) (node (node (lf 31339370061861) (lf 122057602613296) (lf 31339370061861) (lf 31339370061861)) (lf 12839492374438441811996) (lf 3277149) (lf 5682236760618164142088))) (node (node (node (lf 1206988891270258698) (lf 1044931877552914444) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 846777897163571348) (lf 69826438324327) (lf 9371720694350722990108)) (node (node (lf 101715631349897) (lf 693635711844433940) (lf 101715631349897) (lf 101715631349897)) (lf 9298023808193998979228) (lf 8255266875) (lf 78073312083982)) (node (node (lf 122606218076311) (lf 10737975328) (lf 122606218076311) (lf 122606218076311)) (lf 1477237857751449608) (lf 3391763) (lf 108863664209988)) (node (node (lf 1044931881915957384) (lf 130854501072956) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 139652943757470) (lf 3391859) (lf 84671522357256)))) (node (node (node (node (lf 1335443) (lf 8781496930589865377800) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 127550328897604) (lf 34637904994319) (lf 34637904994319)) (lf 15504007331) (lf 756690508969213980)) (node (node (lf 96767761850504) (lf 14898937868) (lf 96767761850504) (lf 96767761850504)) (lf 3825639449) (lf 1657395038596497456) (lf 9371954890327439704108)) (node (node (lf 51129237069845) (lf 122055723565076) (lf 51129237069845) (lf 51129237069845)) (lf 70922862567473) (lf 140204578824415) (lf 84667764465690)) (node (node (lf 88521223381137) (lf 557092) (lf 88521223381137) (lf 88521223381137)) (lf 1744981) (lf 3309873) (lf 122052099571763))) (node (node (node (lf 2617368583) (lf 130851011411976) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 15570108496) (lf 1450033) (lf 1450033)) (lf 9076870068535266394278) (lf 864790094165835828)) (node (node (lf 83418980840616371656237060) (lf 8781370833098833657870) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 11585104751533025091634) (lf 8121131061) (lf 720650710592782344)) (node (node (lf 103914654638229) (lf 891797393312874522) (lf 103914654638229) (lf 103914654638229)) (lf 141300197695649) (lf 8658034785) (lf 1153009474127421472)) (node (node (lf 88253503491431971867082756) (lf 96763197816880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6376087635) (lf 3375433) (lf 1071978769118249054))) (node (node (node (lf 9740061028098481635332) (lf 84668569567244) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 483379) (lf 130857453863016) (lf 483379) (lf 483379)) (lf 7449960547) (lf 8412490000317058220056)) (node (node (lf 31338296188937) (lf 108861181181966) (lf 31338296188937) (lf 31338296188937)) (lf 95509714816837451367415836) (lf 2089207) (lf 108863664209932)) (node (node (lf 52231030431759) (lf 130852219371546) (lf 52231030431759) (lf 52231030431759)) (lf 15436669062) (lf 3227913) (lf 12013928496)) (node (node (lf 57727112224777) (lf 1044931877553274928) (lf 57727112224777) (lf 57727112224777)) (lf 69825498701855) (lf 3277151) (lf 639585919246123016))) (node (node (node (lf 9961593097067773902854) (lf 108856349327372) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 516153) (lf 139654017630382) (lf 9150395794262824747036)) (node (node (lf 85231410240267290920763402) (lf 81369229459476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4228243487) (lf 139654890217658) (lf 12013649934)) (node (node (lf 122606218043535) (lf 10738073632) (lf 122606218043535) (lf 122606218043535)) (lf 6376005711) (lf 3490073) (lf 1466436)) (node (node (lf 12550774947) (lf 108857020432452) (lf 12550774947) (lf 12550774947)) (lf 53332690051105) (lf 3539315) (lf 6936696422425988169736))))) (node (node (node (node (node (lf 286725) (lf 8560009900915381501960) (lf 286725) (lf 286725)) (node (lf 12483674274) (lf 1071965570347876420) (lf 12483674274) (lf 12483674274)) (lf 53332555735073) (lf 3473785)) (node (node (lf 86871083442310) (lf 108857020432396) (lf 86871083442310) (lf 86871083442310)) (lf 93696104730989123072213014) (lf 7449944145) (lf 9298023790048298139676)) (node (node (lf 837756402579759250) (lf 103364025614356) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325103) (lf 17249050875) (lf 891811142442729492)) (node (node (lf 1318945) (lf 122056528871456) (lf 1318945) (lf 1318945)) (lf 5302181903) (lf 3277083) (lf 13288128563))) (node (node (node (lf 4630585349) (lf 108860778528776) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 1153049056546455620) (lf 12819243183) (lf 12819243183)) (lf 15638241507) (lf 774711504548495400)) (node (node (lf 5570256915) (lf 1153049056546455564) (lf 5570256915) (lf 5570256915)) (lf 12953526453) (lf 2023669) (lf 9298276011418640646208)) (node (node (lf 51129505521685) (lf 6936696432321592819738) (lf 51129505521685) (lf 51129505521685)) (lf 96718788228420168508112928) (lf 9445881518900173848766) (lf 1153006175592538138)) (node (node (lf 7084274890716363292816) (lf 122052099571748) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 16376307922) (lf 3522871) (lf 974940))) (node (node (node (lf 10134560903) (lf 8560289124092278980616) (lf 10134560903) (lf 10134560903)) (node (lf 11215908654132681343016) (lf 130849266434128) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 7047258153) (lf 1026926277821235264)) (node (node (lf 7822230220957885309060) (lf 96766553096206) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819325083) (lf 16712114357) (lf 135798813491208)) (node (node (lf 1302559) (lf 1153006175592677402) (lf 1302559) (lf 1302559)) (lf 9445602263833815416992) (lf 1157564759124410592) (lf 108863664209956)) (node (node (lf 88255274414894044227608580) (lf 891809489417191472) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 53332555767837) (lf 3342667) (lf 720650709317550088))) (node (node (node (lf 756688309946753158) (lf 87967104499724) (lf 756688309946753158) (lf 756688309946753158)) (lf 1466531) (lf 2072749) (lf 8264898035527627112476)) (node (node (lf 10330428900450345582600) (lf 9530212366) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 139100906021045) (lf 141303956185273) (lf 666610813599121422)) (node (node (lf 122606352326811) (lf 792721500716531744) (lf 122606352326811) (lf 122606352326811)) (lf 7047094343) (lf 3293453) (lf 891816092325429308)) (node (node (lf 128104447402121) (lf 1071960072789721148) (lf 128104447402121) (lf 128104447402121)) (lf 105785658228184424395685918) (lf 3424615) (lf 666607517010395144)))) (node (node (node (node (lf 286739) (lf 1071931485487136776) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 122052099571780) (lf 33538393350157) (lf 33538393350157)) (lf 17181712606) (lf 3416479)) (node (node (lf 88520417992841) (lf 655372) (lf 88520417992841) (lf 88520417992841)) (lf 1515671) (lf 7449747505) (lf 9371909845535072895004)) (node (node (lf 102265185853586) (lf 108861583835156) (lf 102265185853586) (lf 102265185853586)) (lf 17114325167) (lf 2089087) (lf 81370034888724)) (node (node (lf 10625612834976808796184) (lf 1071944679627128864) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 663631) (lf 3277089) (lf 1112519963132674118))) (node (node (node (lf 2483200005) (lf 74772965359624) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221903) (lf 122059079008326) (lf 131403519221903) (lf 131403519221903)) (lf 108203214782563847118798918) (lf 810742500590780460)) (node (node (lf 14161191059) (lf 693632413309550606) (lf 14161191059) (lf 14161191059)) (lf 12953526425) (lf 2056439) (lf 9372081019704308629600)) (node (node (lf 33537050976269) (lf 10335059994) (lf 33537050976269) (lf 33537050976269)) (lf 106115557171377) (lf 8658083965) (lf 891800691847618592)) (node (node (lf 2617548835) (lf 15570108452) (lf 2617548835) (lf 2617548835)) (lf 12618104419007622332438) (lf 3350935) (lf 15972810803))) (node (node (node (lf 11208351879) (lf 9529573388) (lf 11208351879) (lf 11208351879)) (node (lf 864788446912544936) (lf 14898937948) (lf 864788446912544936) (lf 864788446912544936)) (lf 136904835916005) (lf 1117015862554853472)) (node (node (lf 5838725143) (lf 891790796243107854) (lf 5838725143) (lf 5838725143)) (lf 35738222026805) (lf 16443547829) (lf 16577003528)) (node (node (lf 52229017165847) (lf 84668570009626) (lf 52229017165847) (lf 52229017165847)) (lf 811075) (lf 1157563659344150720) (lf 127550328561700)) (node (node (lf 15503515811) (lf 999895880608383024) (lf 15503515811) (lf 15503515811)) (lf 12839366271999406669852) (lf 3539287) (lf 74772964802568))) (node (node (node (lf 221195) (lf 891809487940616204) (lf 221195) (lf 221195)) (lf 31339638464533) (lf 7449960495) (lf 8412490002516081475612)) (node (node (lf 88520954912905) (lf 140747018862606) (lf 88520954912905) (lf 88520954912905)) (lf 9298023808194401697964) (lf 1121531563521933496) (lf 846754799298174990)) (node (node (lf 122606352326799) (lf 846764697050382368) (lf 122606352326799) (lf 122606352326799)) (lf 7046995977) (lf 3244303) (lf 103360267518003)) (node (node (lf 128105521160329) (lf 12617220156) (lf 128105521160329) (lf 128105521160329)) (lf 123160269340830) (lf 3441009) (lf 6936669400828223897608)))) (node (node (node (node (lf 1204357) (lf 103363220307976) (lf 1204357) (lf 1204357)) (node (lf 1548461) (lf 15570108484) (lf 1548461) (lf 1548461)) (lf 6913040483) (lf 3441023)) (node (node (lf 87970662170760) (lf 130849266335756) (lf 87970662170760) (lf 87970662170760)) (lf 1564823) (lf 8657707057) (lf 9298113870836938735660)) (node (node (lf 33537319477275) (lf 1044916484390387732) (lf 33537319477275) (lf 33537319477275)) (lf 35738222010417) (lf 141304358985951) (lf 84665818185754)) (node (node (lf 88521357631633) (lf 999895880608120868) (lf 88521357631633) (lf 88521357631633)) (lf 102157552558725185994768402) (lf 3162407) (lf 2023504))) (node (node (node (lf 1105927) (lf 9127559176) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 999907975236386886) (lf 16040452239) (lf 16040452239)) (lf 131407277777063) (lf 1116987275252531244)) (node (node (lf 83418980732527781374738436) (lf 720654010268516366) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16711622809) (lf 1859763) (lf 639585921863368712)) (node (node (lf 88521223397525) (lf 8560081968405024210970) (lf 88521223397525) (lf 88521223397525)) (lf 141300197728417) (lf 8658067577) (lf 87967104655392)) (node (node (lf 55528357437477) (lf 891809487940780080) (lf 55528357437477) (lf 55528357437477)) (lf 122609976533143) (lf 3293509) (lf 130849266434099))) (node (node (node (lf 1122313) (lf 846761396367736844) (lf 1122313) (lf 1122313)) (node (lf 864788446778294416) (lf 127558247841886) (lf 864788446778294416) (lf 864788446778294416)) (lf 128108541542568) (lf 1144050654458658936)) (node (node (lf 7895918115861830975622) (lf 999877188910612494) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311917) (lf 974951) (lf 98416625664012)) (node (node (lf 34636696870927) (lf 10335518746) (lf 34636696870927) (lf 34636696870927)) (lf 98531217821735768159698950) (lf 3358983) (lf 891809487940640816)) (node (node (lf 26940786647049) (lf 127555160834096) (lf 26940786647049) (lf 26940786647049)) (lf 1826911) (lf 3342685) (lf 5903597689503081414664))) (node (node (node (lf 9887652997285959254020) (lf 891816085010481164) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1098981675520925874) (lf 69826438324271) (lf 6641611578635998052380)) (node (node (lf 828750302635278484) (lf 84672327663636) (lf 828750302635278484) (lf 828750302635278484)) (lf 4362592315) (lf 17114833147) (lf 135799216046094)) (node (node (lf 105014032031887) (lf 1044923081460056096) (lf 105014032031887) (lf 105014032031887)) (lf 745551) (lf 3227925) (lf 135802974158916)) (node (node (lf 1044936279962468488) (lf 140750105870396) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1843297) (lf 3424627) (lf 693629115579973640)))) (node (node (node (node (lf 89070240841860) (lf 74772159954952) (lf 89070240841860) (lf 89070240841860)) (node (lf 61026184060943) (lf 130849266434116) (lf 61026184060943) (lf 61026184060943)) (lf 126459139874978) (lf 810733704497758236)) (node (node (lf 1204243) (lf 15570108428) (lf 1204243) (lf 1204243)) (lf 8120639541) (lf 958515) (lf 9372062976718496792620)) (node (node (lf 33537051025421) (lf 127553281785876) (lf 33537051025421) (lf 33537051025421)) (lf 70922862567457) (lf 140203773386943) (lf 10335182874)) (node (node (lf 106113677893777) (lf 130849266237476) (lf 106113677893777) (lf 106113677893777)) (lf 51132995625029) (lf 3359031) (lf 122053777408080))) (node (node (node (lf 4764852231) (lf 140746616209416) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622121) (lf 15972810832) (lf 35737416622121) (lf 35737416622121)) (lf 9076843046387410583718) (lf 1035926880006225972)) (node (node (lf 6641530511650192507012) (lf 78069889269774) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11585104751532957909018) (lf 8389566549) (lf 74770213535752)) (node (node (lf 87971467575444) (lf 84667764604954) (lf 87971467575444) (lf 87971467575444)) (lf 141300197630113) (lf 8658034753) (lf 103358119960612)) (node (node (lf 88255274414894044227608610) (lf 999895880608284720) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 8255168603) (lf 3424585) (lf 1071984266676387944))) (node (node (node (lf 6198790635083801870468) (lf 846764694902669324) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 417827) (lf 140753058660456) (lf 417827) (lf 417827)) (lf 8255299691) (lf 7895918118056491204636)) (node (node (lf 10330320810210796666888) (lf 9530114062) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 95509714830349899516968988) (lf 2023655) (lf 1466380)) (node (node (lf 86441664369572064459407374) (lf 140747824168986) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 126458200121478) (lf 3178765) (lf 16577331248)) (node (node (lf 57727649128457) (lf 1071953475720151088) (lf 57727649128457) (lf 57727649128457)) (lf 69825364418591) (lf 3318163) (lf 78074452492296))) (node (node (node (lf 9961593105863866925062) (lf 5369266188) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 466967) (lf 16040902830) (lf 9297969746852769595420)) (node (node (lf 85232590831888008332066826) (lf 9932406804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8523341871) (lf 2072701) (lf 78071500005390)) (node (node (lf 122608365592719) (lf 87967104892960) (lf 122608365592719) (lf 122608365592719)) (lf 7449747535) (lf 3522841) (lf 2023492)) (node (node (lf 12550791331) (lf 13288128580) (lf 12550791331) (lf 12550791331)) (lf 70925010329681) (lf 3252619) (lf 720650712538939400))))) (node (node (node (node (node (lf 155655) (lf 74771354386440) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 1153030364848504900) (lf 1417261) (lf 1417261)) (lf 70925010313249) (lf 3187075)) (node (node (lf 95667176464518) (lf 13288128524) (lf 95667176464518) (lf 95667176464518)) (lf 1515699) (lf 7449944113) (lf 9371810766343270563868)) (node (node (lf 86871888846994) (lf 81369229721620) (lf 86871888846994) (lf 86871888846994)) (lf 12819325087) (lf 17249050869) (lf 81369229582356)) (node (node (lf 35736342749209) (lf 127554087092256) (lf 35736342749209) (lf 35736342749209)) (lf 7449862223) (lf 3440927) (lf 13289021510))) (node (node (node (lf 1409392645) (lf 8191246156226359771144) (lf 1409392645) (lf 1409392645)) (node (lf 11879702671) (lf 13288210502) (lf 11879702671) (lf 11879702671)) (lf 16443580645) (lf 864783497096069160)) (node (node (lf 82814444134824463330082835) (lf 666610814739972110) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12416622761) (lf 2056437) (lf 9372062987713613070400)) (node (node (lf 33537319477261) (lf 87971265249306) (lf 33537319477261) (lf 33537319477261)) (lf 106115691323553) (lf 9408965512754617893054) (lf 87964353069088)) (node (node (lf 8265006124671624773784) (lf 130849266335780) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14295908500) (lf 3359035) (lf 15570108467))) (node (node (node (lf 11208302727) (lf 8781650052977196253192) (lf 11208302727) (lf 11208302727)) (node (lf 97318524493969) (lf 140746079043664) (lf 97318524493969) (lf 97318524493969)) (lf 991337) (lf 1116998270368809024)) (node (node (lf 2080579607) (lf 8560081961807954444302) (lf 2080579607) (lf 2080579607)) (lf 16845856923) (lf 16980549861) (lf 9127223304)) (node (node (lf 18144022454287) (lf 891797393983979546) (lf 18144022454287) (lf 18144022454287)) (lf 565315) (lf 1157564759124410560) (lf 5369126948)) (node (node (lf 88859811084653856798556166) (lf 8191246178216592326704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 68725987057693) (lf 3162451) (lf 846751500762972168))) (node (node (node (lf 756688309946753156) (lf 1071944679626637324) (lf 756688309946753156) (lf 756688309946753156)) (lf 1466515) (lf 16913301676) (lf 6641602571436743295004)) (node (node (lf 88520954929301) (lf 122055320911886) (lf 88520954929301) (lf 88520954929301)) (lf 103916399599773) (lf 1153058410315284712) (lf 693632411363393550)) (node (node (lf 88521357582479) (lf 96767761055776) (lf 88521357582479) (lf 88521357582479)) (lf 5436399625) (lf 3326221) (lf 12616958003)) (node (node (lf 101716705222793) (lf 108864268189756) (lf 101716705222793) (lf 101716705222793)) (lf 105785658223678075989245982) (lf 3359083) (lf 81372987424776)))) (node (node (node (node (lf 548883) (lf 96766150443016) (lf 548883) (lf 548883)) (node (lf 33538124849165) (lf 130849266335812) (lf 33538124849165) (lf 33538124849165)) (lf 15101313184) (lf 3441021)) (node (node (lf 97316511015049) (lf 6174670860) (lf 97316511015049) (lf 97316511015049)) (lf 2023609) (lf 8657903697) (lf 9371954881531346681884)) (node (node (lf 1286173) (lf 9932767252) (lf 1286173) (lf 1286173)) (lf 17114325151) (lf 70927023726687) (lf 1044916484390150164)) (node (node (lf 10625756950164884652056) (lf 96761587040292) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 794705) (lf 3326241) (lf 655411))) (node (node (node (lf 4630683653) (lf 999873890375827464) (lf 4630683653) (lf 4630683653)) (node (lf 11745419407) (lf 127556637229126) (lf 11745419407) (lf 11745419407)) (lf 108203214782563847118569510) (lf 864785696119324716)) (node (node (lf 1220629) (lf 84671925010446) (lf 1220629) (lf 1220629)) (lf 16711688377) (lf 2023635) (lf 9372081032898448162936)) (node (node (lf 51129237020685) (lf 792718201376342042) (lf 51129237020685) (lf 51129237020685)) (lf 141300197728441) (lf 8658083961) (lf 87966299349024)) (node (node (lf 1368227) (lf 15972810788) (lf 1368227) (lf 1368227)) (lf 122609976631495) (lf 3440961) (lf 16577839214))) (node (node (node (lf 13355835527) (lf 81369229328396) (lf 13355835527) (lf 13355835527)) (node (lf 797232803100295312) (lf 15570108508) (lf 797232803100295312) (lf 797232803100295312)) (lf 128108608659625) (lf 1135030261064368224)) (node (node (lf 10671562903) (lf 78070694838286) (lf 10671562903) (lf 10671562903)) (lf 68723839311931) (lf 16443416757) (lf 1044909887320383496)) (node (node (lf 34636831121423) (lf 999883785980477466) (lf 34636831121423) (lf 34636831121423)) (lf 6778691653) (lf 3162371) (lf 130849266098212)) (node (node (lf 8486285992611741450374) (lf 1071953475720052784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12839492374438441861148) (lf 3178845) (lf 999873890375270408))) (node (node (node (lf 1206980094170578948) (lf 96762392346636) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 33538661720085) (lf 8523735087) (lf 8486276978811053899804)) (node (node (lf 101715631349909) (lf 1071934784022478862) (lf 101715631349909) (lf 101715631349909)) (lf 9298023808194401697948) (lf 8523849851) (lf 78069889392654)) (node (node (lf 122608365609119) (lf 8781496943784004911136) (lf 122608365609119) (lf 122608365609119)) (lf 7047094281) (lf 3260687) (lf 1044938474622779443)) (node (node (lf 828759099802173576) (lf 122058407919676) (lf 828759099802173576) (lf 828759099802173576)) (lf 139653010940062) (lf 3482023) (lf 7305604282303086018568)))) (node (node (node (node (lf 1335429) (lf 846751502910849032) (lf 1335429) (lf 1335429)) (node (lf 12685025453) (lf 15972810820) (lf 12685025453) (lf 12685025453)) (lf 15504023779) (lf 1144008871808360492)) (node (node (lf 96766755192968) (lf 140746078945292) (lf 96766755192968) (lf 96766755192968)) (lf 9076653869361316282518) (lf 1657395038999347280) (lf 9150593961442522431532)) (node (node (lf 51129505521691) (lf 1071938082557263892) (lf 51129505521691) (lf 51129505521691)) (lf 35738222010401) (lf 141304358887647) (lf 792718200235491354)) (node (node (lf 123705863954577) (lf 12616957988) (lf 123705863954577) (lf 123705863954577)) (lf 14430150867) (lf 3457321) (lf 6174670899))) (node (node (node (lf 1006706695) (lf 122054918258696) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 753744) (lf 131403384938639) (lf 131403384938639)) (lf 128108608413863) (lf 1135001673762045996)) (node (node (lf 83418980840616371656237074) (lf 720654011073822734) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 9150449853405299277976) (lf 1728691) (lf 666607515064238088)) (node (node (lf 103914654638235) (lf 8781442897289941483546) (lf 103914654638235) (lf 103914654638235)) (lf 106115288670369) (lf 8658067553) (lf 1044923081459916832)) (node (node (lf 55528894308389) (lf 96762392510512) (lf 55528894308389) (lf 55528894308389)) (lf 6376104027) (lf 3342661) (lf 140746079043635))) (node (node (node (lf 1677795335) (lf 84667764260876) (lf 1677795335) (lf 1677795335)) (node (lf 1466419) (lf 130856782774366) (lf 1466419) (lf 1466419)) (lf 136355080093864) (lf 6641530511643681980440)) (node (node (lf 1253401) (lf 1071934784022282254) (lf 1253401) (lf 1253401)) (lf 95507501207548606221221916) (lf 974935) (lf 12012781580)) (node (node (lf 52228882915343) (lf 122056126218266) (lf 52228882915343) (lf 52228882915343)) (lf 15436792007) (lf 3383707) (lf 96762392371248)) (node (node (lf 57727649128485) (lf 130853695766576) (lf 57727649128485) (lf 57727649128485)) (lf 69825498701911) (lf 3162463) (lf 6936615357632695353352))) (node (node (node (lf 1171471) (lf 12616957964) (lf 1171471) (lf 1171471)) (lf 1098979476296319124) (lf 140203773452463) (lf 7084360458003596869660)) (node (node (lf 828750302635278472) (lf 720657309608706068) (lf 828750302635278472) (lf 828750302635278472)) (lf 4362592287) (lf 16980598971) (lf 78073312182286)) (node (node (lf 122606218076303) (lf 1071944679626932256) (lf 122606218076303) (lf 122606218076303)) (lf 12175328519692063621130) (lf 3375385) (lf 12013142084)) (node (node (lf 1044936280432255112) (lf 1044938474623041596) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 53332690051153) (lf 3473779) (lf 8191047997842755108872)))) (node (node (node (node (lf 1089541) (lf 9127362568) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 1044957166320730180) (lf 61026049777679) (lf 61026049777679)) (lf 1876069) (lf 954848892573876252)) (node (node (lf 1543675923) (lf 15972810764) (lf 1543675923) (lf 1543675923)) (lf 4362543129) (lf 1007667) (lf 9150593972437638709312)) (node (node (lf 51129237069837) (lf 130851816718356) (lf 51129237069837) (lf 51129237069837)) (lf 70922862469153) (lf 9445881521099734106334) (lf 12013748250)) (node (node (lf 123705863938193) (lf 13288128548) (lf 123705863938193) (lf 123705863938193)) (lf 51132995624981) (lf 3408183) (lf 130849266335795))) (node (node (node (lf 4765048839) (lf 999873890375925768) (lf 4765048839) (lf 4765048839)) (node (lf 3288719401) (lf 17180917840) (lf 3288719401) (lf 3288719401)) (lf 9076870067985174806694) (lf 864793392700719162)) (node (node (lf 7822122132367603810436) (lf 78070694576142) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819341499) (lf 16980582645) (lf 846751500763291656)) (node (node (lf 103364831715482) (lf 10335322138) (lf 103364831715482) (lf 103364831715482)) (lf 7121298999747529801888) (lf 8657838145) (lf 103366105989156)) (node (node (lf 88255274378863047984037892) (lf 1044931877553078320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6376087579) (lf 3457353) (lf 1153049056546455603))) (node (node (node (lf 684626317392527492) (lf 891800691847462924) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 417811) (lf 140753461313646) (lf 417811) (lf 417811)) (lf 1630370142700265570) (lf 8264852999531353325596)) (node (node (lf 10330428900450345598996) (lf 78071500242958) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115557187765) (lf 2023639) (lf 12013240332)) (node (node (lf 88521357615255) (lf 8560289133987883630618) (lf 88521357615255) (lf 88521357615255)) (lf 5436399685) (lf 3195149) (lf 96763197677616)) (node (node (lf 89464347826477860678582280) (lf 8560289146082511536176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105785658228184424664186958) (lf 3342687) (lf 8190993954647226564616))) (node (node (node (lf 9961593105864873598986) (lf 557068) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 516147) (lf 17047609518) (lf 9371756723147742019612)) (node (node (lf 85232590957989897477251082) (lf 792714903646765076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 12953575611) (lf 70926889361469) (lf 98416223092756)) (node (node (lf 8191075032088930599054) (lf 999887084515360800) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5436465167) (lf 3162395) (lf 127555362160708)) (node (node (lf 11678351522) (lf 108857825738820) (lf 11678351522) (lf 11678351522)) (lf 53332689952801) (lf 3375481) (lf 87970057289736))))))
set_option maxRecDepth 524288 in
private def p16774 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa05fc0bd099e02fa580c4f705912a360b68ab2846f023411b8a8d15652bfe0468a9780862a5a57ec56b0abe01c257dc0bd017e133c13a4af9836210a257bc42b08f9031611a82048183031400a80c095eb084c0ff4af382c2022a578c161150d2bbe1d180b495db084c0f5824e95d7157c03a405d83c20172283c5070971149e2b5855f00e513e62a6854b087713d42934309861213e42934393884e0e4a20bc417087516462c8856100e92a261c58a8895d302740804ae787720402572c3b7079929be0798a6e95c70ed406a45b78b6e2b862b3806e860b0c1456841a9867a102c1288255044a0784075816903512b7e050811b01f92b162b4807a957f16142b7807a954f10cc1ab4a9380920072545c1ab157d2a2601b8a7a83530cf404981a8950f04d42544a73844a0a5a432c44d0a99094e04981eb04a5120624083f108560eac1aa4613877203fa306c12f004e01d22f7c1350bdd18261d183508c0f145c2a4460381d60782300c57f0772040400785728bfb0ee40508100866f0c9c19b45fb804201ba2fcc0ed10c917de1df84e081df00dc03d40e781ce03bc14b41b38366153a2fac03700f917ce027808a8bdf02ac05f45e7886a073a2eec21d09dd175e0ab84d50b8f001c03d41e183c2079c14b45c3809e02122d8c0370aba15a403e45ad85722b12289c06d154d1386013860089af00cc54940cd89ae033226ac06d151510be26a842e885b13542164351868e0d4215ec25b0579134626884e089c7134427143ad89ae0eb2269c4d30a250d561a4835481f701b407d410180da040207fc06d01fd03f603680fc80ff01ac03f407980d601e203dc06b00f501be034806e80e701a4039407580d201d22bec5b10af9167e301859e8ab3180c2ac45518c0615422b8c5ad0ae10dde30483768b7f17bc2df45c18c1a17ca053c60d014d117e309845e8083184c02045ab8bba16aa008c5fd00210e5630383948ae7181c2b941c78c0e071a2a7c6070a9d168e30385d6894717ec25145a18bf2128a2cfc5f5094516562fb84a288bf179c22f43958b8e0e521bbc5c306ed15ce2e08376850b168c14245598b420a122aac59f0509071e2ca81c6814f15cc05340418aaa01022a8c559008100462a880108a9f153c00844ef870a01ac53942fd85fa13ba542c4db150d2a0e26e8a889503136454045e989b22a0a28fc4db0a3d149e26d85268a43136c29044ed89b213b2274c4d909d1139e26c84e68a4b136c292443d89ba10f221fc4dd087d10ee26e843a88a7114c54245db8bd2176a300c06902320284300807495bb079c0f0816302be0a5a56dc22d08f90cde19b893895b313dc1014939808a24e24b6c3270456094a49cc047052d019e0f5806580ca004c0334925845207fa11bc04d046e021a43cc171052d17460f682968b4b0a142d885a48b0318242c0458b8b16174242ec45908ae105c21f4855924a217442a811710f124964928113025224e2492c96d023e24922afc6090abd2b5e18f89f494cb098c5324ad584660a5a569c04310cb00cc02e42c984c60c1c164485b90ca049c08a812b10b524a611a808a90cb2194429c1330242214a432c865023a24a2568c26305912b3e13480c28bcb180c2f245f38be6128a562c23515892b360bb84a88b7b180c2de4acb817215d62fe85748b97180c2e54ac9846a11fa2c7c5ad0b1d2b1e18c8190958b0814561c01901152b0604e80b8957f0ae41024aa388162a8a55ec51708fd2aee1fc83ce957303b402f45a98bd216a22b3c5ad0acd16362f4858c956f18242e84ab58086026a559c043011a0212558c02100e12abe26f84db07e52ab6219847c95570244554c22d010d2a9e0898a8f014218022c2c5e90b092a962028a509547145c1f74aa180920d6a27dc2c309f50cae195833b052d2a7e133826500392a760ea81ba953729342028984953310cc1ad4a97846a021a2cdc5dd0b352a56533835a952707b4548c0f100c52a3e0348027024601ba07ac06100be0ac407a4a8d82ce05ac14b45e389b60c242f1452389b6148a277c4ef09a614b423785128b8b17141bb455b8bfa156a275c4d909d51846309861095170efc0ab80fc8c0b165c038460181fa169e2bf855c8b2f159c2d685b6884b184c2d34393884a12e2066c0cd07260eb2151c30d08f90a5626d84f50a3d060615184d10301077e2d786030c0106060ef84e30b2e17bc302417f82fe0a540c0458b8c12162a2f8c57701bd155e2ab85f109452a2620b843c8bc713e4291459d8aae1674142457b8c26178a259c4b3052d15e615081df01c6165c2f785788aa7154c2bd427584c209d213bc26104ed0aee12d82ba950f13d4290427384c209ca542c4d909822a0a1a2c4dd039a106c21d4343868a0a241a145b382ca12a6055810687530ce41948296874f17f42d941f7874e12a41d441f383e60a2c0fb4a83856613b2540c4c109cd29fe114847c94fb158c2e9c5e90ba516d62da85938bba164a53dc21d00f929ae0148a6b00e301a403844eb897e13aa03ec06b00f906fe01881d7084206fa53cc227010d29de00c801703d601822dcc6070b7129d606c818e94e700f403e4a718aba15a6303856894df03ac14b457f8c0e15fa536c5810c1215aa535c1bf14d315842c8c5fd0b21299e26e81c9052d299618484f90591298e0f481e3052d) (ReplayFast.packedGroup 6 0x1d0e0118a9c82df102c0b7472d805e2daa1cac05115c50d2e1a583948c1300bc30444e3842a2cca14ec29d09c503de06880f68bfb059455142eb823617f213ac2eb04e91c7621086b380561aca384c09306620952363c4210c0700ac107860300e10f2e1e587a28d672c1c10586038aca164c5d345c5876e0f822b6c47507c50f2e1e58acb0e1112862ae85a307c5127e23783e287971e3c1af8337093e00cc12b871d0d661e1402483cb0e6203b4543816302be0da403185d10f4d0f2e1af83cb0f5a1e1402483370e3a02ac359803304ae2d3c09484050ac616341b4848d0f4e1d640f584d700c6035c074818f028a04341ad84371635127e363833715960f2c3d6838b00560d1c035825f04ba00dc0088b3b0e121c742b6810f026601ec3b381451751117e1068ba287970cdc38e8acb0e121e3c1af860300d60f2c24f836908bd127e1a3803500922cec094872c88bf1e1454c87a68797180c3c7837f08d200ac1a3806b093e127425085ef0b660e6c5d58035007a2ae404983690eaa1d0c2b185670ba61d841fb83b7079617141e6849508be04cc58e47618f122a643dc47438eaa2c1c3a18a990e991d563aa8a990ec12eae1bf802b068e01ac12f825d002215b403d86c1828a2a1a301c78f06d60cdc56586c10d6e180c35c46c18f1e0d1c0358bad167604a41b586ba8c071e3c1a3806b0c0604cc59d8035007a00dc3608a9906d21b3a301c78f00562eb43018b9586d61afa301c13501560dfc1a3806b04be0974008856d00f605145ca45a7806602ac55c80ed026a024c03180bd054e07c219bc11f168e169c5d541a580662ae407681350c060cdc0d24baf84522e125d6c0370d8d17be01980ed0bdd2eae12f825b15cd2cee12f825d00562cec5a242a3854611e25d4c0ab17292b2e015825f04b22d241d18aca961300ac5848b48974f097412c802903852b2e0978acb0ac12a7612e825915392e9612e8259005206ea5d1c25b04b2049c18c82d68c072e8c02f860300c12e8e023804514de07840324b33857e0802596c3b716a52ae60198ab89623298c12a460b8aae182a088c11116212c8e10c8b3290b70e245964855871201ea308c3b71645150e055810489d704bc0968816899314942f1830305e10bf642d8854854b184417e4275854a132413a42b58a860abc2754285850a154c15a4b9386fe2b1656285fa94d329a40e14b8b87722e2c2d3807292af05444ab44ed898a13b21bac37501f9156601c803b0ab113b615484ec819303245c94ba180ea0b6c2d4c5a90ac52e4e0638b9306eb0dd403d4b9f973e249c08f8982973f044c0948954973b156c02d4b9b973622e40a488e69737055c0a3898490b3046c42c416f8a3205bc1f745718ae2177a5ccc029160d2e5e089806e972b0b040824b938146031c07e4b4382722d0a077c38901dd2ba615c8ae894eb049453a4b9180320d141ad41a582c60692139c2a704e52e3e0958ac6971b013c54c4b8b823e03f25c4c37d06f628825c3c25b05f216925c2c2c104012e0e1dc811701f92cb61db85a30ad20fec5878151006a2cb25c0c2c104052dfe0948ae1879e2b842ea4ad1840a08545684b7d8b4e01ba5bdca63052e2de6196824c84fb142423340e596a201ca058c29b01610376072827d01b92c4e0288b1296ef175c2ae4b75823a175a5b9c01b002e030a5b8c11316892dbe027835886830ab41a04b6d836a06dc16e40ef82ae03ba5b5c12d00dd2da6107807496cf0c3c2924b5f871e18c2080c0a1004e2d7c0804b6596ca289c1b589fc96cb0d8c1b38a0896c700ac0384b6186fe01f22ebc57f0ad20e242eb4aeb83ae09bc0e244d586d223a2267c4cf09aa15ac0018aea96bf16142b1807496bb28ec41c8b5b86d62852268c37f00fd12ee25d84d096b3137426d847894db0d941b08a0889ab133c53684d496af0da41b289fc8f0f1e1c1af877a927324e40314ac5806e2b142ae4b4b826e2d2a5aac11f077203f25a9c12f16922d4653e83cc86ef0edc1bd8376969f00ac59e4b4d8a1e0f8a02eca6f00b92b7e1dc8ade80bb024c02e4b4b8582042e085801b04052d26013812f00dd2d1e08f8b45805601ba5a1c0ab0582042a225c35f06c620aa0c0c0590896060215ac0c70312038a07bc2b501ed023e5a1808f01221ffa5a1c967011a203a2f4c049153112fe2a58549097e17a2271c4bb09c52d0617f8ad081bf013c04340b18162037a291c103059113d627a852295770edc55d4b27964e12a259fc021167b04a403745b3826a16ca59dc0110ac1155619e8254814f029c2aa45998ad2166259cc38902a201fa59bc437052d2cd62b48b2e966707441274b3182f60212597c03d070a01ea596c3e116570eac1ac4b29843a01fa53dc38b14f5134614e84d0964f0c1c0854b1782a20fec58b4b25828a12a253cc04314f117460f285d096470e1c2b94ad5845e2b52590c17b02fa0a5a572c3fb15c929e60478a78963f02b41d78398963b182c281487982920efc07e404d8096013414b417582ea21e258dc2c5052d2c660788938962f2c3c0c7858d0add2c5607482969627014c14b4b0f87122c3a588c0a101692c3e0a8807a961b00f41c2814702262c2e03d8a7100dd2c262cb8608960f082c038441d836210720d9c1b301712c1657e84ee80cf024c0334b03844607fa267c38902ae)) (q (ReplayFast.packedGroup 6 0x28dc1d1890e8d8f237435fc35f11b51af62198a7e89eb044c0a484f48d7717dc4a546b98226063a35bc1750be51ace0898b7d0d65030e13080c2877b11741de85728d67044c43c46b188d60f7a33fc14507cd19f61318265040902b605683a48cf705b404545ad95be16b417543f1875605142e2411b87720e8c08d83cc82d7137c26d83f082cf0d6c2e1843702d6059c33cc5d114de01922d6c1450b590c0e18185248ceb10144e8435d88720d72333c3a313050b7e11a8ac905be022a331cad503fd195e1fb88028c070ffc1f145a986f20dec4e34591808624a22c3c0cf052d154607480a901a9148e1ff8a9a8a43135c59b835a81b3045c01280d901422bba27bc517159113d618f840103210f860a483bf07c10b6e09283a315c901b603682da899b0b0417844cb86d20d7c51744c7824e0642258c407094f0c740c8449d824e04cc4be445f828609d409f444994fa01d2025c04b16610bce19882f2888f137426f804f06b911164b7813313190e5e1cb83a488870fdc2018848879703b4569433789ba0d72187c48910790c160948ae485cb0dec16dc3bf0ae50aae51d836d10550a061dc83b7129d09e61df814901fd096e113820084b30d3c1e9415d844e2e12020c3cb0df20b940ae82db0f1e1e8c19b8041040e00ac03885650b56164c12d825904f20aac38c828105ae090c5d242798f462b2c0c0836b15e21ada0c0c1611565057617282db02ba1cbc13c89ea82bb0104103802b00e215942d5859303021d0c38e815d060a1afa0aec041040e00ac0ae43058ede0d7c3b185e9091a1dc2172c7590426010216fc1450a1a0f8a16dc21500830f2c02086f884f300ac13c42d580ea16a416b42b18056082c2c881be85570aac19b81330e310aae3b6811d0e4106060c0873c8507010c0468ab885031c5419b874a8303117c39340418082107c0c087590d661d2213fc203060a07fa0aec0710aca16ac22f8730808306041e5846709fa0574140827f00821d5c14189ea85030a0419b8acb05560a0c3818af10e310a0e12d825900560a0a155c71715e21c02020c25b04b200ac13f80410e521cac141c20d02662e82140c25b04b200ac3b6875f041a01c42b285ab05b604b408e870d15e21c8213fc02b0eda1d7c39a8279841a117c2d4807082bb119c0ae82790f2e0cdc565871b15e21c1a13cc4670a12060413c8337159609fc5788701092a1c4213fc717092a1c9213cc2ab08cd057628484fd02ba1e843cb872f066e2b2c5a781290e361c1c2b181390ba62b3455d879a82bb142427e818107960aac0ae804186d601020aec729092a1cea020cacb066e0a0c13c828104fe0d1c0348b4f025210142b18b3b0b1a174c1e7835f076e154402085870aee0574070818e855714243af84950f6d06061e581810df109d6055810c84bb129c258842884af137c06982968497142427a41f582e2298a0dac43315b50606172822703fe06bc37281810317093c12882ab03e906060c082e50122062c39b872b0d8e1c9a0c5c18105ca089c0ff81af03620064100825704b2062c12681b50852129425384c7098213345a0808b0d72148c0b8867d0cf6198c1d484490a6a1efa0dac25908ce13dc13a808b0d72148c33c86670cc611140da874c831702440c082e5044e07fc0d781b1002e006400d82010dca09641a38069049607d415382b10566062c21484c70996030c0a186b9167619ec33386770cfa195c16a8057088e20620c5c2590056119c27b808b0d72148c0a2806f0cf219ec33b8657017a158c221818b0b1a1b3c3d88a750e1d060611381ff0032021c372809103021aec1b5872e8303024411384e3170a0b940ff81af03620064100823b0502127412b825904ba093419682e305c20b7c2338429094a130404586d1052e198c33d80cf0302195a12ec6e503a2092c0fa82a705660c3c20f825c861f0964233850905d21b4433c867b0cee110c29e87be85cb089c0ff8019010e1b9433f822703fe0064187809105ca080437286b10a420934301846904b2119c27b827501162d042918177061219d435c872b02661cd235cc12702521db2358c72f0dda27aa290c227061e024417286e50a42180e20f860317291486187822701220b940ff801904021b9412b846709ee022c18382c902e2298c1b586b085cb08043728b8509c60b0c172841f0a4209340e8825d84ba19fe35e874684bb097412c802b0d720704397871b0b26044c2b2806e8a4311a412c833305c20b7c290867e8d7b0dac35e42e588d2119c172850915091ae612e8259005607042c9836b0aca1aec5cb86b885cb096423382e505d219fe33a86d10e260cdc39a46758cfe11bc33a46d18252044c390430f844e07fc00c86e5061e2aa4368836b0f3d0c3e12b80910dd20c3c3a787390ee21bb60938784861f089c0ff81af003208045ac8ac901162994187817702e2178c53183a904991ba61138257170a1ba439183370f691ba611384e303fe06bc00c820115b62d64564808b16f605ec2f185090666119c227824c8dcf2be410146e587961b943738a790dda04cc1e586e90f0b00ac03785650b56096c12c820f0c060b6c3b3c41f0dfb13f423346e794f21bf2372c3cb14f21bf419b8acb0dce2d0c37241a5812606923b0c02d15d51806036860089930a542644755823e2e2a080c1190201) (ReplayFast.packedGroup 6 0x15840048b9c8b2b07dc0a1861e80170e2403585690ae6002c5874589809214822c2c179058a09d22c1c23502ee0e9229fc1470cbd13ce1c58b28896f08445d744b5925e26f40ab88c0895f006400b806089570e8c30f44658a7a1192252c52f0a6614b435244658a721aba231c9b913a20e8c48040f7805603dc03a445f805616dc1a844558802143c3118b670ca10f360a883f7076e0f342e785d50ad2163c03f824103210b9e08682e70285042622f8108887f00ac1a38069077215cc2ae8204887b102c303441b823e17ea1dfc41f042a119a1d2c043011507360e6841b08790cfe0a38b2e85a31294257429385260b4434f85330d550b46298853f0d4d0a4e29e853b0a5e1a8a148c3f907fa28da102c11f00dd041601b8854818b013c1ad40a38066098413380ed0e7901b603681050cfa1d0436c80a3173215742b4821909261dfc11d829305220314378823909de17a43b940c5818a12343c0410585ca1d42061c37f0be901b6172806d0186004c019810506d20a4c14882050f5217a43c341058eb61b743858105011a1dc438f85cb020a2a342468ab3028a17dc06287ba8187030c37d8043153d030e08284ab096e0b4407683a501850b462df837f00ee165433e8589040e0864168803106be1b6c3b2870500e209bc096855d0ac215a42ba807d0012001c3b6834f01710b4639f86ff0dae1bac538872c84cb086433e4205847219f20dbc3f7165903161328263018904162df81048113022c55a8088820b1da43998105024e04ac36f410588ca0efc399831904ca098c102823b05220a1c19f810505a2026411a83bf091a0d7c3c0410588ca04141df87330632099413182050432165411d8291050e0cfc2e584b5052613f423181b7046a10fc27980730aca166c122848d0926074422a87bc89e70efc24686e2836f0efc11d8261013218ec32284f300e61b5c36981b709de166412244f38aca15742cd85ab0ad209145b686ea88cb04141df87330632099413182050432165411d8291050e0cfc2e582610db61d1409380730aca166c122848d03a21e2c11a809905a213cc2318644820b0efc39983190b2a0994131820504760a44143833f0c4e185404d80810b0a1194082814304c609842c18676820b098c133810f024e045408286d488cb11942ca46278b2a0a44143833f0132185623282d08b97081c2ca45bf842a1656132826304050b4613182610c7618fc168864889e7189c0db863a89a700cc0f58062877f0b943ad42f5966a1572172c26504c6084c10140a38ef601b61b586c8801f0efc0a483ff06f6008417286b30226003c05280a30bf615742b1857f0b4601b42c6827907c20f8c279819105ea14cc26983670c2a172c1d6458984ca099c549458584ca099c0198a928b071a14168868086c30dac1b044b9903e0da441c44738b12063a213c54d0a92139428c829687070e0c51c43998b7e16521c1c3fb146d0d861b78a1484d3121450a41f594c60ea412a41b982ee022a07bc75f0ac1027653c80f7013a0d7c1b18808813b03dc53c81b9013a0d8c36241b986be03da0d8c3ff05c9057615c810c81ef29e407b880706ce266207bc78906ce1de404eca09013a0d8c07b410187f605241f140f794f21ff43e4882d025203dc10b822704b61d8c0ae82b900321fc408085850ac62d3a080c613028a022a07bca790f921ff441681290d860e0c1a9846913d6083c3b785650aba15842c983a706c220c412d8763042606bc0d8843f01ee0ae43e487fd105a04a43f8813f14ca180433784730ce503de3b181b1035e10fc00c81ab0036096c113803114f20b141638101083e109c53581c306a212e40e8826907360e6442e80f716e5040622a81f5011502765048363006229e43fe87e50f921c9c41683a3013a085c1d1803114f2096c0ae82b90fe202841dc82eb0202160c2ba83a7017206e4304409d905a1f243fe87270fca27ac0a1826f0ede15842b185750ba602e4572809d014220bc3f88177020d1e6e0bb82748f2f085c0ae478994f2207a3c2c44b14111dc60b0808484b7084c12d42e5877e05240898069070e1acc037800f0aba168c172846b07c51dbe0148b688edb04b41378a6900e91d8e1138af48ebf0e9c1a846f986d22272265c4cb0df1199e33388f88e2f085c38b44b383a20192256c4ad0965171e0a385c717051d66170810c8eaf05440c84709823e175a25fc517097d09fe56c827e8887110c41f83fd108511260f582170e11100e015813308921d3a12cc40309fe09623a7c4ff15751d360a488ac8e970cf410982548e93085c13e474786fa23c23a1c0ab0e7b04d405e473b844a138a37ec6fd04b11ce61938254895f12bc1d247379686047c456473587160efc0ab8b4c8e630544597472f8066018458c80648dd71bac27787448187099c061472b86720932254c13909511ca626e84d908ad1c9e09481230fd11c9628b8723845211fa390cac312491c7611385f28e37295c0bb895a8e330ccc126471786660942129c33d04a51c56099811d12991c4e5a189508e230d7c518470f94720d7c516470d947a0dac41d470788962d94412460d94720dac41b45978c1a165c304470394ba20f42f48a32883b10c420e447b89b611ea380c0ed00cd1be651d8361144d1bb626c84db0a951ba60b286e5826e1b4616081088d9f))) (q (q (ReplayFast.packedGroup 6 0x73453f401386be004a120c22915d9004e43f835f1336004c50a42078392119a023c19301ae24e2009c367048212e450880290026081c1078047167a2c342ae856909de08644f18b85127d011e12084b90026083c1a9866f0d56207a009c03d00520de41a98071103e15740f585690b7213bc5978219028a004c3378b0d0e62148450980470bcf131434040478efa136c50b84891432084c57a824d0036006400b81af0752198c074806280271df40f584db0126094c50c8489142e011c4b6806714ee004c2f38a6e83c7078c0f4804c897309041b384b8810f02443b182270032021a355c44913c51aa6137812d016d09061af82408d4b081449a4241937212341208a168a0b14142a344fb8a2a13ea120c24113711a7e2af8b3c848309041b3881f1422125450c869f09ee284a34fc87f04820de44cd8b99008615742d183f70ced090612088d087cb2b241f289288d3b15742d182de8d37005c031424184822842340c3ed07562bdc1aa4241848226e232fc1330e9d0906120887f007a0de44cd8b99092a15742b4807d0432284c55e8a18848321fc340803d06f20d4c120865f0cdd09061fb83b7007a0de44cd8b990052082c2b2855d08aa164c2d58569127e01f45978219048208fc0a286e513c604cc072839b0bde242413782d7151606ea340c367103d0f2e24989d0846f08dc0f683ca8c87104c1a186810c851a6610c808887cb051428683e48d2f29e44384695891a227a340c68113b20c744d9469395aa05141d24663820e198c0a1468d892a2972345c26f016d1a262468a168d070094018880a8d030c6456b467d846a07fa2c7c58f171d19ee10a827c8cf304ac08b87ec8cef0edc16f466f8cde25e2338c1450ea90afe15f8233040119be1af89728cc71d6408340a9803602a433146618572080226ec1ab03750c2e55f86128397080c18581ca879f0edc1fb83ce88f7137423d404d964201322f8c4931359150e4c48513891a259a23bc5050a0d0c3623b830c889f04d42a141c98392113c54144b9903e29e4468445582ae0e2408f8b0a85ef0ee428940bb87aa054422a40b78176000c05b41dd853e0bdc2f841db8972277c0ee81db1329062609481888cbf05444cd812900522c2a1bbc15106ed185628a839287bb0f7444a86151109181610e802b160914ce0678062805b00b4302437582260dd2232c53308c919760ef89b2884f1bb42134605841e1db2258c72910b90ef61c383bc834b04ac25840a381460692104c2090ec117fe0ab8926847308e40ff45b180da1dda2ccc145161506260a88b0a8223046c088818915bd14be00681ba86eb0034004857f0ad20dd21c1c523070513660248358821b0b0410a810d0405042e09b81610da102f61608215021502b606080ad01790dd60a38374855b0edc15643f3891e2762156c3f915c10a3e3678a08851b0d841558a08850f0a1c34d852f0d2d0a1e298853b0d390176144828b050e0a3c146805c84ef27544748a7910710346156830104ee0a5c06883f285ef031c17b859c84ab136408c8254809b01340454521927e25241af894a853b17fc14e449f8052083c0384377876e0dfc0358405093e0ddc236846b00fe15c41f1443d866a10f21abc4df09ba0d5a14cc20b0b31046608c812f12a9095648c811f11e909260d7822f03fd077e0ef89e2808f07ac049896d008d077e4f585b1102a29e430289f111960d7c4f385e913e6084c2d888150c0a27c412a809306be279c02481df049207ac3b5876915ea080400b81af05fe189c1a082990751095612a89f303be278c0f5876b0ed2019415689eb06be279c0248213049e0c041118297053303441ac425593c617a44f3835f13d5077e0f5865d0476084c12a824d13d6024c112822313da110443b89e306be279c024896b071600ac3b5876902522d3c2ae85610abe15a42ba849f00fa01fc24489ef000e053c4fa8359076a148414b890503ee050c14c84e5074602e434181df0d11197610c865184260932322c50d08fd18161b489e28b630dac4f14587846a18ea0e5c1cb0471014e029843906b513162078abd082509de185858680c313141548276808f018402380450cf1018602f806103ca29ba267c11f099d14fe1db83f715c1136e036879085df129423286a884c716c4558426184c6098419a82ee85f70bec063859c879300ac3028350878f045c29f43c5841626b21e1c3c3078e0f1434c43c787920f1c34943c5878a1a5226cc85110b2226208ec7f50f9a047440b435d80a60d721eec867013a217a155c36105550f6e26c84db0a890f5e1eb83db0d160f7434743db87b60f6434643d78cbe19741eb8660878719ac33883c30cd118fe1db83f7077511ce0a385d708e5127e0a883b706fe10142b585d9093e01fa2e6c3b50b0a162225dc02b15fa2c3a21dc22904010eee1d18b52838b2e6c4938957115d06f6011805a800b071400281bc875b044c2eb855d16e10c962d2857307ca17341dd83ac821b006c0864323840a047c5bb432184c20a9c14b430d861a10ea13dc32504f60c8a0efc32103be12ea31dc04f01be19ec04d46278092018a25cc1d503ba26b21b0c361097118560c2809c8c0f08d43904523830a148a2fdc0ab164d15460228550879702341e545cb89860e5a0d9c02d036516de5898a948b3307540108b9914d6) (ReplayFast.packedGroup 6 0x157438185690bae09cc52a41418bd201241c2809303be04cc1b48ab903ee0504255891c80bb08fc125805d069109662f484d480bb17a4024835500ba0da434689d480bb017412c838586d2293a12cc02b03be04cc03785630ba60da44d68a5d123a083c12c859686ab17a42fe82dd06aa0e061e58a4e86ab17a4024836914aa0fdc1db83bb123a014c2d3435389260fca1a4c23f067f0cfc2f48a15092626e219fc5e905ba28542478a188497092c11f85e9064f21c4249889c849709b411f824b16b2024c03682290426249421d8723049e05d416e801b035e178c0f08a6f02ca0e5217cc2130876178c39142dd81260b72136c093066209b216ec33d04d9017601980ed00ba02d2136c22904260942104c20913d508fe11f82368483107c33d423f807e267c01f823f0482221c13689fc81c709bc09680e284db015401f826d145600fc46d844113862e6424a855d0e0605ac51686ff0e122522136c03f145600fc46d822b16c615742b4844100aa00fc4e189e7092a04cc381826d1292175c516827388162af428b821909a205141f7426d826617f438783f7076e03941cd83a30bde2432120c03f0482094e26589fa848300fc11f8241007e0da451742419406124c4da423f839a024c120422b841e08aa11bc03f144d08ae10589b283c700fc443417584560c9c128416b8a1210f2080c3a304de038e29780b881471d9c1e9403f807e1b3a026c1e3049900fe01f80a3096e00fc05186d5042e136c0098353047e05ac11b822d15b629e423d847f086a013400980e3020228220b5c013070a00f40b589a100521b7c2ae85690b722cbc2778175028a08642f3423f807e028c36a801308921e12026c51d03c62de402641018a1a004c01586df0aba168c1b182810fe21ff4080882e82eb2cbc0d98013067e25fa0b5c01312fa268c378894c81471b3c00980a30daa09cc01f84db06a608dc0b581770426181a0b5c22904262bd423d843b003206bc56489290bc605d40f4872a81c7004c3228a0a8147004c4f582730146127401e83850daa00fc26d89a10052083c3b78b0b01c615740a2878504522bd423d801b0032041c0b5814281c7004c11f855d0ad2038a051c6d5002627ac01f80a304a609b42d9855d047a01ba051c133025a1e64505891106c6028c4164253807e084c21d82290daa004c39185e304a61e12142c401094d09ce125803e84db15a401f8b5909b6004c277821908fa11fc21a851d0f0a099653780668497084c21d8a650e4508fe5b180750052266211ec029004e23ea11bc6c7119d086e0908856807f00fc3674207846a2b2410a847d09c6092c10341bb8b6a08220d9c1510bfd027e2488a3e80bf0d4c265403f807e004c3c2403f8026272436d809f007e1b54376802904162e642ae85690da613bc597821904ca051402f8a8703662abc0b5847f0032147428d8ad103fd06ce369803d00261b8a0b5c569165e05142778219007a0e142dc847d08fe10ac21a851d06aa135c1d5855080bf15a436a86d3165e05142778219007a0e142dc803f01321314071816b0902017c28e80450ba21cba071c03d0026038c4bd84bb1471038e4b88b0f1419017e2b48b2f028a13bc10c803d070a16e4019848108fa147421a805f09ae2c5205ac0ab026a2bea04fc6db0daa00fc0198043153e2d6411b86ed173215742b185a30b1a010c009897b159216440948145080e28fc28b8a3907060e0433b403f802628dc0098a0900262724009803f0d9e1b745a4855d0ac215d401e812f16120e8c0348349013e1b6c0d980a11295027e009803f0d9e1b745a4855d0ad213bc10d85610aea15942d5859300560e1401e812f161605141b183a3161201a41a480f9016a06144d0820b0366003404f86e513d61aa413781bb03a608f407182dd05ae15dc2788425057902d601f86cf0dba2d242ae856909de0864097807700261b6c33189eb04de08fc139403f8026272401f8013141100fe22586cf0dba2d242ae857f002600fc46780b50b5a24f205ac013030225c40218b490aba168c2c18705141900fe02a86cf0dba2d242b185d30ac215d42ae801300822c244d0820b0e161c7c35d83a30afe009c097806906921bdc45683b90142138408d82eb036602e405a80c705f200fc13682848d77004c1a98a8d1566051435d870e8e3f1c2c0098027169215742bf85610aea158c2e983a3129604444bd470b87462d242b185d300260d4c38581810d8d1c2e38585830d8d1c2e387830512f51c161c083b707f60b7a203c31f080e064237fc13701791bee1fc88968c8b0d8c4164081828a020432283e28de300a458646ed802628da375c8091256269401084548dc728e422a894a8dbf081459e8926802302841758a8b00210c2e0ab830a867f00f40098b0f067e253a36ec013121d1b6e00989a08db3047c47946d78fe22d1c40e46d5802629b451d461d8416268230dc0ab003909ce04c81430c3609cc30e46d380262372080c38102011b3e009888c8d9306ac4f582150cf91b163f181330fd11b0e3f9811f02391ace50e812f12151abe094812312451aae094812713f11a662498a5a8d0306145c78319028a1a6412245518aa20a5a0fec1fd0039198e10a8b848a43121444f43658f3607f41d2401386ca004a25cc83b06f329e44754367890a275a0e6c213124a)) (q (ReplayFast.packedGroup 6 0x125427b8a5c833f25640cf8a54838705d40c78009011201e42f4804303762e642ae85a3092625040cf8a1f092a13dc51241bb94f226e20c7c18f001202241b485e915fe261a0c7c089001217a453c8a97011a070a0bac0890bd2002453c8326811300fc004808901a2125427b8a3281a329e44e140898012034433781e3007e02245158b990ac616342ae85a3008610140948591028a063c11580d7040e085434d867c81130024068866f03c20024068803f02ea28ac01f8a790cde21ec4da8b990ac616340948235007e022455e8145080e281a0bac03f001201e4068866f10f606ec5cc855d0b4616440a28ac9127628044ff850d07720dec30140d195fe002203cc0090b06079c01880d10012010c0ba85e906d207340fd8a6111460dec1ff8b990aba168c03c835883f710140fd8b990aba158c2c68229046a16443318145171e27ba114c5a3080a010c11441fb8bd222720e6c5e9008629e443989db13be101459e837b039905d60f380d10012010c01f81e103f62e642ae85630b46163411a85910cc605141158a3513d20ffc0ba422b880a2e3c4f7822986f619da0fdc0d10012079c0f0803f0086222c444837b07fe0edc11a859105be198c0a285df0b1e21d20f0c03f14f2010c4e289c70b5207844e28b4f10d9079e004858301a200240218a7903f617a41148881143e286c0f389be8453124c4de89bb10d60dec1ff83b7025200a434e806e83f7010c53c803f10f626d450089ff03cf2e641bd81e187fe07361db869c837729e44da40d18012060433785e914f201c40e1407987560f92029c5e91475005e210891303762732004c0d1146e034400b85e91476079c0e6800901a2005c0fd89a1025200ac0248421045223745848b3d0aba0d6402983570f22252c48785690afe0ed40a3837500662d541588007139201e410c847f0a3a0a5c0f08a90845328e446e83ad1295079e0688a3701a2005c2f48a3b0012034411481e7134108a6068810f025602f44f541e7839a108400b822901a201240fd8b0906b2014c1ab8791121e0ed401981f1035616141588297139203c40f38062845303444d080d111ba0734018800901a2005c0fd8b3d0aba216c51c41fb81a222320e6c0d1141106ee0dd860880130024068897a838725d42498962833f0dec1ff8b2b07c105960038b0a81a3005c2f480d109aa2344068c0170bd20124068819f02ca07341c2837f0df22d3c2ae83690ad215fc1ac85c7038604344ac41cd802e17a40e68a4f06d2067a0b2c19f01a2005c2f4800904520e141bf806d0bd2012420286f9169e04a401585650aba15842b183690b2615a42bf85750ba61eac1ac8053135a27c42e381c3076a083c4ac822b006602ac13a81f10b0a07ec0d5829702ca03c407b422b93e2050c48e810704de0e8c5604229833e034400b85e908d20734114804106d226b453089f70f66083c24f815107fe12ec09385630b1a0a140c78191158e1264189829f0ab217b2114c369114507360cf80d1002e17a40e68b4f0aba0da442d8a5483e300cc30d41cd8bd21be20e4cb3d10b615720cfc017033e17a450a8493091e26e43928a18838705141f584d1043211fa0cfca111336034400b887f005205ae094806f0aba216c50940d18012005c06885e900e10346004897280e30da44c34017846e00fc46d803f001205ac4cf803f0cde01b40f18017013201c410a89c3041628ac202863108261314207851704fa14241188479039211342a38b5901a20192038c0290cde00fc11589e700e2049c2b285630b3616340cf8a2b080a190c55e821913860c640c9824501ae12ca0cfc127145a270c0a883ff158d005e0368229042610ec0f5847b15ea093400c8017035e0bfc0cf871905860b8c19684c508ce0a5c1c982f9076214cc1f6419f842610ec0f58229049a0bfc1888af5002e0064337803f033e1c941a08062833f067c10789e6833f148c01489e700e2049c2b189fd0b1a1d5c387416b846e05ac01f8a2e82eb0c64263416b839a00fc24989c282cb107c37e40a38746028c58440f7805203dc0e1839b159d049609283cc817f2d5c2658a02813f0da44ea405d83ae10841058a6b035608545c0400980ba23740b2805d047e0cfc00480bf0bd2027a05fc26d02c900260b5826d111a26842f48a3b005610844e48791146e075c1058b0914d6243c00480bf0dc5059602e88dd00ba08fc2f4819f02ca027e51d809f1391059626d8b59012608a4109843b0e4629fc17c8af5049e05d4532843902ca006c0f08a6f0729067e02e89eb047e17a416e888d067e28ec4d0802b0bd20124210820f04b200cc07680531572018c51b85a703a207c41e48a6b06760a9c1cd800901821b8c0cf84be867f01745044259946e165c487414182d20e5202ec23f00ba0502125c3b7077505062f488e906d2234202ec05d049608fc01f814104da0962168c93513be09ce08f8b77168d09662f480550dfe0e041b489ad13aa25645cc8495023e157438185d702d6295205fc137006603b454387430bde02ac05f816302be09c4168839706ba0a5a0a0c24b00ba09b450886ff133600a40a08205173224ba0a0c55d127e26e408f85d7092a284c0b58a1880bb092c11f805d0282096411f824b00ba23440a0c5e900aa00fc19f8141070a0da44d689d513e225645cc84950266) (ReplayFast.packedGroup 6 0x14a40cc819f0a1e00c41fc83b70776070c454813b09921cdc0d041c3833200c401b86ff0dc5069603485690ae611b42fa41a195c214e4343419f806229140f988e314960edc01b83bb08aa1c4c48b41999012269443488bf134600dc1fc83b70dd60eec5a188fa8113008c505887d103a2834467808903f600dc4f58455042e2d2c49e40238012008c0cf8199091206841b5881b108e21040d1c20f080506662448198833f008c29484890012067c0d0c36b0fa1067e004836b0886211c3f08841076e0eec3f58b4304e61fe20ccc36b1019008e0048199091228844f28a1d1046220c4ce84ff0266008c29f419980122e242448a21143a235c4118883133a008c01b8455128604dc5a186d10d661662012c809134a21a44d1802502eb04cc27f82ac8113282c43e819f141a13fc1db81fb039902060048081052a0cc40f780810a16139a040c2070012020410481a5060602240d08199042a1b440ba81c28103081c0048209042a119c12e86ff0a3e02040d1828702eb07840f18893078a05d2104c207042a002423384c1085213a420c828b051208e2103c009042e0cc4233825d0a3e2a0404041fb804200ac40e41f3948a0fe452541ef881a0a4a0f3c4031495078e2418491139d078624a8353091227820d0c19d034202220edc4470d6d075e27586c481ab1aac222405180a203520cac539032904460178110814f097c05341cd82662b820e1c6350c6e14ac31c40bf817e094a0dfc1b30e9a22da0daca5d06d228620d2c1a50a7214f432941a58c8e14d4324419f94160fe45064089811214ec29886548113022432740d5876603520aec15d13d5065e0158ae0832b14b429b86a2831f137c19b41878a0a141c2a3417593b621cc4df82d1118d037e06f89ea82bb05744478131109d0576099812d1221037e38a821b111d025e44786fb1121020625282ef08ca14d4353403f880a195a00bc18703b9002600b89a1002e00fc5138017111a037c0ae8081002e002435e809702ea082c4e4417588660a8c5ac803f139216fc10a84330c6611042348a99162605d40e8824308ae0abc31741758c4a05d415382b30af618b414e863482bb005c4f5808108662ab42208009007e037c0ae80971392063c0ea882a831f127c2b2859b041e08642348231048a0c6c24b85ed0bca05d4315863303de0a9c0fc863d059a19020bac42f085a06b420a8a6a82bb1af404040df971a0202047c04f01be2bcc04d40818102005c504408180120aaa03cc4ff034a0c740a2815d05b101760a881270509005e00480171016005c1b5899a802f002400b8835002e0dac5084017802e00242208360802f020402e80170012023c0ba83f7076e20e421984790a1a01e44074175907210cc23c880f092a20dc28b883c811f005c04080090d7a20e2040c36f00ba02040148017011e0f541bd83f7076e2d6c5568433043211e428681750d7a01e40c785f50ad615bc2af85db093e0f8c1b589b3096a1bfc4b1418f86d6230203cc37b00f22e620bac3b707ee0dec59e80798aba168c03c408f871e0204004808f012e017400b8175031e2ab410c836b11a2030c2b5855f173226e20c7c1f314aa27540ea84950c52102c52e417580ba0204014801716b62ab410c836b12e62cf42ae856901862342047c0170d7a00245ae40898a6a1932040c05d002e00240448175032a063c1db83f706f6013c014823b155202042ec855f167a023a0cacb8d001200a40ca83b707ee0dec02788130d3a2e620cac3b707ee0dec02781b515560204402869f0bb105d600b8b8d06de005c02e808902ea002411a83f706f600a406f85f3013605140b08b6f075617142ec855f17321a920bac3b707ee0dec02781b5155602042ec855f167e261a044c017001202240ca81750b0e20da0bac22d036a11fc2f98175108906561c780170112067c0048587002e0174044819f046a002406f85f3155a026c0cb819502c207cc0ed895f023e19920cfc22d08fe17cc0da817514a9022600b800906de02220c7c493101d0226044858709262042044c089045a17cc23f817587d62dba044c36910410206027822d155202042f9405d80ba0dac43f407987be0eac553405d80121f2a029c21716f1005e0048707007e27f2004c079134201e451b818f038605d400480790112005c0f085e900a628ec094820b05621244006805d09ee28fa02ec1cd129d014e0c781c302ea002403c808903c229e402983fb02522e642b1858d0aca166c10581d705621a0436440178386063c04480790012078c00b89a1008607c40d5820b173215942c981bf00a5005e0e1817503c6063c0448079001226842f48b990aca164c00b8a43122201742108208802f17a453c819f002e160c524401794f201744f58583002d067e5cc85630ba616342b2859b04160fec16d891503ae01740cf41e380f200240f0ca791391070e03c888c833f1a044f5418f80f228220bac079001205d457f896082eb02242f480790012010c0ba818f033e082c57f898112fa075c210859711ee070c00681ab03e2249c0e6c6710b21070e2108a6a833f2bfc430418f801201e457f897082eb29e457f8964811308dc03cc079001202240ba85e90be105d603c803f133d022653c899280f3002403c808902ea063c0e185e9008629e404f8b990aba168c1b4819f06d2)))) (q (q (q (ReplayFast.packedGroup 6 0x240426b803301da02d41918932816b1bfc05a416382b2027c042415f86ce27520acc085001205642468a5682b302140048689010a00240ad815f091a05620afc48d01da00cc00987af11d628c452889af0c4e2e640f2855d0e12256c543874302c6057c190415b810a03e600480f882b3247c31f8a5081f3123434c4085939228e407c8043011a06044a58283121e18742fb8145010903e64e481990102237451c8a09043a03e44d08a371296082c26740f9888203e4020802b068e01a402a89a10f2628dc1058b990dfe18142ae89eb0ad20ef409984f314f6056c0ac803b033a16ec1b9419d841610942ce82bd04d60c5416a4199801228f42438a3a832f08543738466832b26dc2ee88ce83070bd4039409f813e26e20bac0131385045e2238774820f1f540a487d281cb2c4c1ad40d5802628aa067c013110d02f65b783f10be502ee2a6830d0a95025e1db812907f6039202ec60d1425011613789a0806312244eb401f8012296a007c00f003e28e2002c20f0009008e0948b4f14fa028a00fc031001f017400780230a520024208801f13d6011404b83430176291424589ca81770c742008529076e13fc35082950d46143c0778894812f011402e800f003e27ac0118a37012e0e1c287840100120edc095874f0b9e17542d1856707c605140a880bb017a1c741ee40bd94f204ac3a785d50ace068c59f8808817704ac5a2884a812f10040048a45112a0edc09584ff032d011602e800f003e27ac505812b10fa1d3c2ea85670ede266200fc00f00ba008c0228009012e14a420880bb070e143c200848b1396085443783b70252002412588ff003e17641ef83e3075605140a48931027213241eb40bb8802002452289cf076e225409483bb169e245c2b1858d09ea101c4a881450951025e4db848b141d011604b80230a52104402e8401001e00240838175008a02f4447873b0f2e096c2928857022e02ea05ec4010a52002405e873b0f2e096c292894d022602ea05ec4010a520024094873b04b6149405dc0d50d1d01161c382170a52104420080090e761494022888f10960edc0a8869107c605fc2ec80bd02722adc16d884e808b14a429283870822100402288df02521a3c1db83bb169e22a42ae81390b4606fc1f140458a521494200815101761a4404a817f03062e141608045019e091c34d820282eb00240838401148a22541db802b025204f44718a7910662cfc1dd8ae10ac6245c29c858d032205140a484a912a104f61c4815109422d12083c4010a1e14b45228895076e03be0158b7e812f008c02e800f0012283c1c3850f141614a4208840110fa04a439d85250d1e2664014809704b6035617082e9032a1ab204bc87d076e233c0a884a116790176011897b001f12540074025888e1e32007c00f012d007e2af8b44801f12240078009142e275c53c8024801f008c294841107fa0024247800f003e03bc06a8b450ac616342e98107027a23bc02e89f8827b197c32e4107931a197c4b740ef81aa25dc46b89e5143a01742c5874e803f002400f810713ba03bc4b48099025204e431041078e220dac0158a51097207244c4401f92ee235c4e08a1d1446004c0a88129140a2e4c41181eb0392000400f8b1701ae189a007c48f0a5210441fe817f020e003c49b88c9075a25a2007c3fd0a5210440bf800f173e01545a2855d0972175c4ad400f812a188c0d988bb1162003c3f0410792ee235c4e08943143a288c009800f022611cc1e38a051046035c09e804909a5032653c89d2804703242458022820b047c4954023820a008c04389c8820b1224064c081092a008c004808713ad008e0048023020a0324525848b13990326064848b004604144c8886f136e230c4e581a313d626dc37f82731261032608280230012273c4718895134e00245078b990aba082c522819913d61bfc384895081130024475403180120222002c26f025a127c2b085750aba15fc2b485650b2600c405080b3017203241a78005005a06b42bc410580461224004849513ad03be4ee824b1205025e004809681970dac3e54081801228f2012c0090e19008e040888d010228e40408025004627ac51b802b02e900960408a0b1332008c01289ea8103002404080978912227a040c00900460204044c48914ad0206244808114a226bc0d181de810328744ce89e5004b127c53e865e8047008c29484490101008e0118089012e0cc44f58025111a0cc44f5852900120c0c188849f041e15942ae81990b5615a4065882f11c229041c585f509fe04cc10c82d904261982065c33113d6127c2b185d30aba15a410783870a1e197c41688df01de04142fa894d028a086410981ff0c72006c0ce8106812f0224011809713d60094446849f041e15942ae85610ac6164c2d5855b0aea174c065882d080620ba065c009041e06642b4804100d200c41a38185033e1e744708a41071600dc2fa84ff026601ec10c821f042608040ff824d057206ac0e882d90a9e06f408080cb03b9067e32f8a368333079c5224097804614a4004821703321f2404b884b112a22440e18b4b10ad06660048023042e0664416882f10661f6c1fc8b4b0dae1fc42ae85a30e69066604480230012085c0cc819f068e06844708a4107162d2c4a78281168e06942ae41a1834228da0e1c0ef0ae21cd20d0c009042e) (ReplayFast.packedGroup 6 0x4143fb80bd0fdd041630680cb0d0606c203dc7c50cde200c03d8b4481bb157c2c08b450f861f3c13c87c48123024440b8801022a1fd2048c1050cf21fea002c00102ae046400d80cb05fa00145a2855d0ad215fc1c687ff106a1fcc2e387dc800b084c004822704b61d8c1248a650032022c0be817b05922c04256800500a30c3c38640058672141423384530499000e007883c8003006c0658119106a006c08c815700060004002805102b60024386811d02b1000600d811902ae00140658835010e00044f787ed04e61f5a000c6c3010e0024039860d0fba00043f940058036032c32e801b00121c340ab82130232000c244883d01ba102c1078b5e8007006c06580050232000c41a80090232056c048883a82b704cc32e40918036055c08c809102b3183431f87e68123024408ec135168a15742b48069068e18343ee861108da2c942684005803604640ab8003019620d42d981d7168a158c2e987e704260e3c051400382321fcc00d80cb0232047400d8157000602445a2855d0c1a175c3ee400382321fcc00d8003019603740ab8091030a006c1b481190fce197400287dc8007006c3838119023a006c00480cb1076000c06ec1191015000e00d804106fa055c04881850232136c155865d106a1f74365820f0772122421f8003107a116c22e8213028a102c090839b069e03740cd83c308c219b2090cb450ac6174c22f876707a103761ab80af07360d3c1d0839d163e155c2bb83ef01ba14541c9865a823b047408f81210f8d055e08c880e819b172406641418012227a08cc36b0035045e1348a168037006c50841078612132428482f08037006c4dc41058256214a028c16100a1034e00988288187004c412408d801220ea041c1b3020d01be0a382f680032dd40ab855d0b9e000c03783cf00020b4c18540818012023203dc3f706f615742d180bc80a3089c3b180190105002e1db800a803721fc00d881e809b08641118b61006a0d641da81f48037014426d80ed009a006c04a899b13c6127c107855d0ad212244688a190186084c10c846f16be09442a086388037004c4cd89e3093e083c2ae85610ab6121450a89fd091215a403d88d1143200dc061833d042608641268af503a207a400d8019037a035c1ad814102de299a03dc37d0ad211a4468805d0186084c1db8219040211bc0d283090c2d014e1098200809b03b4028899b010e2d940298013022e0df426d89e3093e15742d1848912e610140628b6f086e2864113871d04b6084c05e80d3060e01741d4804c80a7004c2428a0308d22e443b14051903e136c02980ed06fa01440c28b3f091202542ae85690afe23442e380c304321c5c331894480a309a44cd897306622344028841b091201ec2848081127d01ee37f894480a300dc198821706fa004c2ae85610ad2156c061807b091208640a2824d03a206f406b873b03fe080400d82c313fa07a43be8a190b6e1d24028839281f3086433140ed8012285a029cb650026045c26d80c516de0d8421b82270e3a1cec0698a6300a6095a06fc6010ab90306021817706ca07c205ac177021207e41d240858b9a1362040c137042a133203ac3b9023e2d445a3407386f60562022ca7109e500c603a804500e600240184075939201ce0228495008a122c0404045808a01cc004816313b101ce03a804500da0024042817500e6057a03ac085008a01b403a80f900e701240c7840b00e502b650b809f86d2296a03ac09f0089000e08f875500060592022c045139101ce26c8073154101164468045010a037c03a8a47023e059a03ac0df0a12102c19a85490a321534087826107b601d4374811902b600cc07681a702d2162427680c1098602b203aca8d0dd2002408c8075016a082c082415b8db2244205ac0b5023e06645054105820a268a03aca45023e0652022ca3f00ea02140228181146e2a34004840b0a120f6c19a854d0a921ba428a8183120e16c449e8b4902b608542ae814508ce15fc26083ed05d60ebc15c8393032d060e284819d077e117a0c0c28f151a002411e81830aba15842b483a7030209041a84075810a0114284840b066a152454680ed0276069c0a283eb09b201d20c1cb451732266203aca2711ba26841058182808b021403a89eb151a011446e4073876a0ebc218819e808b002451e820d00e615742b085690aea29ec0008007146e067448780450171067e21b832b08ee109a0cec90f0746282203ac08513d600240ce8a09146e08340cf802b00ea15940048a3d0ac6174c2ae857f0ad2166c02480ed00662a341dc81a107a2018c0e888dd043a29ec1228007059e2b9a0d0c041041a0e841ce879311ba08741c58a7b09e610fc003803b0072116c22e8ae709462e1c18a89a103a609120cfc5b3129506761068a8d033a083451e8a270c0a23720cec52703010666514860511bd037e06f85b302b906564a885b3122d0606507819513f5059e374895282b72d242ae85690afe2b7c4a884f3115902d64a88947115a181449e409f80121234046c013146102160428871010a02340048694811b2234042c085016a027c0ad806d011a05d20adc085001202d404f801300da02342468a30811b010c046844702cd027e042815b013d058e2468a5e82b30dfc3a340b5810a05640b189d3137200ac4e888c5076e0fdc0ba83bb0092)) (q (ReplayFast.packedGroup 6 0x5452b840f02a200b43108b8f123e04e44f94015801204a43d78001009210140c2806d010a13640fb891f076a008c1d180f50c96187c00a83e905cd00b61bf802c803f010401a808d0926007a020c039047600d4006837f001200ec2028129007e00ac5a7808106d202b42ae85690afe171c4ad8041001e295c24c8151076e14fc2f584d1054a04f2020c0090f5e1014000806d010a247c1098022807f00d4076403b806a000a01cc141006b00e401a848d001a00fc1a3803b06ee274a01fc035091a26e201cc077006a00340c2803901321234242837f00da00044ea803b025201045a781750aba1d742b4857f0b8e00fc49940418072003401d812906fe1234242803513aa01dc0c28099002601b4000898f0ea6011c0148b3d0aba15a42bf85c7125e00fe042806708c6165201dc48d006a274201cc48d10e200d601d803f071e0d1c01a80010912003402281eb0e5200e40948b4f06ee158c3878a590ba60124109808300f6028c04f891a807300ec006800106fe0174022803f03d61ca401a8185081e0e3c0158041068e122424680130012035452687a514a60124109808300f60eb401c809f12aa197419982c10a1213e403082ec80bb00fc1a38035001a26ac1bb89a8808b00fc2428347006a0034527837714a900fe01a803b13360034014807302d6284201ac03b001a00041bf848501660e3c244801300da00fc0f58729006a28cc5298b4f0426157401185690afe24842e3808512b900d60068485091200ec059838f007e00040f58729071e0034009837f00da084c038805d02522d3c011855d0ac624342b4857f0b1a00cc2e3804512920934055821900fe2d840a2803503fa09d201fc0010026002405f8a4f036a0124109835b1722008c01f891d0e92119c0f8827e8167122450c8485142a00040398049031e01c201dc00d10fe0d1c01d889b06ee226201dc001019e01242448485031e227403888a0807305440358127093e2c2c2ae8563007200ec2b485a30b1a01fc263822108da11bc18b832481230024552408d8012275a038c00103d60124041821300f60242033c0c302190036004800d0a860234006800900ce01c44c48489131619bc0008049031e07ac4c18213010601ec048809f130a23e433381b680e3019c0068070813f0004024806d0066135c58a8626812300040f5804900da13641ad83b5075e10c41d4829709ca116430a8186810706bc041407b86520894126406792e600360468009000200c4049823b012211240f5809f0cba019c38080d700f6127c2b08575001a247c244874b12410036096800c80f7000404880310e020e3c0498009135e26a447e81f700f612240db864b1362102c4d5409f811a02440048a17000200c4049806d0912027c3c180b715d9027e000803103d6024c3a5409181960244004809e8123032c242848901221eac0598a5c8197002408b40c3828a03e42684091800200c40498013017e0e1452a8049076e0fdc55c83bb123901ee03d89a8811b218c04680090a42227400080310426003c0498090816f08941118264811b0024046889e816700040188213012601b40d4408d890a122400080310126084c046809183d61554450408d800200c4109809300da1b840d488a4805b0e8c092400d84de00ac05b80b3069e0034016401b876a006a041c4370446073a03dc3a311f901ce00989fc80bb0d7c5154051828e1ae2023c48d1369011618883290672011a01fc3451606105a00dc58902fa08cc2f940018002006c004868880332dc40a38044800300041b580c2800300041b5808c80031234000400380122942000c01b0232055c0008019007e000a002c5a30009000e00180cb00561ffc02e883503921f72001c40f0556000c06283330a1221943a4403f803200040ab81190036136c01f404d82ee170a01fc009042e032c15583570ffe20d40158405167a014401185610a121d243f383a7083e0d441cd8b1f09f60e4a00cc119018600040ab81190036136c00c80090196085c09b83310dd2041c10b81370662000c15588350d9a14243a4854702b20bcc154844d0bf6039200cc00902ae000410881190036006441a87cb0fe61f9c12a83b90746048200cc119107600040ab82110036032c00d804106fa000409d8157066206141658119106a1fcc365843f0772047c22d845d02420e841ce859f091216bc307883d04f6140c2848684800304640008834800b0edc35886108003001400081570232006c26d865d001200fc00983470ffe006402680d30fb20ddc413404d8ffe01343e887e1108e00ac0e4404d8ffe0d1c02687cf06ee1f02026c073068e01040268377106d01365a785630ba615742d1802b025601a42028013068e1f7c35a83b70a7e2b9430883bd0a020e7422d846b0b820f8c06683de80331ffc09587070f96101401f8095169e15742b185690b1a1f741b08357042600640a2817902e606441888b1080330d5c1098109058a01440268af5049e006453183b506b100fe0048013104a089c3b180190372096c16282130492111c38e81db02e22e44531824d0672000a002c1190002055c00d8005012204fc01f809502fe186404188030fee051c3ef403f8122002412d803f10021fd40828840807f0ae406e85d90026089c01f807b022a211c069837b0179045601f822706fa) (ReplayFast.packedGroup 6 0x194415a84b080170fec1db8151001615b459c4011807e0d1c00e838b002a00dc01380af00d6004c000812f16922b142b2855d0ac205142c985690afe15d42fa82190022007c033810d00e201b402c808c803b002401c40178146274200ac03f003600c400a81eb004a007c2108b0900250056030809300ca12bc07980eb00f5001600a801f0006001401c8017013a008c53c801b0026003459f855d0afe013c09482270426096c38e82b9028a184c03387970372040c036840f0706083c3354017810e00160018039000a005c00f800f001a00fc1058b990aba15842b1857f0aea174c0098129005e00d400e8072806b004c006803f000207dc01d808300ce05dc0868143016a19a200ec00d041600fc5cc85650b36158c2c680130252010c24580350aba15fc2c984db00c200cc060804b00ce01b41dc8215057e027c124801d011206ac019809f04fa0a5c20f80e901ed012e0608067001a004c094803f09b6018418c804b03a200cc02184d700c6035c07486930319012e18c80b3048a11c421f402f801a004c094800f1732158c2c685610aea15742bf85650b36082c26d80610036026c1b181d50096008c31d85c3009a086456a814500ce091420380d9077203fc1888319006a00ec15c806d042a142413882ec802f003c002800d007e007c01c8b990ac6174c2c6806900820d1c2ae83bd0aca164c2cd820b005600b4014801307060b6c1db8129012e1844077803b07420e7422d859f0946183c2be80170322064c05b8149029a006c0708067008607c4150829b09b9005e18f83190a050016018828d003e00fc1a38039015a0104018801b001e004c034836304162e640ea80230aca15742b085930c2215d4002806702160584047806d026600bc01d846b089e04d418481f90ce500160098041007e0d1c0348b990aba184422d85630ba615842ba83bd0aca164c0ea820b076e00b4014811f000a000401d83c900ea0f4404685f70142108c14883d90a060d2c3054005807e2e640098041068e01a42ae86110b460d8c011804f076e0e1c5b783ab000a086423a867f0115001601f83630046031421b842b16de0eac0578b990aca166c0098041068e01a42ae8611016e0c442d181d5070e0edc26d8061005a00a4245846b000a00d41f383f5028a17cc11980bb01ce172c228801705320d3c32c401780ae005c0d681c6816f075410580b388da0912056c039001e00fc018801b003e05b426d806106c6082c5cc81d5004615942f9859b04320db4122802509160c44117803508160fbc1f68515075e0ed41c98427083a141a054c9ab08aa24b2051c9d308aa24ca04fc0f109ca07b4138832f056d026610a82c10cc6072c368402f826200ba046c20f0119005e063801680f70b9403d4091835e2c0a03cc12b00f100be0178100811b009c071408984ce02a2041c3a30221020608f80df040901ee10981ff160629ca038c0710d1601b2039c48700490006000828e80e300040ae406d800227aa033c00112950186000879480bb000424d404780021022022c00106e501060008a38807f0004504403b8002243a01cc001147900d60008a3e805b00043c7402980021e4a012c0011475008e0008a26803f00044d0401b800220aa00ac00111b9004e0008a36801f00044e4400d800225ea001c88d0003000400f8a79006200a4007802d001200340488013004a00d40158015004603145b78437075600e40018129169e15742d1801b081e295c1bd83b70a7e02f424a83df09fa297c28685450a921144180809e80370024007801f004600e4009801a8073000400f8029006a0034007809114f200c402180090d5e2d142b185d30006247c16d811b14ae256c38d81b9014607e408681088007003c001401b804a006a01ac009001e285a014c00f0281008e0078080803f003c01a4015801e00244eb800f002a002401c400f891a00fc01d8029001e000400f8b6f075629e41be8675004627441a38069169e00142ae40238082000400f800f0086063c00d802280830004064800e804700040078a79007619d401f80290062118c4e889d3120201d40118933042a02d201dc001001e29e401885128053123400081bb001d007e246801300020344007c48d007e00ec0238029003e0ffc1ea8015001e0104476802d000207ac02480830e52084c00a807b11ca027c01188aa807700a4022848d007500a60238001005a00fc034837d0882005402a86f30dde1bd446988bd07ee0edc014805d116a04a459e801315c212242ae8563119a123446c85a30ba60124460830503d6084c25e807b0106027c1ac88a707560e7c00283df06e20d34288839880bb0f540168015000200c404981eb0426003c2aa88d8808f123400a88c5002a239c023802d000207ac394801500e2122447640478082004c01680150dea2354466848911b2123403888c0808b00040208049005a00540f58213010622e4016800103d601240c7806d01261ce41324041802a1afa00dc02d00021364036801a807f12340008697002a213201dc015000200c4459402d801200b4056403986f2000201ac015011100b6246802c803b080c574801c805b00540008055090a09da00fc8c5002b00e4006803b0252101403b8041030a026401a837f001200fc00f808d01022d3c2ae85630ad215fc2c685c712b6))) (q (q (ReplayFast.packedGroup 4 0x87c15c82c7000200ec00c8701001a019c5a181df024e2d142b285ab0aba07ac030802900560d1c26d806b0426194400a8af5003e0c4423381ab041e0b5c1c9854f04d60e4405340258046002e015801900020124012803b00c2019c013800d0016004a013c4db01262a1c56e85f8804b11a4000804909b600ec0308067008207c40428b908033000401f8009007600e426d80610062003c006821d0032019c00f820b1732121c302855d004a008c2b480851672010200bc01b007e009c0108037003a00bc01a801707160874131820b1352008401b80a8806b00bc00e838b08d200d4544821d0ad6098c2af8b45021e082c10680770132265a01ac00f005f0104017802100260c8c033402f805e00741c58013168601b409986c1158900be00e838b006a010c0178983024e2d0c4f6402f804200dc1c58189005d010e1c58ac502a2003201ac077038a2e7c562402f8476260c0998b430cb9009e000803a80172cf42ae85a30ad20e2c0054011806e15742b085690ab617d4591805a80030044006801300de019c54780af000215842ba855d0ad2002401c838b0246009c017807d00fe001c0a280b9021a01b4137801e805f0044006801300de019c057800103ee048c004803904320874331800f003e01b40a18213041e19a200ac2130122) (ReplayFast.packedGroup 3 0x741c5801700ee02ac2d98095001a084c0488b4300da049c0098b3f161615942ae85630b5615a42c685f50432087c00f820f00f200440c580db05f611042f5805c800f007401f800b00560e2c00c8055000200ec0198015088207ac380800d161a044c1d68b71028e008c0228b0b0aba158c31385bb0b7a001c2b4857f0b1a035c21285e101fa01fc2e380fb00a206341e0822105760c74023401580be008c024800100760e2c00c8015001a2dc42ae85690afe171c009401581262ae2005c00b004a017c0338001007600f4015838b08d20064380800d1686077c0938b45161615740a2814f029615a427781090432)) (q (ReplayFast.packedGroup 2 0x32005c0130016019c003801b004200dc00e838b040a0ee408f8b0b0aca15742b0814702aa054c2c985690afe156c2fa8219043e2bd402981ab0572007c0408ae708ba116c0528213004200b4014803f02420e841a785a10946154c2d281d9037a02c40e0400b8476001c00d8021006e00b401480010076) (ReplayFast.packedGroup 1 0x100120012000c003003a001c00b80010076006c010800b001e2a242b5855f0026081459f80670b66)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16774 : (runProg 6 (evenMask 217) (s16774,get4 s16774 0) p16774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h56 h82 h85 h102 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u118 (R u102 (R u101 Z1937 101) 102) 118)
  have u110 := (R u118 (R u102 (R u101 Z1939 101) 102) 118)
  have u70 := (R u118 (R u102 (R u101 Z1941 101) 102) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6787 u110 110),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z7736 u98 98),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,Z2445,Z3860⟩,⟨⟨Z334,(R (R Z6997 u70 70) u98 98),Z334,Z334⟩,(R u27 Z1368 27),(R (R Z2858 u103 103) u117 117),Z5127⟩,⟨⟨Z643,(R (R Z7231 u44 44) u108 108),Z643,Z643⟩,(R u91 Z1584 91),Z3177,Z6185⟩,⟨⟨Z774,(R Z7464 u104 104),Z774,Z774⟩,(R u37 Z1969 37),Z3443,(R Z6562 u98 98)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6843 u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,(R Z7761 u98 98),Z1168,Z1168⟩,Z2557,(R Z4761 u8 8)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z7021 u44 44) u70 70) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1402 27),(R u57 Z2927 57),Z5736⟩,⟨⟨Z681,(R (R Z7277 u44 44) u108 108),Z681,Z681⟩,Z1628,Z3259,(R Z6269 u110 110)⟩,⟨⟨Z819,(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),Z819,Z819⟩,Z2134,Z3575,(R Z6625 u104 104)⟩⟩,⟨⟨⟨Z113,(R Z6872 u110 110),Z113,Z113⟩,⟨(R u56 Z1210 56),(R (R Z7803 u104 104) u110 110),(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2647,(R Z4844 u8 8)⟩,⟨⟨Z508,(R Z7108 u98 98),Z508,Z508⟩,(R u85 Z1481 85),(R u121 Z2974 121),Z5993⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z7358 u98 98),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,Z1655,Z3300,(R (R Z6362 u82 82) u98 98)⟩,⟨⟨Z907,(R Z7650 u98 98),Z907,Z907⟩,(R u37 Z2296 37),Z3661,(R Z6713 u70 70)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z6938 u70 70) u104 104),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7833 u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u118 (R u102 Z2796 102) 118),Z5072⟩,⟨⟨(R Z589 u44 44),(R Z7147 u104 104),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1529,Z3074,(R Z6088 u70 70)⟩,⟨⟨Z752,(R (R Z7403 u82 82) u104 104),Z752,Z752⟩,(R u36 Z1821 36),Z3375,Z6477⟩,⟨⟨Z1021,Z7683,Z1021,Z1021⟩,Z2404,Z3760,Z6746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6798 u82 82) u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1106,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),Z1106,Z1106⟩,(R Z2456 u44 44),Z3868⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R (R Z7003 u70 70) u110 110),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,(R u91 Z1379 91),(R u56 Z2867 56),Z5162⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R Z7250 u44 44) u98 98) u108 108),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u91 Z1592 91),(R u118 Z3199 118),(R (R Z6205 u44 44) u108 108)⟩,⟨⟨Z784,(R (R Z7472 u44 44) u108 108),Z784,Z784⟩,(R u37 Z1973 37),Z3469,Z6581⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1178 85),(R (R Z7770 u104 104) u110 110),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R (R Z2591 u82 82) u98 98),(R Z4792 u8 8)⟩,⟨⟨(R u65 Z434 65),(R Z7045 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1424 91),(R u121 Z2933 121),Z5752⟩,⟨⟨Z686,(R Z7301 u110 110),Z686,Z686⟩,Z1641,Z3264,Z6301⟩,⟨⟨Z828,(R (R (R (R Z7546 u44 44) u82 82) u108 108) u110 110),Z828,Z828⟩,(R (R (R Z2169 u98 98) u108 108) u110 110),Z3602,(R (R Z6638 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R Z7808 u104 104),Z1235,Z1235⟩,(R u56 Z2665 56),(R Z4857 u8 8)⟩,⟨⟨(R u27 Z520 27),Z7116,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1496,(R u121 Z2979 121),(R (R Z6002 u44 44) u108 108)⟩,⟨⟨Z728,(R (R Z7363 u44 44) u108 108),Z728,Z728⟩,(R u37 (R u1 Z1672 1) 37),(R Z3314 u120 120),(R (R (R Z6373 u44 44) u82 82) u108 108)⟩,⟨⟨(R u91 Z971 91),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2348,Z3718,(R (R Z6723 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z6951 u70 70) u82 82) u104 104),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1307,Z2806,Z5093⟩,⟨⟨Z593,(R (R Z7154 u44 44) u108 108),Z593,Z593⟩,Z1536,Z3100,(R Z6113 u82 82)⟩,⟨⟨Z757,Z7432,Z757,Z757⟩,(R u36 Z1830 36),Z3382,(R (R Z6506 u44 44) u108 108)⟩,⟨⟨Z1033,(R Z7699 u110 110),Z1033,Z1033⟩,Z2415,Z3823,(R Z6758 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1123 85),(R (R (R (R Z7748 u44 44) u98 98) u108 108) u110 110),(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R (R Z2485 u104 104) u110 110),Z3880⟩,⟨⟨Z387,(R (R Z7011 u70 70) u104 104),Z387,Z387⟩,(R u91 Z1383 91),(R u56 Z2877 56),Z5297⟩,⟨⟨Z672,(R (R Z7266 u104 104) u110 110),Z672,Z672⟩,Z1606,Z3225,Z6229⟩,⟨⟨(R Z801 u8 8),(R (R Z7504 u82 82) u104 104),(R Z801 u8 8),(R Z801 u8 8)⟩,Z2064,Z3491,(R (R (R Z6602 u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6859 u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1187 85),(R (R Z7780 u44 44) u108 108),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2623,(R Z4806 u8 8)⟩,⟨⟨Z475,Z7066,Z475,Z475⟩,(R u91 Z1428 91),(R u121 Z2939 121),Z5874⟩,⟨⟨Z690,(R Z7335 u104 104),Z690,Z690⟩,Z1646,(R u56 Z3272 56),(R (R Z6321 u44 44) u108 108)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z7551 u44 44) u82 82) u108 108),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z2209,Z3620,(R Z6657 u110 110)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6910 u44 44) u70 70) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1251 u120 120),(R (R (R Z7821 u44 44) u108 108) u110 110),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2682,(R Z4888 u8 8)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1507,(R u57 (R u27 Z3003 27) 57),Z6021⟩,⟨⟨Z733,(R Z7375 u104 104),Z733,Z733⟩,(R Z1737 u38 38),Z3321,(R Z6454 u98 98)⟩,⟨⟨Z989,(R (R (R Z7667 u44 44) u108 108) u110 110),Z989,Z989⟩,(R Z2354 u38 38),Z3743,(R Z6729 u70 70)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z6975 u44 44) u70 70) u108 108),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1345,(R u56 Z2816 56),Z5100⟩,⟨⟨Z605,Z7165,Z605,Z605⟩,Z1550,(R u57 Z3112 57),(R Z6130 u98 98)⟩,⟨⟨Z761,(R (R Z7445 u98 98) u104 104),Z761,Z761⟩,(R (R u36 Z1842 36) u44 44),Z3390,Z6525⟩,⟨⟨(R Z1037 u82 82),(R (R Z7714 u44 44) u108 108),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R Z2433 u103 103),Z3833,(R Z6771 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R (R (R Z7753 u44 44) u98 98) u108 108),Z1148,Z1148⟩,(R u121 Z2523 121),(R Z4751 u8 8)⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R (R (R (R Z7016 u44 44) u70 70) u108 108) u110 110),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,Z1394,(R u56 (R Z2881 u54 54) 56),Z5492⟩,⟨⟨Z676,(R (R (R Z7272 u44 44) u108 108) u110 110),Z676,Z676⟩,Z1620,Z3247,Z6249⟩,⟨⟨Z813,(R (R (R Z7523 u82 82) u98 98) u104 104),Z813,Z813⟩,(R (R Z2112 u97 97) u109 109),Z3545,(R (R Z6608 u104 104) u110 110)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6865 u44 44) u108 108),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1199,(R (R (R Z7798 u44 44) u104 104) u108 108),Z1199,Z1199⟩,Z2639,(R Z4812 u8 8)⟩,⟨⟨Z484,(R (R Z7075 u44 44) u108 108),Z484,Z484⟩,Z1447,(R u121 Z2945 121),Z5965⟩,⟨⟨Z703,(R Z7347 u110 110),Z703,Z703⟩,Z1650,(R u56 Z3279 56),Z6341⟩,⟨⟨Z901,(R (R (R Z7645 u44 44) u98 98) u108 108),Z901,Z901⟩,(R u37 Z2285 37),Z3642,Z6673⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z6925 u44 44) u70 70) u108 108),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7826 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2699 u100 100) u120 120),Z4943⟩,⟨⟨Z576,(R Z7136 u98 98),Z576,Z576⟩,Z1524,(R u121 (R u91 Z3029 91) 121),(R (R Z6062 u70 70) u98 98)⟩,⟨⟨Z742,(R (R Z7379 u44 44) u108 108),Z742,Z742⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),Z3343,(R (R Z6465 u44 44) u108 108)⟩,⟨⟨Z1003,(R (R Z7672 u44 44) u108 108),Z1003,Z1003⟩,Z2389,Z3752,Z6739⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z6986 u70 70) u110 110),(R Z321 u8 8),(R Z321 u8 8)⟩,(R u27 Z1362 27),(R (R (R Z2853 u103 103) u117 117) u120 120),Z5121⟩,⟨⟨Z618,(R (R Z7195 u44 44) u108 108),Z618,Z618⟩,(R u27 Z1565 27),(R u121 Z3144 121),(R (R Z6141 u44 44) u108 108)⟩,⟨⟨Z766,(R (R Z7454 u44 44) u108 108),Z766,Z766⟩,(R u37 Z1959 37),Z3436,(R (R Z6540 u98 98) u104 104)⟩,⟨⟨(R u85 Z1070 85),(R Z7721 u110 110),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2438,Z3840,Z6777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6788,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z7737 u98 98),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,Z2449,Z3861⟩,⟨⟨(R Z347 u69 69),(R (R Z6999 u70 70) u98 98),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u27 Z1369 27),(R u56 Z2864 56),Z5139⟩,⟨⟨Z647,Z7236,Z647,Z647⟩,(R u91 Z1586 91),(R Z3180 u54 54),Z6189⟩,⟨⟨Z775,(R (R (R Z7468 u44 44) u108 108) u110 110),Z775,Z775⟩,(R u37 Z1970 37),Z3445,(R Z6568 u98 98)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6846 u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1175 85),(R Z7764 u98 98),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2561,(R Z4777 u8 8)⟩,⟨⟨(R u1 Z417 1),(R (R Z7023 u70 70) u110 110),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1403 27),(R u57 Z2929 57),Z5737⟩,⟨⟨Z682,(R Z7281 u110 110),Z682,Z682⟩,Z1630,Z3260,Z6285⟩,⟨⟨Z823,(R (R (R Z7540 u82 82) u104 104) u110 110),Z823,Z823⟩,Z2135,Z3578,(R (R (R Z6629 u44 44) u108 108) u110 110)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6873 u110 110),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u56 Z1219 56),(R (R Z7804 u104 104) u110 110),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u56 Z2658 56),(R Z4852 u8 8)⟩,⟨⟨Z509,(R Z7110 u104 104),Z509,Z509⟩,(R u85 Z1482 85),(R u121 Z2975 121),(R Z5998 u104 104)⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z7360 u98 98),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,Z1656,Z3303,(R Z6365 u82 82)⟩,⟨⟨Z908,(R (R Z7653 u44 44) u108 108),Z908,Z908⟩,Z2341,Z3663,(R Z6715 u70 70)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R (R Z6939 u44 44) u70 70) u108 108),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u121 (R u91 Z1293 91) 121),(R u118 Z2797 118),Z5075⟩,⟨⟨(R Z590 u44 44),(R Z7150 u104 104),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1530,(R Z3076 u44 44),(R Z6094 u70 70)⟩,⟨⟨Z753,(R Z7424 u98 98),Z753,Z753⟩,(R u36 Z1822 36),Z3376,Z6497⟩,⟨⟨Z1022,(R (R (R Z7690 u44 44) u98 98) u108 108),Z1022,Z1022⟩,Z2406,Z3784,Z6753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z6799 u44 44) u82 82) u108 108),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1107,(R (R (R Z7742 u98 98) u104 104) u110 110),Z1107,Z1107⟩,Z2471,Z3873⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z7004 u70 70),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,(R u91 Z1380 91),(R u56 Z2868 56),Z5165⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z7255 u98 98),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u91 Z1596 91),(R u118 Z3202 118),(R (R Z6206 u44 44) u108 108)⟩,⟨⟨Z796,(R (R Z7473 u44 44) u108 108),Z796,Z796⟩,(R u37 Z1974 37),Z3470,Z6594⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1183,(R (R (R Z7776 u44 44) u108 108) u110 110),Z1183,Z1183⟩,Z2594,(R Z4794 u8 8)⟩,⟨⟨(R u65 Z437 65),(R (R Z7046 u44 44) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1425 91),(R u121 Z2934 121),Z5851⟩,⟨⟨Z687,(R (R Z7312 u82 82) u104 104),Z687,Z687⟩,Z1642,Z3265,Z6305⟩,⟨⟨Z830,(R (R (R Z7547 u44 44) u82 82) u108 108),Z830,Z830⟩,Z2170,Z3603,(R (R Z6640 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6893 u70 70) u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1244,(R Z7810 u104 104),Z1244,Z1244⟩,(R u36 Z2667 36),(R Z4869 u8 8)⟩,⟨⟨(R u27 Z524 27),(R (R Z7121 u44 44) u108 108),(R u27 Z524 27),(R u27 Z524 27)⟩,Z1500,(R u121 Z2980 121),(R (R Z6003 u44 44) u108 108)⟩,⟨⟨Z729,(R (R (R Z7370 u44 44) u104 104) u108 108),Z729,Z729⟩,(R u37 (R u1 Z1677 1) 37),(R Z3315 u120 120),(R (R Z6377 u82 82) u110 110)⟩,⟨⟨(R u91 Z973 91),(R (R Z7661 u104 104) u110 110),(R u91 Z973 91),(R u91 Z973 91)⟩,(R Z2350 u38 38),Z3719,(R (R (R Z6724 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z6972 u70 70) u98 98),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1318,(R u56 Z2808 56),Z5095⟩,⟨⟨Z596,(R (R Z7156 u44 44) u108 108),Z596,Z596⟩,Z1539,(R Z3101 u108 108),(R Z6114 u82 82)⟩,⟨⟨Z758,(R (R Z7437 u44 44) u108 108),Z758,Z758⟩,(R u36 Z1831 36),Z3384,(R (R Z6508 u44 44) u108 108)⟩,⟨⟨Z1034,(R (R (R Z7705 u44 44) u104 104) u108 108),Z1034,Z1034⟩,Z2427,Z3826,Z6762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,(R (R (R Z2487 u104 104) u108 108) u110 110),Z3881⟩,⟨⟨Z396,(R (R Z7012 u70 70) u104 104),Z396,Z396⟩,(R u91 Z1384 91),(R u56 Z2878 56),Z5474⟩,⟨⟨Z673,(R Z7267 u104 104),Z673,Z673⟩,Z1609,Z3233,Z6233⟩,⟨⟨(R Z803 u8 8),(R (R (R Z7505 u44 44) u82 82) u108 108),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u57 Z2067 57),Z3495,(R (R (R Z6603 u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6861 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1188 85),(R (R Z7781 u44 44) u108 108),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2626,(R Z4808 u8 8)⟩,⟨⟨Z480,Z7070,Z480,Z480⟩,(R u91 Z1429 91),(R u121 Z2941 121),(R (R Z5926 u44 44) u108 108)⟩,⟨⟨Z691,(R (R Z7336 u44 44) u108 108),Z691,Z691⟩,Z1647,(R u56 Z3273 56),(R (R Z6322 u44 44) u108 108)⟩,⟨⟨Z892,(R (R Z7636 u44 44) u108 108),Z892,Z892⟩,Z2211,Z3635,(R Z6659 u110 110)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6917 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1252 u120 120),(R (R (R Z7822 u44 44) u108 108) u110 110),(R Z1252 u120 120),(R Z1252 u120 120)⟩,Z2688,(R Z4901 u8 8)⟩,⟨⟨(R u91 Z557 91),(R (R Z7131 u98 98) u110 110),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1509,(R u57 (R u27 Z3012 27) 57),(R Z6030 u70 70)⟩,⟨⟨Z735,(R Z7376 u104 104),Z735,Z735⟩,Z1765,Z3337,(R Z6456 u98 98)⟩,⟨⟨Z1000,(R (R Z7668 u44 44) u108 108),Z1000,Z1000⟩,(R Z2355 u38 38),Z3746,Z6732⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z6978 u70 70),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R Z1354 u82 82),Z2817,Z5101⟩,⟨⟨Z608,(R Z7180 u104 104),Z608,Z608⟩,Z1552,(R u57 Z3123 57),(R Z6131 u98 98)⟩,⟨⟨Z763,(R (R (R Z7446 u44 44) u98 98) u108 108),Z763,Z763⟩,(R (R u36 Z1843 36) u44 44),Z3403,(R Z6534 u98 98)⟩,⟨⟨(R Z1038 u82 82),(R (R Z7716 u44 44) u108 108),(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R (R Z2434 u103 103) u109 109),Z3835,(R (R Z6772 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1156,(R (R Z7755 u98 98) u110 110),Z1156,Z1156⟩,(R u121 Z2529 121),(R Z4752 u8 8)⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R (R (R Z7017 u44 44) u70 70) u108 108),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,(R u27 Z1397 27),(R u56 (R Z2885 u54 54) 56),Z5493⟩,⟨⟨Z678,(R (R Z7273 u44 44) u108 108),Z678,Z678⟩,Z1621,Z3251,(R Z6261 u104 104)⟩,⟨⟨Z814,(R (R (R (R Z7524 u44 44) u82 82) u98 98) u108 108),Z814,Z814⟩,Z2117,Z3550,(R Z6609 u104 104)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6867 u44 44) u108 108),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,(R (R (R Z7799 u44 44) u104 104) u108 108),Z1201,Z1201⟩,Z2642,(R Z4827 u8 8)⟩,⟨⟨Z485,Z7080,Z485,Z485⟩,(R Z1469 u21 21),(R u57 Z2950 57),Z5969⟩,⟨⟨Z709,(R Z7353 u98 98),Z709,Z709⟩,Z1651,(R u56 Z3281 56),Z6345⟩,⟨⟨Z904,(R (R Z7646 u98 98) u110 110),Z904,Z904⟩,(R u37 Z2287 37),Z3652,Z6682⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6926 u70 70) u110 110),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7828 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u37 Z2712 37),Z4960⟩,⟨⟨Z582,(R (R Z7138 u44 44) u108 108),Z582,Z582⟩,Z1525,(R u121 (R u91 Z3038 91) 121),(R Z6066 u70 70)⟩,⟨⟨Z744,(R (R Z7381 u44 44) u108 108),Z744,Z744⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),Z3353,(R (R Z6466 u44 44) u108 108)⟩,⟨⟨Z1005,(R Z7674 u110 110),Z1005,Z1005⟩,Z2392,Z3754,(R Z6740 u104 104)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z6992 u70 70) u98 98),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u27 Z1363 27),(R (R Z2854 u117 117) u120 120),Z5124⟩,⟨⟨Z639,(R (R Z7207 u82 82) u104 104),Z639,Z639⟩,(R u27 Z1570 27),(R (R Z3155 u109 109) u117 117),(R (R Z6142 u44 44) u108 108)⟩,⟨⟨Z768,(R (R (R Z7461 u44 44) u104 104) u108 108),Z768,Z768⟩,(R u37 Z1960 37),Z3437,(R (R (R Z6542 u44 44) u98 98) u108 108)⟩,⟨⟨(R u85 Z1073 85),(R (R Z7733 u98 98) u104 104),(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2439,Z3841,Z6782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6789,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z7739 u98 98),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,Z2450,Z3862⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R (R Z7001 u70 70) u104 104),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,(R u27 Z1377 27),(R u56 Z2865 56),Z5146⟩,⟨⟨(R Z665 u69 69),(R (R Z7241 u44 44) u108 108),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u91 Z1590 91),(R u118 Z3186 118),Z6198⟩,⟨⟨Z777,(R (R Z7469 u44 44) u108 108),Z777,Z777⟩,(R u37 Z1971 37),Z3446,(R (R Z6573 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6849 u44 44) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1176 85),(R Z7765 u98 98),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u118 Z2568 118),(R Z4784 u8 8)⟩,⟨⟨(R u1 Z424 1),(R Z7033 u70 70),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1421 91),(R u121 Z2930 121),Z5750⟩,⟨⟨Z684,Z7296,Z684,Z684⟩,Z1632,Z3262,Z6289⟩,⟨⟨Z824,(R (R Z7541 u82 82) u104 104),Z824,Z824⟩,(R (R (R Z2164 u98 98) u108 108) u110 110),Z3579,(R (R (R Z6631 u44 44) u108 108) u110 110)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1222 u8 8),(R (R Z7806 u104 104) u110 110),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u56 Z2660 56),(R Z4853 u8 8)⟩,⟨⟨Z511,(R (R Z7111 u44 44) u108 108),Z511,Z511⟩,(R u85 Z1487 85),(R u121 Z2976 121),(R Z6000 u104 104)⟩,⟨⟨Z724,(R Z7361 u98 98),Z724,Z724⟩,Z1658,(R Z3311 u120 120),(R Z6366 u82 82)⟩,⟨⟨Z909,(R Z7654 u110 110),Z909,Z909⟩,Z2342,Z3670,(R Z6716 u70 70)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z6940 u70 70) u110 110),(R Z192 u100 100),(R Z192 u100 100)⟩,(R u121 (R u91 Z1295 91) 121),(R u118 (R u102 Z2799 102) 118),Z5081⟩,⟨⟨(R Z591 u44 44),(R (R (R Z7152 u44 44) u108 108) u110 110),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1533,Z3096,Z6101⟩,⟨⟨Z754,(R Z7426 u104 104),Z754,Z754⟩,(R u36 Z1824 36),Z3378,Z6498⟩,⟨⟨Z1025,(R Z7695 u98 98),Z1025,Z1025⟩,Z2407,Z3787,(R Z6756 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6804 u82 82),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1109,(R (R Z7743 u98 98) u104 104),Z1109,Z1109⟩,(R (R (R Z2482 u104 104) u108 108) u110 110),Z3875⟩,⟨⟨Z384,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),Z384,Z384⟩,(R u91 Z1381 91),(R u56 Z2869 56),Z5171⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7258 u44 44) u108 108),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u91 Z1597 91),Z3211,(R Z6209 u110 110)⟩,⟨⟨(R Z798 u8 8),(R Z7477 u110 110),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u56 (R u36 Z2017 36) 56),Z3472,Z6596⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6857 u104 104) u110 110),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,(R (R Z7777 u44 44) u108 108),Z1184,Z1184⟩,Z2615,(R Z4800 u8 8)⟩,⟨⟨(R u65 Z441 65),(R Z7060 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1426 91),(R u121 Z2935 121),Z5852⟩,⟨⟨Z688,(R (R (R Z7313 u44 44) u82 82) u108 108),Z688,Z688⟩,Z1643,(R u56 Z3266 56),Z6313⟩,⟨⟨(R u1 Z833 1),(R (R (R Z7548 u44 44) u82 82) u108 108),(R u1 Z833 1),(R u1 Z833 1)⟩,(R Z2194 u44 44),Z3613,(R (R Z6645 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z6894 u44 44) u70 70) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1249 u120 120),(R (R (R Z7818 u44 44) u108 108) u110 110),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2675,(R Z4886 u8 8)⟩,⟨⟨(R u27 Z531 27),(R Z7128 u98 98),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1501,(R u121 Z2981 121),(R (R Z6004 u44 44) u108 108)⟩,⟨⟨Z731,(R (R Z7371 u104 104) u110 110),Z731,Z731⟩,(R u37 (R u1 Z1678 1) 37),(R Z3316 u120 120),(R Z6385 u82 82)⟩,⟨⟨(R u91 Z977 91),(R Z7662 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2351 u38 38),Z3724,(R (R Z6725 u70 70) u110 110)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6973 u70 70),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1321,(R u56 Z2810 56),Z5096⟩,⟨⟨Z602,(R (R Z7157 u44 44) u108 108),Z602,Z602⟩,Z1548,(R Z3102 u108 108),Z6125⟩,⟨⟨Z759,(R Z7438 u110 110),Z759,Z759⟩,(R u36 Z1834 36),Z3385,(R Z6509 u110 110)⟩,⟨⟨Z1035,(R (R (R Z7712 u44 44) u108 108) u110 110),Z1035,Z1035⟩,(R (R Z2430 u103 103) u109 109),Z3828,Z6768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6832 u44 44) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R (R (R Z7750 u44 44) u98 98) u108 108),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,(R u57 Z2490 57),Z3883⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z7014 u70 70) u104 104),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,(R u91 Z1388 91),(R u56 Z2879 56),Z5479⟩,⟨⟨Z674,(R Z7268 u104 104),Z674,Z674⟩,Z1617,Z3240,(R Z6237 u82 82)⟩,⟨⟨Z805,(R Z7507 u82 82),Z805,Z805⟩,Z2086,Z3498,(R (R (R Z6604 u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨Z88,(R (R (R Z6863 u44 44) u108 108) u110 110),Z88,Z88⟩,⟨(R u85 Z1190 85),(R Z7782 u110 110),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2627,(R Z4810 u8 8)⟩,⟨⟨Z481,(R Z7072 u98 98),Z481,Z481⟩,(R u91 Z1430 91),(R u121 Z2943 121),Z5959⟩,⟨⟨Z698,Z7339,Z698,Z698⟩,Z1648,(R u56 Z3275 56),(R Z6325 u110 110)⟩,⟨⟨Z896,(R Z7643 u98 98),Z896,Z896⟩,Z2214,Z3639,(R Z6665 u110 110)⟩⟩,⟨⟨⟨Z141,(R Z6921 u70 70),Z141,Z141⟩,⟨(R Z1253 u120 120),(R (R Z7823 u44 44) u108 108),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R (R Z2696 u100 100) u120 120),(R Z4902 u8 8)⟩,⟨⟨Z560,(R Z7132 u98 98),Z560,Z560⟩,Z1515,(R u57 (R u27 Z3014 27) 57),(R Z6038 u70 70)⟩,⟨⟨Z738,(R (R (R Z7377 u44 44) u108 108) u110 110),Z738,Z738⟩,Z1791,Z3340,Z6457⟩,⟨⟨Z1001,(R (R Z7669 u44 44) u108 108),Z1001,Z1001⟩,Z2382,Z3749,Z6733⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6983 u70 70),(R Z272 u38 38),(R Z272 u38 38)⟩,(R Z1355 u82 82),Z2821,Z5102⟩,⟨⟨(R Z614 u108 108),(R (R Z7181 u44 44) u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u27 Z1554 27),(R u121 Z3132 121),(R Z6132 u98 98)⟩,⟨⟨Z764,(R Z7449 u98 98),Z764,Z764⟩,(R u37 Z1879 37),Z3415,(R Z6536 u98 98)⟩,⟨⟨(R Z1039 u82 82),(R (R Z7717 u44 44) u108 108),(R Z1039 u82 82),(R Z1039 u82 82)⟩,Z2435,Z3837,(R Z6773 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6840 u98 98) u104 104),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1158,(R (R Z7757 u98 98) u110 110),Z1158,Z1158⟩,(R (R Z2537 u97 97) u117 117),(R Z4755 u8 8)⟩,⟨⟨Z406,(R (R (R Z7018 u44 44) u70 70) u108 108),Z406,Z406⟩,(R u27 Z1398 27),(R u57 Z2918 57),Z5507⟩,⟨⟨Z679,(R (R Z7274 u44 44) u108 108),Z679,Z679⟩,Z1622,Z3257,(R (R Z6265 u44 44) u108 108)⟩,⟨⟨Z817,(R (R Z7529 u82 82) u98 98),Z817,Z817⟩,Z2122,Z3572,(R Z6611 u104 104)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6868 u44 44) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1206,(R (R (R Z7801 u44 44) u104 104) u108 108),Z1206,Z1206⟩,Z2644,(R Z4833 u8 8)⟩,⟨⟨Z506,(R (R Z7085 u82 82) u98 98),Z506,Z506⟩,(R Z1473 u21 21),(R u57 Z2952 57),(R Z5973 u82 82)⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z7354 u98 98) u104 104),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,Z1652,(R u56 Z3282 56),(R Z6357 u82 82)⟩,⟨⟨Z905,(R Z7647 u98 98),Z905,Z905⟩,(R u37 Z2290 37),Z3654,Z6694⟩⟩,⟨⟨⟨Z188,(R Z6935 u70 70),Z188,Z188⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7829 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u37 Z2714 37),Z5065⟩,⟨⟨(R Z587 u44 44),(R (R (R Z7145 u44 44) u104 104) u108 108),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1526,(R u121 (R u91 Z3040 91) 121),(R (R (R Z6074 u44 44) u70 70) u108 108)⟩,⟨⟨Z750,(R (R Z7382 u44 44) u108 108),Z750,Z750⟩,(R (R Z1817 u97 97) u103 103),Z3372,(R (R Z6468 u44 44) u108 108)⟩,⟨⟨Z1008,(R Z7676 u110 110),Z1008,Z1008⟩,Z2401,Z3756,(R (R Z6741 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R (R Z6993 u70 70) u98 98) u104 104),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u27 Z1365 27),(R (R (R Z2855 u103 103) u117 117) u120 120),Z5125⟩,⟨⟨Z640,(R (R (R Z7208 u44 44) u82 82) u108 108),Z640,Z640⟩,(R u27 Z1571 27),Z3158,(R Z6145 u110 110)⟩,⟨⟨Z770,(R (R Z7462 u104 104) u110 110),Z770,Z770⟩,(R u37 Z1961 37),Z3439,(R (R (R Z6544 u44 44) u98 98) u108 108)⟩,⟨⟨(R u85 Z1079 85),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u85 Z1079 85),(R u85 Z1079 85)⟩,Z2443,Z3854,(R Z6785 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6796 u82 82) u98 98),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R Z7740 u98 98),Z1095,Z1095⟩,Z2451,Z3866⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R (R (R Z7002 u44 44) u70 70) u108 108),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,(R u91 Z1378 91),(R u56 Z2866 56),Z5147⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z7249 u98 98) u104 104),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u91 Z1591 91),(R u118 Z3195 118),(R Z6201 u104 104)⟩,⟨⟨Z783,(R (R Z7470 u44 44) u108 108),Z783,Z783⟩,(R u37 Z1972 37),Z3463,(R (R Z6574 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6851,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1177 85),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u118 Z2578 118),(R Z4788 u8 8)⟩,⟨⟨Z429,(R Z7043 u98 98),Z429,Z429⟩,(R u91 Z1422 91),(R u121 Z2931 121),Z5751⟩,⟨⟨Z685,(R (R Z7300 u44 44) u108 108),Z685,Z685⟩,Z1640,Z3263,(R Z6293 u82 82)⟩,⟨⟨Z826,(R (R Z7544 u82 82) u104 104),Z826,Z826⟩,(R (R (R Z2165 u98 98) u108 108) u110 110),Z3589,(R (R Z6637 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1233,(R (R Z7807 u104 104) u110 110),Z1233,Z1233⟩,(R u56 (R u36 Z2664 36) 56),(R Z4856 u8 8)⟩,⟨⟨(R u27 Z518 27),Z7114,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u85 Z1493 85),(R u121 Z2977 121),(R (R Z6001 u44 44) u108 108)⟩,⟨⟨Z726,(R Z7362 u104 104),Z726,Z726⟩,(R u37 (R u1 Z1666 1) 37),(R Z3312 u120 120),(R (R Z6369 u82 82) u104 104)⟩,⟨⟨Z959,Z7655,Z959,Z959⟩,Z2345,Z3697,(R Z6720 u70 70)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z6944 u70 70),(R Z193 u100 100),(R Z193 u100 100)⟩,(R u121 (R u91 Z1296 91) 121),(R (R u118 (R Z2801 u117 117) 118) u120 120),Z5089⟩,⟨⟨Z592,(R (R Z7153 u44 44) u108 108),Z592,Z592⟩,Z1534,(R Z3099 u108 108),Z6105⟩,⟨⟨Z755,(R (R Z7427 u44 44) u108 108),Z755,Z755⟩,(R u36 Z1825 36),Z3380,(R (R Z6505 u44 44) u108 108)⟩,⟨⟨Z1032,(R (R Z7698 u44 44) u108 108),Z1032,Z1032⟩,Z2408,Z3801,(R (R Z6757 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6822 u44 44) u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1112,(R (R Z7746 u98 98) u104 104),Z1112,Z1112⟩,(R (R (R Z2483 u104 104) u108 108) u110 110),Z3876⟩,⟨⟨Z385,(R (R (R Z7010 u70 70) u104 104) u110 110),Z385,Z385⟩,(R u91 Z1382 91),(R u56 Z2876 56),Z5177⟩,⟨⟨Z671,(R (R (R Z7265 u44 44) u104 104) u108 108),Z671,Z671⟩,(R u91 Z1598 91),Z3219,Z6217⟩,⟨⟨(R Z799 u8 8),(R (R Z7502 u82 82) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u56 (R u36 Z2028 36) 56),Z3475,(R (R (R Z6601 u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6858 u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1186 85),(R (R Z7778 u44 44) u108 108),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2619,(R Z4802 u8 8)⟩,⟨⟨Z459,(R (R Z7061 u44 44) u108 108),Z459,Z459⟩,(R u91 Z1427 91),(R u121 Z2937 121),Z5872⟩,⟨⟨Z689,(R Z7333 u98 98),Z689,Z689⟩,Z1645,(R u56 Z3269 56),(R Z6317 u104 104)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z7550 u44 44) u82 82) u108 108),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z2207,Z3616,(R (R Z6648 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6909 u70 70) u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1250 u120 120),(R (R (R Z7819 u44 44) u108 108) u110 110),(R Z1250 u120 120),(R Z1250 u120 120)⟩,Z2677,(R Z4887 u8 8)⟩,⟨⟨(R u91 Z544 91),(R (R Z7129 u98 98) u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1504,(R u121 Z2982 121),Z6013⟩,⟨⟨Z732,(R Z7372 u104 104),Z732,Z732⟩,(R u36 Z1726 36),Z3317,(R Z6393 u82 82)⟩,⟨⟨Z985,(R Z7665 u104 104),Z985,Z985⟩,(R Z2353 u38 38),Z3742,(R Z6726 u70 70)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6974 u70 70) u104 104),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1324,(R u56 Z2815 56),Z5097⟩,⟨⟨Z603,(R Z7161 u110 110),Z603,Z603⟩,Z1549,(R u57 Z3106 57),(R Z6129 u98 98)⟩,⟨⟨Z760,Z7442,Z760,Z760⟩,(R u36 Z1837 36),Z3386,Z6517⟩,⟨⟨(R Z1036 u82 82),(R (R Z7713 u44 44) u108 108),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R (R Z2432 u103 103) u109 109),Z3830,Z6770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6833 u110 110),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u118 Z1136 118),(R (R (R Z7752 u44 44) u98 98) u108 108),(R u118 Z1136 118),(R u118 Z1136 118)⟩,(R u121 Z2516 121),Z4367⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R (R Z7015 u70 70) u104 104),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,(R u91 Z1393 91),(R u56 (R Z2880 u54 54) 56),Z5491⟩,⟨⟨Z675,(R Z7270 u104 104),Z675,Z675⟩,Z1618,Z3245,Z6245⟩,⟨⟨Z812,(R (R (R Z7515 u44 44) u82 82) u108 108),Z812,Z812⟩,(R u121 Z2093 121),Z3512,(R (R Z6605 u104 104) u110 110)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6864 u44 44) u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,(R (R (R (R Z7797 u44 44) u104 104) u108 108) u110 110),Z1193,Z1193⟩,Z2630,(R Z4811 u8 8)⟩,⟨⟨Z482,(R Z7074 u104 104),Z482,Z482⟩,Z1446,(R u121 Z2944 121),Z5961⟩,⟨⟨Z700,Z7341,Z700,Z700⟩,Z1649,(R u56 Z3278 56),Z6333⟩,⟨⟨Z898,(R (R Z7644 u98 98) u104 104),Z898,Z898⟩,(R u37 Z2278 37),Z3641,(R Z6669 u110 110)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z6924 u70 70) u104 104),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1254,(R (R Z7825 u44 44) u108 108),Z1254,Z1254⟩,(R (R Z2698 u100 100) u120 120),Z4908⟩,⟨⟨Z565,(R Z7135 u98 98),Z565,Z565⟩,Z1521,(R u57 (R u27 Z3015 27) 57),(R (R Z6046 u70 70) u82 82)⟩,⟨⟨Z739,(R (R Z7378 u44 44) u108 108),Z739,Z739⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),Z3341,(R Z6461 u104 104)⟩,⟨⟨Z1002,(R (R Z7671 u44 44) u108 108),Z1002,Z1002⟩,Z2388,Z3750,Z6737⟩⟩,⟨⟨⟨Z300,(R (R (R Z6985 u44 44) u70 70) u108 108),Z300,Z300⟩,(R Z1357 u82 82),Z2850,Z5116⟩,⟨⟨(R Z616 u108 108),(R Z7194 u104 104),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u27 Z1559 27),(R u121 Z3138 121),(R Z6139 u104 104)⟩,⟨⟨Z765,(R Z7451 u98 98),Z765,Z765⟩,(R (R u37 Z1888 37) u38 38),Z3432,(R (R Z6538 u98 98) u104 104)⟩,⟨⟨(R Z1041 u82 82),(R Z7719 u110 110),(R Z1041 u82 82),(R Z1041 u82 82)⟩,Z2437,Z3839,Z6774⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z6841 u44 44) u98 98) u108 108),Z35,Z35⟩,⟨Z1167,(R Z7759 u98 98),Z1167,Z1167⟩,Z2541,(R Z4759 u8 8)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z7020 u44 44) u70 70) u108 108),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u27 Z1400 27),(R u57 Z2925 57),Z5735⟩,⟨⟨Z680,(R (R Z7276 u44 44) u108 108),Z680,Z680⟩,Z1626,Z3258,(R (R Z6266 u44 44) u108 108)⟩,⟨⟨Z818,(R (R (R Z7532 u44 44) u82 82) u108 108),Z818,Z818⟩,Z2124,Z3574,(R Z6621 u104 104)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6869 u110 110),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 Z1208 56),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2646,(R Z4838 u8 8)⟩,⟨⟨Z507,(R (R Z7087 u82 82) u104 104),Z507,Z507⟩,(R u85 Z1475 85),(R u121 Z2973 121),Z5985⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R (R Z7355 u44 44) u98 98) u108 108),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,Z1653,(R u56 Z3284 56),(R Z6358 u82 82)⟩,⟨⟨Z906,(R Z7648 u98 98),Z906,Z906⟩,(R u37 Z2291 37),Z3656,Z6697⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z6937 u70 70),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7832 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R Z2722 u21 21) u54 54),Z5066⟩,⟨⟨(R Z588 u44 44),(R (R Z7146 u104 104) u110 110),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1527,(R u121 (R u91 Z3041 91) 121),(R (R Z6078 u70 70) u110 110)⟩,⟨⟨Z751,Z7388,Z751,Z751⟩,(R u36 Z1819 36),Z3373,(R Z6469 u110 110)⟩,⟨⟨Z1014,Z7678,Z1014,Z1014⟩,Z2403,Z3757,Z6743⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u27 Z1367 27),(R (R (R Z2856 u103 103) u117 117) u120 120),Z5126⟩,⟨⟨Z642,(R Z7230 u104 104),Z642,Z642⟩,(R u91 Z1580 91),Z3174,(R Z6178 u82 82)⟩,⟨⟨Z772,(R Z7463 u104 104),Z772,Z772⟩,(R u37 Z1962 37),Z3441,(R Z6554 u98 98)⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z7735 u98 98) u110 110),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,Z2444,Z3858,(R (R Z6786 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16774 ok16774)
