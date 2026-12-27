import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s33978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023743073) (lf 8707800036183045177370) (lf 57349)) (node (lf 55528894308389) (lf 878307491996762156) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559225) (lf 7896044232040197341236) (lf 12953559225) (lf 12953559225)) (node (lf 59930430971941) (lf 990869989521211400) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 352267) (lf 3326235) (lf 122052099473450) (lf 352267)) (node (lf 33538124898317) (lf 1026937276360065108) (lf 33538124898317) (lf 33538124898317)) (node (lf 1794187) (lf 87964353036296) (lf 1794187) (lf 1794187)) (node (lf 8255299691) (lf 1044938474622779400) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230220957683957892) (lf 3178845) (lf 8781695128555888640080) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 7084324427007554584600) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510272597) (lf 990869989521514510) (lf 6510272597) (lf 6510272597)) (node (lf 958515) (lf 8707583855704349605900) (lf 958515) (lf 958515))) (node (node (lf 8117414157133615890572) (lf 1116976279800709144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222026797) (lf 954868684588482624) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 114361222430788) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 9445579720543152078862) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1138823) (lf 141304359002337) (lf 846764695439769632) (lf 1138823)) (node (lf 125906229436549) (lf 1008913530592428078) (lf 125906229436549) (lf 125906229436549)) (node (lf 6778691653) (lf 9298113881832055013440) (lf 6778691653) (lf 6778691653)) (node (lf 1099008067021611172) (lf 1071938082556772360) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 9961593105863866925062) (lf 3244331) (lf 999902477678051388) (lf 9961593105863866925062)) (node (lf 130304812884109) (lf 1026943869671735392) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989263) (lf 114361222430728) (lf 6375989263) (lf 6375989263)) (node (lf 13429788191944845590572) (lf 1062958370958917640) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 18143619751945) (lf 3309933) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515699) (lf 8265105198911463276568) (lf 1515699) (lf 1515699)) (node (lf 991329) (lf 846761396367941658) (lf 991329) (lf 991329)) (node (lf 1728691) (lf 891789696731480076) (lf 1728691) (lf 1728691))) (node (node (lf 87421577519247) (lf 116561320050772) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665309) (lf 125354795466852) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 135805658841156) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672121417788) (lf 8781343814799604269076) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 8781650066171335786528) (lf 1409392645)) (node (lf 15503581351) (lf 1116999922052169780) (lf 15503581351) (lf 15503581351)) (node (lf 860231) (lf 1008923971792142422) (lf 860231) (lf 860231)) (node (lf 62129454243941) (lf 891800691847462920) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 114359947870348) (lf 3522871) (lf 1071971067906097220) (lf 114359947870348)) (node (lf 16040452239) (lf 1135032459752079460) (lf 16040452239) (lf 16040452239)) (node (lf 123159329751244) (lf 140749501890568) (lf 123159329751244) (lf 123159329751244)) (node (lf 69826572574823) (lf 1071978764487606280) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10404369013426501148682) (lf 3539321) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4362543157) (lf 774711505353801768) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 990879885126164512) (lf 14832853147) (lf 14832853147)) (node (lf 16980549813) (lf 9445669791436188024844) (lf 16980549813) (lf 16980549813))) (node (node (lf 53330676293663) (lf 837756401438113822) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697964) (lf 6862999535715749363752) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510321745) (lf 1044956066809086003) (lf 6510321745) (lf 6510321745)) (node (lf 139104664395965) (lf 1062930883168206868) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764852231) (lf 3211535) (lf 1044925280483311652) (lf 4764852231)) (node (lf 128105521160357) (lf 1008911878976176192) (lf 128105521160357) (lf 128105521160357)) (node (lf 745539) (lf 9372081032898448162936) (lf 745539) (lf 745539)) (node (lf 8121098345) (lf 1071946878649925640) (lf 8121098345) (lf 8121098345))) (node (node (lf 10182981059645284720658) (lf 3260741) (lf 8117504250012521594950) (lf 10182981059645284720658)) (node (lf 434227) (lf 1144050657881211000) (lf 434227) (lf 434227)) (node (lf 1098999269653364884) (lf 1071933684510515212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946281) (lf 8117234002149041668108) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121506572230805) (lf 107212853936152) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622825) (lf 810743600907714606) (lf 16711622825) (lf 16711622825)) (node (lf 123709890978005) (lf 7986511914) (lf 123709890978005) (lf 123709890978005)) (node (lf 136905641238713) (lf 7674539167076483022862) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123705863938201) (lf 878307491728326696) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 7896161321232462676012) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474209) (lf 936825693675814920) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358756543) (lf 936833390257455130) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 155655) (lf 70926889590881) (lf 8781641055673546145818) (lf 155655)) (node (lf 88255274414891845003001860) (lf 1026927928967725100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953526433) (lf 9150422829054728552500) (lf 12953526433) (lf 12953526433)) (node (lf 107598678076773038304280612) (lf 1071934784021839880) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155085) (lf 3277089) (lf 140746078847018) (lf 1155085)) (node (lf 59927477723173) (lf 1135023667417153620) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906513101) (lf 135800692178952) (lf 15906513101) (lf 15906513101)) (node (lf 16846266603) (lf 108856349327368) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838675991) (lf 3293533) (lf 5838675991) (lf 5838675991)) (node (lf 134702322458773) (lf 9150359763266782461976) (lf 134702322458773) (lf 134702322458773)) (node (lf 794711) (lf 806232304161914900) (lf 794711) (lf 794711)) (node (lf 111830139851395718072385586) (lf 7674584201973245181964) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022421519) (lf 107212988186654) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 1144019868938387520) (lf 68723570860077) (lf 68723570860077)) (node (lf 105784551419033653416149022) (lf 135804450734148) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9372081034554964132026) (lf 999877188910612494) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1204363) (lf 141304358772929) (lf 990879885126303776) (lf 1204363)) (node (lf 8412526037914533249156) (lf 107214061568046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 9150593972437638709312) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777123) (lf 84666958954504) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11745222791) (lf 3359023) (lf 1153024867290349628) (lf 11745222791)) (node (lf 61026049810471) (lf 123158389456992) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040730831) (lf 120958292295688) (lf 16040730831) (lf 16040730831)) (node (lf 139104127590605) (lf 999913472794427400) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2214797321) (lf 3441009) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 9150593950447406153752) (lf 2023609) (lf 2023609)) (node (lf 12691900407449786155032) (lf 936833390257528858) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8121131093) (lf 1044912086343778316) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365592731) (lf 125354795688036) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021021) (lf 1135043456009207928) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371950412022486253726) (lf 1112503470458011718) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768189) (lf 738671705568083988) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 891802890870800420) (lf 4630683653)) (node (lf 31338833158153) (lf 954870335869190202) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047094341) (lf 1135030259722092640) (lf 7047094341) (lf 7047094341)) (node (lf 66528037642343) (lf 1044923081459761160) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812127763) (lf 3309885) (lf 1062970465587003460) (lf 1812127763)) (node (lf 11745468585) (lf 126456924340326) (lf 11745468585) (lf 11745468585)) (node (lf 14430134419) (lf 806229005090111500) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 1153049056546455560) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543145) (lf 92369446633512) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 90163376373796) (lf 14698569883) (lf 14698569883)) (node (lf 991351) (lf 8560289126291302236172) (lf 991351) (lf 991351))) (node (node (lf 10625756967207516225560) (lf 963857191004717086) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808193998979228) (lf 1026913081534218280) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555735073) (lf 1153043562411065438) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345000124) (lf 8117504222524730900500) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208351879) (lf 3326223) (lf 8117504231320823922724) (lf 11208351879)) (node (lf 58827026571307) (lf 1026927930309902400) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695949) (lf 135803645329459) (lf 1695949) (lf 1695949)) (node (lf 136904835916005) (lf 108856349114376) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117108257235091) (lf 3195211) (lf 8707863110767084290118) (lf 117108257235091)) (node (lf 1482931) (lf 810733705034629144) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 806225706689396750) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 7305604284502109274124) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 103914654638229) (lf 878307490654584856) (lf 103914654638229) (lf 103914654638229)) (node (lf 94905178124558541550665770) (lf 954862087518715956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890928797) (lf 120952453488682) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315284664) (lf 7674566188674247294990) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12953329817) (lf 1026913083346157608) (lf 12953329817) (lf 12953329817)) (node (lf 12819226783) (lf 1008900882047959084) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564941984) (lf 1062926485121237000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881521099734106302) (lf 936833390257668122) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 548883) (lf 70926889394241) (lf 738678302637850656) (lf 548883)) (node (lf 99517413499043) (lf 1135014320024813612) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 1008905280094470196) (lf 1597507) (lf 1597507)) (node (lf 134706081112293) (lf 81366679191560) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1206988890263601156) (lf 3375401) (lf 1062963868517138474) (lf 1206988890263601156)) (node (lf 11611185293) (lf 1026938372113596502) (lf 11611185293) (lf 11611185293)) (node (lf 15906480269) (lf 103366105989128) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930667) (lf 127550328700936) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14429659287) (lf 3277151) (lf 14429659287) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 7822230218754297856024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 712729) (lf 98416223354900) (lf 712729) (lf 712729)) (node (lf 2007251) (lf 76970377691148) (lf 2007251) (lf 2007251))) (node (node (lf 52231030448159) (lf 107213927710764) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570810925) (lf 116558702444628) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862875) (lf 127555362160708) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492573) (lf 1152999578522910734) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597587) (lf 141303956119745) (lf 1071944679626932256) (lf 1597587)) (node (lf 3154452519) (lf 878304193998700596) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489704943750) (lf 1135012667536048192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 999883785980035080) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574514024582) (lf 3375413) (lf 1044943972181000260) (lf 7600842271574514024582)) (node (lf 61026049777679) (lf 1144037459110920259) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845519) (lf 127555362160648) (lf 16040845519) (lf 16040845519)) (node (lf 1135037413930598572) (lf 1153035862406725640) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87971199107220) (lf 3391859) (lf 87971199107220) (lf 87971199107220)) (node (lf 1564839) (lf 837756402578964510) (lf 1564839) (lf 1564839)) (node (lf 8255152219) (lf 1153006175592538138) (lf 8255152219) (lf 8255152219)) (node (lf 7852564533) (lf 7674737324360576057356) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191075032088930599054) (lf 10469900355) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557073053) (lf 9371720695450234617886) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329693) (lf 1071965570347876403) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719085) (lf 81368424202260) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074183301) (lf 3227913) (lf 1153011673150603300) (lf 11074183301)) (node (lf 89464347826474012186542088) (lf 1035935129162006586) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7046995977) (lf 9372081019704308629600) (lf 7046995977) (lf 7046995977)) (node (lf 66527500754985) (lf 846766893925957640) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403111059) (lf 3408193) (lf 1062971565098647620) (lf 10403111059)) (node (lf 1433769) (lf 136348770959472) (lf 1433769) (lf 1433769)) (node (lf 7852499029) (lf 846775145632071692) (lf 7852499029) (lf 7852499029)) (node (lf 110621361574202983892762670) (lf 6051171644292049518604) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 8043618171440365453450) (lf 3383707) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 810742501396086828) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 891802890870874148) (lf 68725987057755) (lf 68725987057755)) (node (lf 2040055) (lf 8781713105571002810380) (lf 2040055) (lf 2040055))) (node (node (lf 10805829789) (lf 1026927928028200990) (lf 10805829789) (lf 10805829789)) (node (lf 4362592287) (lf 1116985074618597416) (lf 4362592287) (lf 4362592287)) (node (lf 8657838113) (lf 666609712007053320) (lf 8657838113) (lf 8657838113)) (node (lf 2089087) (lf 8707854076080038838292) (lf 2089087) (lf 2089087)))) (node (node (node (lf 891803995751956615) (lf 3277077) (lf 8781713118765142343716) (lf 891803995751956615)) (node (lf 90068884478223274941366282) (lf 1116998270033264704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679499) (lf 78068748238856) (lf 1679499) (lf 1679499)) (node (lf 136355080093924) (lf 127550328487944) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 117110136316053) (lf 3178833) (lf 8781713137456840015942) (lf 117110136316053)) (node (lf 1482805) (lf 85772108431384) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 846754799298174990) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084186193) (lf 8781343810401557757964) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 103914386137229) (lf 963877532842246168) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001394393243) (lf 1135006072613863476) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510330736797) (lf 891816085010481203) (lf 121510330736797) (lf 121510330736797)) (node (lf 8523849851) (lf 7674584203072756809742) (lf 8523849851) (lf 8523849851))) (node (node (lf 2885984291) (lf 1116999921246863400) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 1116987273641852972) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 693632409685573640) (lf 15504023779) (lf 15504023779)) (node (lf 2105473) (lf 1062934181703090202) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 70926084087873) (lf 846764694902751264) (lf 1138821)) (node (lf 125906229469349) (lf 878304193596047406) (lf 125906229469349) (lf 125906229469349)) (node (lf 811075) (lf 9298023806540972556346) (lf 811075) (lf 811075)) (node (lf 1099008067021611234) (lf 990873288056143880) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1171471) (lf 3506473) (lf 1153051255569743914) (lf 1171471)) (node (lf 15906218125) (lf 1117010364661170262) (lf 15906218125) (lf 15906218125)) (node (lf 7449747535) (lf 108863664209928) (lf 7449747535) (lf 7449747535)) (node (lf 68726792429613) (lf 936857579513495560) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429708439) (lf 3506533) (lf 14429708439) (lf 14429708439)) (node (lf 516147) (lf 8265096191712208519192) (lf 516147) (lf 516147)) (node (lf 6510256153) (lf 999897533499818004) (lf 6510256153) (lf 6510256153)) (node (lf 2056403) (lf 1071933684510441484) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326811) (lf 107214867234874) (lf 122606352326811) (lf 122606352326811)) (node (lf 11658900736126696718380) (lf 123155772211296) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 140202833862863) (lf 135805524607044) (lf 140202833862863) (lf 140202833862863)) (node (lf 68726792364093) (lf 8781587005880947834894) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 872488965) (lf 1157564758855778496) (lf 8781587015776552484896) (lf 872488965)) (node (lf 15503532199) (lf 1026919680415924276) (lf 15503532199) (lf 15503532199)) (node (lf 4765294601) (lf 9372081002112122585152) (lf 4765294601) (lf 4765294601)) (node (lf 9076870068535266394278) (lf 738678302235164680) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1712271) (lf 3522869) (lf 990906273405468740) (lf 1712271)) (node (lf 11745419407) (lf 125353654616164) (lf 11745419407) (lf 11745419407)) (node (lf 7584096337) (lf 135805524606984) (lf 7584096337) (lf 7584096337)) (node (lf 1135037413527748780) (lf 1071977664975962120) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 1026907586928869406) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 98417028661280) (lf 6376087579) (lf 6376087579)) (node (lf 16712114389) (lf 8117504218126684389388) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 138548935221372) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971885) (lf 1008893185466564638) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338081) (lf 1112511167710609488) (lf 6510338081) (lf 6510338081)) (node (lf 141304224653501) (lf 936830091722784788) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1543577607) (lf 3260685) (lf 891802890871013412) (lf 1543577607)) (node (lf 128104447402149) (lf 1144021520219095098) (lf 128104447402149) (lf 128104447402149)) (node (lf 860169) (lf 1117019159479058534) (lf 860169) (lf 860169)) (node (lf 62129454227497) (lf 990882084149297160) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 29138736029715) (lf 3547567) (lf 1071984262045827140) (lf 29138736029715)) (node (lf 1581229) (lf 139651063988336) (lf 1581229) (lf 1581229)) (node (lf 121510330785941) (lf 990890333708189708) (lf 121510330785941) (lf 121510330785941)) (node (lf 1144045712696983726) (lf 8559928838321111941132) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 103914654638235) (lf 3309953) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 1008900885000749100) (lf 16711622837) (lf 16711622837)) (node (lf 1567305453124927572) (lf 1071946878650048548) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 2039929) (lf 8117234003248553295886) (lf 2039929) (lf 2039929))) (node (node (lf 12953329823) (lf 878296496611885096) (lf 12953329823) (lf 12953329823)) (node (lf 8523341871) (lf 7084387488397454164012) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 76968632614920) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358985967) (lf 738675004102967322) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1138699) (lf 3195163) (lf 1153024867290284074) (lf 1138699)) (node (lf 1417261) (lf 1144021520621748288) (lf 1417261) (lf 1417261)) (node (lf 1695883) (lf 81367283171336) (lf 1695883) (lf 1695883)) (node (lf 136355080077480) (lf 891816085010481160) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 6641530511650192507012) (lf 3293521) (lf 9445723872015111913552) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 7895918115857467949080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 135799216046094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13577380161132323209296) (lf 720652910756888588) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 6936696433977169445004) (lf 1026904287253135384) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1126003273486450842) (lf 102265051283514) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344028) (lf 108863664209988) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599019) (lf 936826793187688462) (lf 16980599019) (lf 16980599019))) (node (node (lf 1017911383462019235) (lf 810742500255236140) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806492703664705568800) (lf 8264979110216524578862) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8634112179769926238370) (lf 846754799297871880) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841345) (lf 8117459189826991996954) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 155653) (lf 70927023743041) (lf 8781587012478017601562) (lf 155653)) (node (lf 55528894341157) (lf 954870334929666092) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559201) (lf 8264979113515059462196) (lf 12953559201) (lf 12953559201)) (node (lf 57731139018789) (lf 999877188910170120) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155211) (lf 3178785) (lf 127550328700970) (lf 1155211)) (node (lf 59927477723179) (lf 1035944475614822484) (lf 59927477723179) (lf 59927477723179)) (node (lf 1925259) (lf 98417028366344) (lf 1925259) (lf 1925259)) (node (lf 7449960491) (lf 1062952873400696840) (lf 7449960491) (lf 7449960491))) (node (node (lf 7822230220957885309060) (lf 3195229) (lf 9445732885811436437596) (lf 7822230220957885309060)) (node (lf 134702591025317) (lf 7822194189957278826520) (lf 134702591025317) (lf 134702591025317)) (node (lf 712789) (lf 1044913185855266830) (lf 712789) (lf 712789)) (node (lf 1007667) (lf 8781370831999322030092) (lf 1007667) (lf 1007667))) (node (node (lf 1302559) (lf 1116999920173121560) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 1008911880117026880) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 114357195898948) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 891790796243107854) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1204359) (lf 141304359002305) (lf 8707709967489032486944) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1026916381881040942) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940565910645915652) (lf 9371900858127027437632) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 720660604922314760) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598986) (lf 3260715) (lf 1044938474622844988) (lf 9961593105864873598986)) (node (lf 1062952877763625100) (lf 1026943873429831776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731087) (lf 114357195898888) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639781) (lf 1071965570347876360) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 31338296188949) (lf 3285391) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564857) (lf 9150548914451132366872) (lf 1564857) (lf 1564857)) (node (lf 794649) (lf 98416626008090) (lf 794649) (lf 794649)) (node (lf 9224480056518695862450) (lf 936825693676273676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606218076311) (lf 117658214293590) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021045) (lf 136349911810160) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 936857579513495603) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792886373586534460) (lf 720657308803399700) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 9445732852826087604256) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 1135014320561684532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581641) (lf 9150593984532266614870) (lf 581641) (lf 581641)) (node (lf 66527500755045) (lf 936836688792256520) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 3359035) (lf 1153035862406725700) (lf 1204243)) (node (lf 131403384938639) (lf 1135032463510175844) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 140746079264776) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897071) (lf 1153043558988234760) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10404369013426299748362) (lf 3187075) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 3825639465) (lf 810740302372831272) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 1044923081459916832) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 8191345237617185357836) (lf 16443547861) (lf 16443547861))) (node (node (lf 53330676293657) (lf 864777999202385950) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697948) (lf 1008898683024703528) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838173) (lf 1071977664975962163) (lf 8657838173) (lf 8657838173)) (node (lf 139104127525053) (lf 1071938082557165588) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764917767) (lf 3244303) (lf 1062939679261229092) (lf 4764917767)) (node (lf 15637881001) (lf 1008911876090257472) (lf 15637881001) (lf 15637881001)) (node (lf 876611) (lf 16576307208) (lf 876611) (lf 876611)) (node (lf 66528037642281) (lf 1153011673150554120) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10182981059645083369476) (lf 3293509) (lf 8191291226307494019142) (lf 10182981059645083369476)) (node (lf 483379) (lf 1144052856904466556) (lf 483379) (lf 483379)) (node (lf 134154714497172) (lf 1071955127001006092) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084202605) (lf 8781316788803793485836) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 103914386186381) (lf 711652313336627224) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622809) (lf 1008901984512376878) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218715) (lf 16576446506) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956185273) (lf 720654008523685902) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12953329821) (lf 954870334661230632) (lf 12953329821) (lf 12953329821)) (node (lf 12819325103) (lf 8265096202707324796972) (lf 12819325103) (lf 12819325103)) (node (lf 141302345375905) (lf 990868890009567240) (lf 141302345375905) (lf 141302345375905)) (node (lf 140204578824415) (lf 1062934181702877210) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 286727) (lf 70926889590849) (lf 8560289133987883630618) (lf 286727)) (node (lf 88255274414894044026257412) (lf 1035935128222482476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559289) (lf 9297996781644673400884) (lf 17248559289) (lf 17248559289)) (node (lf 130307766132963) (lf 1152999578522468360) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 147335430619140) (lf 3326241) (lf 1062958370958917674) (lf 147335430619140)) (node (lf 59926403915789) (lf 1144030862913814612) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432077) (lf 3422896136) (lf 14027432077) (lf 14027432077)) (node (lf 16040943843) (lf 114354578554888) (lf 16040943843) (lf 16040943843))) (node (node (lf 84023517438318590189256710) (lf 3342685) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 9297933715856727310360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967255) (lf 738671706172063764) (lf 8120967255) (lf 8120967255)) (node (lf 2023669) (lf 8117306059743079727116) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165847) (lf 107213659275304) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738221977645) (lf 963886878959517780) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664121374) (lf 122057803939908) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2072701) (lf 1044913185855406094) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 141304224751841) (lf 999887084515262496) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1116999921649516590) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575865442498) (lf 9298167925027583557696) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108608643271) (lf 891797393312530440) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11745353871) (lf 3408175) (lf 936857579513495620) (lf 11745353871)) (node (lf 34637770743823) (lf 1117015865977405536) (lf 34637770743823) (lf 34637770743823)) (node (lf 14966972615) (lf 122052099334152) (lf 14966972615) (lf 14966972615)) (node (lf 139104127590573) (lf 1044949469739221000) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88520954929301) (lf 3457393) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564851) (lf 9371954879332323426328) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 999883785980239898) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 1062926485121695756) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218043535) (lf 125357413072996) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138605) (lf 1144050655263965304) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843297) (lf 1112511167039520838) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 6936714443421567451156) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 936838887815594020) (lf 4630814725)) (node (lf 57727112224777) (lf 1008913531397734458) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436383241) (lf 1144037459111051360) (lf 5436383241) (lf 5436383241)) (node (lf 7584161895) (lf 1062937480237678600) (lf 7584161895) (lf 7584161895))) (node (node (lf 10134659219) (lf 3326269) (lf 1071977664975962180) (lf 10134659219)) (node (lf 12953444525) (lf 1117019164512288870) (lf 12953444525) (lf 12953444525)) (node (lf 8043744303020015894674) (lf 806232303625043980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332567834702) (lf 1071986461069115400) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6862900449933387776138) (lf 3416479) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543129) (lf 1116985077034582056) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 846766893926080548) (lf 16846119067) (lf 16846119067)) (node (lf 1040503) (lf 8781650055176219508748) (lf 1040503) (lf 1040503))) (node (node (lf 1297089473536073758) (lf 1008893187278503966) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1564735) (lf 9150611973642008690728) (lf 1564735) (lf 1564735)) (node (lf 70925010313249) (lf 1071984262045827123) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513899808129212) (lf 8191291198819703324692) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 8191291207615796346916) (lf 13355835527)) (node (lf 58827831877675) (lf 1035935129564659776) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679555) (lf 135805256138803) (lf 1679555) (lf 1679555)) (node (lf 128108608659625) (lf 114354578341896) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516339626131) (lf 3260747) (lf 8781650087062056714310) (lf 99516339626131)) (node (lf 1532083) (lf 864776900563173400) (lf 1532083) (lf 1532083)) (node (lf 6376054855) (lf 693632411363393550) (lf 6376054855) (lf 6376054855)) (node (lf 70926084202577) (lf 7674539165976971395084) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 121506840682645) (lf 954846693215076376) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 1026919681556774964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218701) (lf 127550328561706) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521933496) (lf 738668407033200654) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15100813465) (lf 1026927928699289640) (lf 15100813465) (lf 15100813465)) (node (lf 17114325167) (lf 9150593961442522431532) (lf 17114325167) (lf 17114325167)) (node (lf 9445746397716005126304) (lf 1071933684510195720) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445881521099733975230) (lf 990876586591420442) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548899) (lf 70926621089889) (lf 738678304382681120) (lf 548899)) (node (lf 125906229436579) (lf 1144008871808360492) (lf 125906229436579) (lf 125906229436579)) (node (lf 565315) (lf 9371954894725486215220) (lf 565315) (lf 565315)) (node (lf 130307766132901) (lf 81368424022024) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11611119757) (lf 3408169) (lf 1153035862406725674) (lf 11611119757)) (node (lf 15906218149) (lf 1026938375871692886) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 12013043720) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 129749620391944) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671546515) (lf 3318163) (lf 10671546515) (lf 10671546515)) (node (lf 9002857884217955877012) (lf 7822257240352062128152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120885273) (lf 135799618699284) (lf 8120885273) (lf 8120885273)) (node (lf 2007219) (lf 936825693676060684) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915343) (lf 98966516621364) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658630518499585720364) (lf 1135023664799907924) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 123710025195679) (lf 127551335628868) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889492541) (lf 8117504219226196017166) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597603) (lf 1157564759124410592) (lf 1153009474127560736) (lf 1597603)) (node (lf 6912548903) (lf 878307492533633076) (lf 6912548903) (lf 6912548903)) (node (lf 5436399685) (lf 1144019866925006912) (lf 5436399685) (lf 5436399685)) (node (lf 131407143526599) (lf 1044919782924828680) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1171597) (lf 3391797) (lf 1062958370958917700) (lf 1171597)) (node (lf 61027123585039) (lf 1144037463741677664) (lf 61027123585039) (lf 61027123585039)) (node (lf 14966972559) (lf 135805256138760) (lf 14966972559) (lf 14966972559)) (node (lf 1067481769849749676) (lf 999920069864292360) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101165338640532) (lf 3539315) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564823) (lf 864778000343236638) (lf 1564823) (lf 1564823)) (node (lf 6241869851) (lf 738678303241830432) (lf 6241869851) (lf 6241869851)) (node (lf 7852433461) (lf 8117459182130410602508) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843104918) (lf 13087506544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472877) (lf 9371783745845017919518) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690051105) (lf 1071965574978715718) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719069) (lf 936830091722571796) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 90169886736517) (lf 3178765) (lf 846766894463025188) (lf 90169886736517)) (node (lf 10920940896786378440712) (lf 107214866874426) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 860241) (lf 1035953266137808996) (lf 860241) (lf 860241)) (node (lf 7047274537) (lf 90164517175304) (lf 7047274537) (lf 7047274537))) (node (node (lf 14161240211) (lf 3440961) (lf 1071978764487606340) (lf 14161240211)) (node (lf 1581231) (lf 136352529055856) (lf 1581231) (lf 1581231)) (node (lf 6241820693) (lf 98415686483980) (lf 6241820693) (lf 6241820693)) (node (lf 140203773485287) (lf 639588117464072204) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 8043618172539877081226) (lf 3441023) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 837764099160358956) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605909) (lf 891811143516471332) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089207) (lf 9445795892225754628108) (lf 2089207) (lf 2089207))) (node (node (lf 106113677910173) (lf 1116979578335592478) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523358271) (lf 6862999537914772619308) (lf 8523358271) (lf 8523358271)) (node (lf 70925010214945) (lf 693631310173929480) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023726687) (lf 8781641052375011262484) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1677795335) (lf 3326229) (lf 9445795905419894161444) (lf 1677795335)) (node (lf 90068884532267570048622602) (lf 1116999922857476160) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695939) (lf 98415820259336) (lf 1695939) (lf 1695939)) (node (lf 1117020816129425576) (lf 129749620178952) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 99516339626117) (lf 3211601) (lf 8191345275000580702288) (lf 99516339626117)) (node (lf 31339638464533) (lf 1134992878205894680) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 78069889392654) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926084153425) (lf 6051252709085342334988) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 121506572181645) (lf 1008889888743620632) (lf 121506572181645) (lf 121506572181645)) (node (lf 855787295844221082) (lf 1144013271868620852) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053717661) (lf 990895278289027123) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615675) (lf 8707601871202370748430) (lf 8389615675) (lf 8389615675))) (node (node (lf 2886000675) (lf 1135014319756378152) (lf 2886000675) (lf 2886000675)) (node (lf 70922862567457) (lf 1144008871808729132) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789603) (lf 720654007852449800) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841401) (lf 1071941381092048922) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204357) (lf 116061638510497148659695712) (lf 87965493968928) (lf 1204357)) (node (lf 125905424130181) (lf 878307492130979886) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 1008908578629353530) (lf 1630403) (lf 1630403)) (node (lf 1062977070778040484) (lf 999880487445102600) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 25840603750407) (lf 3522857) (lf 891816085010546748) (lf 25840603750407)) (node (lf 103915460010125) (lf 1117010368419266646) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465167) (lf 108859637678088) (lf 5436465167) (lf 5436465167)) (node (lf 13429788193594314408036) (lf 990900775847247880) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14429642887) (lf 3457383) (lf 14429642887) (lf 14429642887)) (node (lf 417831) (lf 954846691403137048) (lf 417831) (lf 417831)) (node (lf 991317) (lf 1062930883168067604) (lf 991317) (lf 991317)) (node (lf 2056371) (lf 1152998479011069964) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326807) (lf 105563586388032) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187765) (lf 1117015863360159840) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025097375) (lf 130849266237491) (lf 123710025097375) (lf 123710025097375)) (node (lf 114852675792889672658419804) (lf 8781650056275731136526) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 1157563659344150720) (lf 9445669802431304302624) (lf 1409359877)) (node (lf 11745419427) (lf 1026927929504596020) (lf 11745419427) (lf 11745419427)) (node (lf 663623) (lf 1135023662652325972) (lf 663623) (lf 663623)) (node (lf 9076843046387410583718) (lf 87963749056520) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1319053) (lf 3359031) (lf 999913472794427460) (lf 1319053)) (node (lf 16040452263) (lf 125357412712548) (lf 16040452263) (lf 16040452263)) (node (lf 1513271053890756686) (lf 130849266098184) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1957999) (lf 1153042459476590600) (lf 1957999) (lf 1957999))) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (node (lf 2023575) (lf 86871888494622) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 135800424005664) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 8191291194421656813580) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 138551552606332) (lf 1318945) (lf 1318945)) (node (lf 139100905971869) (lf 9371954882630858309662) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329681) (lf 1044949469739221043) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224522429) (lf 990873288056537108) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 936838887815807012) (lf 2617319431)) (node (lf 15637749927) (lf 954868683447631936) (lf 15637749927) (lf 15637749927)) (node (lf 745551) (lf 1135043453861691504) (lf 745551) (lf 745551)) (node (lf 8121032805) (lf 999889283538255880) (lf 8121032805) (lf 8121032805))) (node (node (lf 46732801155093) (lf 3178821) (lf 1153049056546455620) (lf 46732801155093)) (node (lf 1581225) (lf 1135043454868357240) (lf 1581225) (lf 1581225)) (node (lf 134705007206549) (lf 999897532962947084) (lf 134705007206549) (lf 134705007206549)) (node (lf 1076488969238724782) (lf 8781289767206029213708) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 121506840682651) (lf 123158389325835) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526425) (lf 1026915283510263852) (lf 12953526425) (lf 12953526425)) (node (lf 1567320846489067610) (lf 103358119960618) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658034793) (lf 8781316789903305113614) (lf 8658034793) (lf 8658034793))) (node (node (lf 15100813471) (lf 878297596123529256) (lf 15100813471) (lf 15100813471)) (node (lf 12953575611) (lf 9297996777246626889772) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490641) (lf 846753699786227720) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358985951) (lf 738675005847797786) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 106507) (lf 3244315) (lf 108856349327402) (lf 106507)) (node (lf 33538124898341) (lf 963886881576763476) (lf 33538124898341) (lf 33538124898341)) (node (lf 1794243) (lf 98416222961672) (lf 1794243) (lf 1794243)) (node (lf 1925227) (lf 936852081955274760) (lf 1925227) (lf 1925227))) (node (node (lf 7822122132367603810436) (lf 3342673) (lf 8560289163674697580624) (lf 7822122132367603810436)) (node (lf 93091568007182266614972436) (lf 9150296712871999160344) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108003719927611542) (lf 891811142040076302) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13577380161132188991568) (lf 7674566187574735667212) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 8117288054694580748428) (lf 1026927927625547800) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1126004372998078618) (lf 1116994972639232058) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811278492) (lf 108859637678148) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599003) (lf 1062927584633110542) (lf 16980599003) (lf 16980599003))) (node (node (lf 1351717) (lf 878300894926897196) (lf 1351717) (lf 1351717)) (node (lf 12953575613) (lf 1008901981559586862) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 78069889089544) (lf 1876069) (lf 1876069)) (node (lf 70927023808625) (lf 8560181047596826542106) (lf 70927023808625) (lf 70927023808625)))))) (node (node (node (node (node (lf 286725) (lf 70927023611969) (lf 9445669799132769419290) (lf 286725)) (node (lf 88253503491431971867082756) (lf 1008913530458210348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248559293) (lf 8412553066105004310580) (lf 17248559293) (lf 17248559293)) (node (lf 59930162274341) (lf 1044913185854963720) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1171595) (lf 3211553) (lf 129749620391978) (lf 1171595)) (node (lf 59926403964941) (lf 116561319690324) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634058124478226382986) (lf 90163376324616) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040960235) (lf 1071960072789655560) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677910035) (lf 3244381) (lf 9445804952201567518828) (lf 1677910035)) (node (lf 103915996881045) (lf 7895981166252251250712) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120885333) (lf 1071934784022142990) (lf 8120885333) (lf 8120885333)) (node (lf 811059) (lf 6936714439023520940044) (lf 811059) (lf 811059))) (node (node (lf 18144022454287) (lf 1135014318682636312) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504365) (lf 105563586166848) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 135803645329476) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846250171) (lf 936826793187901454) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335431) (lf 141304358969569) (lf 891800691847757856) (lf 1335431)) (node (lf 8412526040113757855906) (lf 1026927929101942830) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 9371909865326282195008) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 738675003700232200) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81605370723245044522893318) (lf 3309867) (lf 1062952873400762428) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 123152819290123) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 135803645329416) (lf 14027448519) (lf 14027448519)) (node (lf 130307900350637) (lf 1153030364848504840) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 2214797333) (lf 3309935) (lf 2214797333) (lf 2214797333)) (node (lf 1515687) (lf 8412724187497681911832) (lf 1515687) (lf 1515687)) (node (lf 8120967193) (lf 135800021352474) (lf 8120967193) (lf 8120967193)) (node (lf 8389599349) (lf 990868890010025996) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031887) (lf 117660831678550) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399599773) (lf 138548935098480) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265145767599913156766) (lf 936857586157355078) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768237) (lf 8117288049742616723476) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 846766893926006820) (lf 4630618117)) (node (lf 1384489) (lf 1144021519816441908) (lf 1384489) (lf 1384489)) (node (lf 7047012361) (lf 1035951067114553440) (lf 7047012361) (lf 7047012361)) (node (lf 7047274597) (lf 990879885126008840) (lf 7047274597) (lf 7047274597))) (node (node (lf 1543675923) (lf 3391803) (lf 999920069864292420) (lf 1543675923)) (node (lf 131404458745999) (lf 1144039659006836836) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 806222408020246540) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574799) (lf 1062977062656868360) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 85232590957989897410068490) (lf 3219847) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3825639449) (lf 837761900137103400) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 1071944679626792992) (lf 16846151899) (lf 16846151899)) (node (lf 16443547829) (lf 8707854071681992327180) (lf 16443547829) (lf 16443547829))) (node (node (lf 1297071879269629976) (lf 954849991749959710) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 9298023808194401632412) (lf 9371954888128416448552) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510321697) (lf 1044957166320730163) (lf 6510321697) (lf 6510321697)) (node (lf 9445872513900345131228) (lf 1153002877057794068) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 79187223900077411688054791) (lf 3260687) (lf 1071946878650187812) (lf 79187223900077411688054791)) (node (lf 1044936279962468516) (lf 1008913531800387648) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876635) (lf 135799215906830) (lf 876635) (lf 876635)) (node (lf 7584161833) (lf 103358119886856) (lf 7584161833) (lf 7584161833))) (node (node (lf 10182981059645284720644) (lf 3342661) (lf 8560226107782356140102) (lf 10182981059645284720644)) (node (lf 417827) (lf 711654513232298008) (lf 417827) (lf 417827)) (node (lf 1098999269653364884) (lf 1112519959240359948) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946257) (lf 6051225687487578062860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 121506572230797) (lf 774702708119928856) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 837768497206870068) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 108863664209962) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284712) (lf 6936696425724523053070) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15100813469) (lf 963877533915988008) (lf 15100813469) (lf 15100813469)) (node (lf 12819325087) (lf 9150539918246993887276) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564942032) (lf 999876089398525960) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140203773386943) (lf 846761396904886298) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548871) (lf 70926889525345) (lf 8781650062872800903194) (lf 548871)) (node (lf 99517145063587) (lf 107213927350316) (lf 99517145063587) (lf 99517145063587)) (node (lf 17248559265) (lf 864790092018352180) (lf 17248559265) (lf 17248559265)) (node (lf 128108474425509) (lf 720657306387382280) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1206988890263601156) (lf 3227941) (lf 990906273405468714) (lf 1206988890263601156)) (node (lf 59927477723149) (lf 1144030866671910996) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906611405) (lf 12012830728) (lf 15906611405) (lf 15906611405)) (node (lf 16846282987) (lf 120952453627912) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893331) (lf 3162463) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 7822203197156533583896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272537) (lf 81367283351572) (lf 6510272537) (lf 6510272537)) (node (lf 2056437) (lf 9445471633052583362572) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121423) (lf 94568470110252) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311925) (lf 1008922875233304660) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424395685918) (lf 135804584968260) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889607261) (lf 1062927584633323534) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 1597579) (lf 141304224751809) (lf 1044923081460056096) (lf 1597579)) (node (lf 8412526040113757855876) (lf 1135014320159031342) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 963883583311200390) (lf 9371954901322555981888) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407277777095) (lf 936833390257324040) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13892837519) (lf 3440943) (lf 990900775847247940) (lf 13892837519)) (node (lf 61027123585067) (lf 1135030264486920288) (lf 61027123585067) (lf 61027123585067)) (node (lf 16040714439) (lf 122057803939848) (lf 16040714439) (lf 16040714439)) (node (lf 130307497500845) (lf 1062963868517138440) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715631349909) (lf 3482023) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466535) (lf 1143997876692451352) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 1044919782925033498) (lf 6376104027) (lf 6376104027)) (node (lf 8389566549) (lf 1071933684510654476) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365592719) (lf 126456924700774) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 6641602572536254922782) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338141) (lf 1044943972181000243) (lf 6510338141) (lf 6510338141)) (node (lf 139105067180221) (lf 738671707312914452) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10000375941) (lf 3424519) (lf 1062939679261016100) (lf 10000375941)) (node (lf 10920940896786378440740) (lf 1026922978950807610) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 860229) (lf 9298276029010826690656) (lf 860229) (lf 860229)) (node (lf 62129454243881) (lf 1071944679626637320) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403094675) (lf 3350935) (lf 1153042459476590660) (lf 10403094675)) (node (lf 1433773) (lf 1135033563021803622) (lf 1433773) (lf 1433773)) (node (lf 1744981) (lf 806234502648332300) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567638062) (lf 1153051255569743880) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8043492070650799079562) (lf 3539325) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120705081) (lf 1134999475544096808) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675162) (lf 98417297096740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974951) (lf 8781695091172493295628) (lf 974951) (lf 974951))) (node (node (lf 10625756967207516225560) (lf 1008913529518686238) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592315) (lf 1035920280788975656) (lf 4362592315) (lf 4362592315)) (node (lf 8657838161) (lf 1153049056546455603) (lf 8657838161) (lf 8657838161)) (node (lf 9335178535360133824700) (lf 8781587009179482718228) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 8707800041680603316260) (lf 13355901063)) (node (lf 32438747488291) (lf 105562445316160) (lf 32438747488291) (lf 32438747488291)) (node (lf 1794253) (lf 98415686025224) (lf 1794253) (lf 1794253)) (node (lf 136904835915945) (lf 120952453414920) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516339658901) (lf 3293515) (lf 8707908146763358076998) (lf 99516339658901)) (node (lf 1466531) (lf 954848893110747160) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 738668407637180430) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926084186217) (lf 8191048000041778364428) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 103914654638221) (lf 954870333587488792) (lf 103914654638221) (lf 103914654638221)) (node (lf 105016045559963) (lf 98966516400180) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218653) (lf 130849266098218) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315186360) (lf 6936714440123032567822) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15101075617) (lf 1035935127954047016) (lf 15101075617) (lf 15101075617)) (node (lf 17114325151) (lf 9371954890327439704108) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564843680) (lf 1152998479010824200) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445881518900173848766) (lf 999883785980379162) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926621089857) (lf 7674584212968361459744) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 1144021519279570988) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 1116991671688364084) (lf 581699) (lf 581699)) (node (lf 134705812644005) (lf 891794094777597960) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13758734477) (lf 3424553) (lf 1071978764487606314) (lf 13758734477)) (node (lf 12684992653) (lf 1035945575126450262) (lf 12684992653) (lf 12684992653)) (node (lf 5436465223) (lf 16576446472) (lf 5436465223) (lf 5436465223)) (node (lf 62129722662957) (lf 130849266237448) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429642899) (lf 3342687) (lf 14429642899) (lf 14429642899)) (node (lf 466995) (lf 7822284261949826400280) (lf 466995) (lf 466995)) (node (lf 794709) (lf 990873288056397844) (lf 794709) (lf 794709)) (node (lf 2023635) (lf 999876089398771724) (lf 2023635) (lf 2023635))) (node (node (lf 88521357615255) (lf 107214464581684) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658900736126696767532) (lf 1008923974744932438) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 140202833862871) (lf 135805256138820) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889361469) (lf 8191291195521168441358) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 7158066364012550996100) (lf 1157564759124410560) (lf 8117504229121800667168) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 954870335466537012) (lf 6912598055) (lf 6912598055)) (node (lf 581701) (lf 9298276011418640646208) (lf 581701) (lf 581701)) (node (lf 131407143297191) (lf 1062934181702746120) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1319055) (lf 3424565) (lf 1071965570347876420) (lf 1319055)) (node (lf 11142112669538808283150) (lf 1035953267949748324) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040714383) (lf 129749620252680) (lf 16040714383) (lf 16040714383)) (node (lf 1135037413930401964) (lf 1044956066809085960) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101165808427158) (lf 3252619) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023615) (lf 954849992890810398) (lf 2023615) (lf 2023615)) (node (lf 6376087635) (lf 87964353118240) (lf 6376087635) (lf 6376087635)) (node (lf 16980582645) (lf 8191246158425383026700) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104910) (lf 136349911965816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472861) (lf 8265006123018195828766) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338129) (lf 990906273405468723) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719037) (lf 846758098370002964) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1105927) (lf 3195149) (lf 8707709969688055742500) (lf 1105927)) (node (lf 10920940896786378424328) (lf 1116999922454822970) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 663561) (lf 9150621013826612281444) (lf 663561) (lf 663561)) (node (lf 66528037642341) (lf 891802890870751240) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 3473729) (lf 1153043558988234820) (lf 7748434236364146507923)) (node (lf 12953428137) (lf 138547794247792) (lf 12953428137) (lf 12953428137)) (node (lf 5704818709) (lf 135799081828364) (lf 5704818709) (lf 5704818709)) (node (lf 140203773452463) (lf 7674485122781442850828) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521223397525) (lf 3473791) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622761) (lf 864785696924631084) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 936838887815667748) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023655) (lf 666610814739972110) (lf 2023655) (lf 2023655))) (node (node (lf 10805829785) (lf 1116999920575774750) (lf 10805829785) (lf 10805829785)) (node (lf 4228341807) (lf 7084360466799689891884) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 720652908340805640) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457138711704186634747966) (lf 8781650059574266019860) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2751668233) (lf 3227927) (lf 103358656905258) (lf 2751668233)) (node (lf 90068884532266470469812234) (lf 1135012668542779456) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1794255) (lf 78073311641608) (lf 1794255) (lf 1794255)) (node (lf 128108541542568) (lf 140746078633992) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117110136348821) (lf 3244369) (lf 8560280156475442823248) (lf 117110136348821)) (node (lf 33538661720085) (lf 1144000077460652056) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 98415820701710) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577380161132323242088) (lf 720652909012058124) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 121508719730837) (lf 1008889885857701912) (lf 121508719730837) (lf 121508719730837)) (node (lf 1126004373065261234) (lf 864793393506025530) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344076) (lf 1071960072789655603) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833403) (lf 846754799298101262) (lf 8523833403) (lf 8523833403))) (node (node (lf 11208532131) (lf 1144021519011135528) (lf 11208532131) (lf 11208532131)) (node (lf 70922862534689) (lf 9372062976718496792620) (lf 70922862534689) (lf 70922862534689)) (node (lf 15504007331) (lf 738668406630367240) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841393) (lf 1153006175592677402) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1335429) (lf 116061638510497148122693696) (lf 936836688792338464) (lf 1335429)) (node (lf 125906229502117) (lf 954870335063883822) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9371954898024021098554) (lf 1728707) (lf 1728707)) (node (lf 1099005867797004452) (lf 1044916484389896200) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 9961448981879698046982) (lf 3162411) (lf 936852081955340348) (lf 9961448981879698046982)) (node (lf 130304812884133) (lf 1135024766928781398) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302181903) (lf 135802974158856) (lf 5302181903) (lf 5302181903)) (node (lf 13429734148749317144620) (lf 999907975236206600) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1253401) (lf 3178861) (lf 1253401) (lf 1253401)) (node (lf 417815) (lf 9298113859841822457880) (lf 417815) (lf 417815)) (node (lf 696345) (lf 1071938082557026324) (lf 696345) (lf 696345)) (node (lf 1859795) (lf 846753700323491852) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326799) (lf 107215269888064) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187741) (lf 1135030261869674592) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862815) (lf 130853897093188) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419772) (lf 693635711039127572) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 8191345248612301635616) (lf 2483101701)) (node (lf 15503515811) (lf 107214464221236) (lf 15503515811) (lf 15503515811)) (node (lf 7047094343) (lf 1144030862041284692) (lf 7047094343) (lf 7047094343)) (node (lf 9076870067985174806694) (lf 846764694902669320) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1712269) (lf 3408183) (lf 1044949469739221060) (lf 1712269)) (node (lf 12819226767) (lf 1117018061242564708) (lf 12819226767) (lf 12819226767)) (node (lf 15101206735) (lf 130853897093128) (lf 15101206735) (lf 15101206735)) (node (lf 69826572574827) (lf 1044957166320730120) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10404224882845061103626) (lf 3449251) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361316282518) (lf 1116979579476443166) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 891800691847618592) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 8560226075896518934540) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342749209) (lf 139651064234110) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905906333) (lf 1144001175227334686) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332689952801) (lf 1071971067906097203) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664527069) (lf 999880487445495828) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764803079) (lf 3326221) (lf 990882084149559332) (lf 4764803079)) (node (lf 12416524453) (lf 954870336271843392) (lf 12416524453) (lf 12416524453)) (node (lf 876623) (lf 1144050653250650224) (lf 876623) (lf 876623)) (node (lf 66527500738601) (lf 1044925280483049480) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10182836929063844724740) (lf 3195205) (lf 1071986461069115460) (lf 10182836929063844724740)) (node (lf 105564794618024) (lf 1135043458626453624) (lf 105564794618024) (lf 105564794618024)) (node (lf 134155184283858) (lf 1044933529236733964) (lf 134155184283858) (lf 134155184283858)) (node (lf 1144045712696787118) (lf 666609715228344332) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 86322065875085) (lf 125353654517827) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 1135001674567352364) (lf 16711688377) (lf 16711688377)) (node (lf 1567320846287716436) (lf 4563820586) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 113643749955258445950943288) (lf 5903651735997144842254) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805813401) (lf 878300894658461736) (lf 10805813401) (lf 10805813401)) (node (lf 12953575599) (lf 8265006130714777223212) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490593) (lf 76970377445384) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358887647) (lf 8707601877799440515098) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 122891) (lf 3277083) (lf 114354578554922) (lf 122891)) (node (lf 24741897609229) (lf 1008922877850550356) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925315) (lf 84665818103816) (lf 1925315) (lf 1925315)) (node (lf 7449976939) (lf 990895278289027080) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309074) (lf 3424599) (lf 8781650092559614853200) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 6641602569237720039448) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 936826793187762190) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974965) (lf 8191075021639542636556) (lf 974965) (lf 974965))) (node (node (lf 8117414157133615939724) (lf 83572212760600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548349) (lf 1135009371148746810) (lf 1548349) (lf 1548349)) (node (lf 9298154428528259072156) (lf 135802974158916) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980598971) (lf 846754799835119630) (lf 16980598971) (lf 16980598971))) (node (node (lf 29140078370853) (lf 878304193461829676) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575585) (lf 9371954891426951331886) (lf 12953575585) (lf 12953575585)) (node (lf 55531981545509) (lf 891790796242665480) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023808609) (lf 9445624763136495632410) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 548869) (lf 70926889590897) (lf 8191345245313766752282) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1026915282369413164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728417) (lf 837768494254080052) (lf 141300197728417) (lf 141300197728417)) (node (lf 64328208785445) (lf 1062927584632881160) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1269899) (lf 3244321) (lf 130849266237482) (lf 1269899)) (node (lf 33538124849165) (lf 1117009268907638868) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832771277) (lf 98417296834568) (lf 14832771277) (lf 14832771277)) (node (lf 15906726115) (lf 1153024867290284040) (lf 15906726115) (lf 15906726115))) (node (node (lf 2080579607) (lf 3277149) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460773) (lf 8264916047727113371672) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167513) (lf 1153019920428040206) (lf 5839167513) (lf 5839167513)) (node (lf 679987) (lf 738667309266403340) (lf 679987) (lf 679987))) (node (node (lf 52229017165851) (lf 86871888715806) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 1135012669683630144) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 120958292295748) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846119099) (lf 990869989521653774) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597575) (lf 141304358969537) (lf 936836688792551456) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1035935128356700206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6912925767) (lf 1008911877164236864) (lf 6912925767) (lf 6912925767)) (node (lf 108203214782563847118569510) (lf 84665214124040) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10671480967) (lf 3326251) (lf 1071960072789721148) (lf 10671480967)) (node (lf 25841409253391) (lf 123152819290179) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966989007) (lf 120952453488648) (lf 14966989007) (lf 14966989007)) (node (lf 139104127639725) (lf 990906273405468680) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677893641) (lf 3375473) (lf 1677893641) (lf 1677893641)) (node (lf 1515671) (lf 1008889886931681304) (lf 1515671) (lf 1515671)) (node (lf 991257) (lf 891797393312735258) (lf 991257) (lf 991257)) (node (lf 8121131109) (lf 999876089398984716) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076303) (lf 123158389817440) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021037) (lf 139648446742640) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161129118) (lf 936857582130823238) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768221) (lf 8781370836397368541204) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 90164517224484) (lf 2483200005)) (node (lf 22542605918217) (lf 878307492936286266) (lf 22542605918217) (lf 22542605918217)) (node (lf 663621) (lf 1117015860944175200) (lf 663621) (lf 663621)) (node (lf 57731273498665) (lf 999887084514967560) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812111379) (lf 3522875) (lf 1044956066809086020) (lf 1812111379)) (node (lf 1071961176664227982) (lf 1144039662764933220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 806225706555179020) (lf 14698602707) (lf 14698602707)) (node (lf 69826572574767) (lf 1071984262045827080) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 954855490448949288) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 1153019921635999776) (lf 14967070875) (lf 14967070875)) (node (lf 16443416757) (lf 8781641047976964751372) (lf 16443416757) (lf 16443416757))) (node (node (lf 1297089471455674392) (lf 954870333990141982) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 9298010295745849426076) (lf 8486529186987256873000) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010313297) (lf 1112519964743286878) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131196) (lf 7674737328758622568468) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134610055) (lf 3293455) (lf 8707755005684329529380) (lf 10134610055)) (node (lf 32438747504683) (lf 1026926277485690944) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175328519692063621130) (lf 135802974158899) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8121032745) (lf 4563746824) (lf 8121032745) (lf 8121032745))) (node (node (lf 99516071190675) (lf 3162443) (lf 8781587036667273412678) (lf 99516071190675)) (node (lf 417811) (lf 774704908015599640) (lf 417811) (lf 417811)) (node (lf 134155184283796) (lf 666610813599121422) (lf 134155184283796) (lf 134155184283796)) (node (lf 70926084202601) (lf 693631312992616460) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 121508719730843) (lf 864774700667502616) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064422427) (lf 864790094971142196) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103322218709) (lf 114354578415658) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445854497302812360888) (lf 720654010268516366) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454621) (lf 1008913530189774888) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 9150548925446248644652) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714698912) (lf 1044912086343319560) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445881521099734106334) (lf 891797393312874522) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 286739) (lf 70926889525313) (lf 9445732849527552720922) (lf 286739)) (node (lf 125905424130211) (lf 1116999921515298860) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933595545760) (lf 9298023803242437673012) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307497681061) (lf 738671705165299720) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 147337511018506) (lf 3309861) (lf 999913472794427434) (lf 147337511018506)) (node (lf 12684992677) (lf 1008923977362178134) (lf 12684992677) (lf 12684992677)) (node (lf 14832738445) (lf 103358119960584) (lf 14832738445) (lf 14832738445)) (node (lf 1941613) (lf 122052099473416) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 3211615) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759956) (lf 6862999526919656341528) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 991319) (lf 846758097833058324) (lf 991319) (lf 991319)) (node (lf 2007267) (lf 846753699786473484) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165839) (lf 94568469520428) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311917) (lf 1035944472997576788) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025195735) (lf 127550328700979) (lf 123710025195735) (lf 123710025195735)) (node (lf 68727732019293) (lf 1071934784022282254) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1335443) (lf 141304224555201) (lf 1062937480237973536) (lf 1335443)) (node (lf 1368103) (lf 1144021519413788718) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 1116998268758130752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 990876586591076360) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13892968591) (lf 3457327) (lf 999907975236206660) (lf 13892968591)) (node (lf 61026049810447) (lf 1144037459110920203) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893165199) (lf 127550328561672) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930598604) (lf 1071971067906097160) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 828750302635278484) (lf 3539313) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466519) (lf 774706007795662878) (lf 1466519) (lf 1466519)) (node (lf 6241869907) (lf 1071941381091909658) (lf 6241869907) (lf 6241869907)) (node (lf 8389566517) (lf 1152998479011282956) (lf 8389566517) (lf 8389566517))) (node (node (lf 7010483411371519295630) (lf 10470121584) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 6862963501421172195358) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690051153) (lf 1112516664597741638) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067049149) (lf 846758097832984596) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11074117765) (lf 3490055) (lf 1071946878649974820) (lf 11074117765)) (node (lf 10920940888539839889416) (lf 1026927929907249210) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 565257) (lf 9372063005305799114848) (lf 565257) (lf 565257)) (node (lf 8121032807) (lf 90162772344840) (lf 8121032807) (lf 8121032807))) (node (node (lf 14161191059) (lf 3375425) (lf 1044957166320730180) (lf 14161191059)) (node (lf 12953444521) (lf 1144040762276560998) (lf 12953444521) (lf 12953444521)) (node (lf 6241820741) (lf 98415686270988) (lf 6241820741) (lf 6241820741)) (node (lf 110621361578709332299202606) (lf 1153052355081388040) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 8043618172539944263818) (lf 3359103) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825541145) (lf 783720903631814700) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 135800692441124) (lf 1810525) (lf 1810525)) (node (lf 974935) (lf 9445777877827245113356) (lf 974935) (lf 974935))) (node (node (lf 1297089473536073752) (lf 1026907585788018718) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4362592303) (lf 9150620980841263448104) (lf 4362592303) (lf 4362592303)) (node (lf 6510223393) (lf 639588113840177160) (lf 6510223393) (lf 6510223393)) (node (lf 9445872510601273245884) (lf 8191345242015231868948) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 8781587017975575740452) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 107215269527616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1925325) (lf 135799081369608) (lf 1925325) (lf 1925325)) (node (lf 136904835899561) (lf 122052099260424) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108525703317) (lf 3342667) (lf 8781695123058330501190) (lf 117108525703317)) (node (lf 1466515) (lf 1008892088639291416) (lf 1466515) (lf 1466515)) (node (lf 103367511432038389123694614) (lf 78068748468238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129722695761) (lf 8559982881516640485388) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121508719763613) (lf 963853892469833752) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001528627387) (lf 1116991674104348724) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053717709) (lf 103366106054716) (lf 139103053717709) (lf 139103053717709)) (node (lf 2056315) (lf 738668408778031118) (lf 2056315) (lf 2056315))) (node (node (lf 1335331) (lf 107213658914856) (lf 1335331) (lf 1335331)) (node (lf 9371810785588751483038) (lf 1026915280557473836) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1153045214430625952) (lf 666610811518697480) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 9408965512754617893054) (lf 1044919782925172762) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 70926620958785) (lf 8707601881097975398432) (lf 1106053)) (node (lf 99517145063557) (lf 878300895061114926) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 864793390553235514) (lf 680003) (lf 680003)) (node (lf 134706081079461) (lf 936830091722391560) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7527046286980775231620) (lf 3457321) (lf 1071986461069115434) (lf 7527046286980775231620)) (node (lf 15906349229) (lf 117660831318102) (lf 15906349229) (lf 15906349229)) (node (lf 6376005711) (lf 108856349188104) (lf 6376005711) (lf 6376005711)) (node (lf 68727060930605) (lf 140746078846984) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671546503) (lf 3514795) (lf 10671546503) (lf 10671546503)) (node (lf 466983) (lf 8265006119719660945432) (lf 466983) (lf 466983)) (node (lf 8120967253) (lf 990890334245060628) (lf 8120967253) (lf 8120967253)) (node (lf 2056419) (lf 1044912086343565324) (lf 2056419) (lf 2056419))) (node (node (lf 105014166282395) (lf 102265051504698) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658900734477227950124) (lf 1026943870812586080) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 123710025162911) (lf 129754385449028) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366109) (lf 8560226076996030562318) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1089541) (lf 1157564759124213952) (lf 8191291205416773091360) (lf 1089541)) (node (lf 11745435815) (lf 1008913530995081268) (lf 11745435815) (lf 11745435815)) (node (lf 7047012421) (lf 9372062987713613070400) (lf 7047012421) (lf 7047012421)) (node (lf 9076870068535266394310) (lf 1071941381091704840) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14027071631) (lf 3473717) (lf 1153030364848504900) (lf 14027071631)) (node (lf 11142328850567594819598) (lf 1035953271707844708) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1712209) (lf 129754385448968) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 1062970465587003400) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101165808427156) (lf 3375481) (lf 101165808427156) (lf 101165808427156)) (node (lf 1368215) (lf 1008893188419354654) (lf 1368215) (lf 1368215)) (node (lf 8255168603) (lf 846764694902824992) (lf 8255168603) (lf 8255168603)) (node (lf 16712114405) (lf 8560181039900245147660) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843072142) (lf 136352529350776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103915996946589) (lf 864777997390446622) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838175) (lf 999913472794427443) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653533) (lf 891794094777991188) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1006706695) (lf 3244301) (lf 8781496945983028166692) (lf 1006706695)) (node (lf 11342766245) (lf 1135014320964337722) (lf 11342766245) (lf 11342766245)) (node (lf 7047094281) (lf 1117018059967430756) (lf 7047094281) (lf 7047094281)) (node (lf 7584161893) (lf 936838887815544840) (lf 7584161893) (lf 7584161893))) (node (node (lf 1220629) (lf 3522881) (lf 1062977062656868420) (lf 1220629)) (node (lf 1417385) (lf 138551552344176) (lf 1417385) (lf 1417385)) (node (lf 51132995510293) (lf 891811141905858572) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144045712696983758) (lf 8190993956846249820172) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88521223397517) (lf 3539327) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622745) (lf 954857689472204844) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861204) (lf 1044925280483172388) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023639) (lf 7674512145478718750734) (lf 2023639) (lf 2023639))) (node (node (lf 106113677910169) (lf 1144001176099864606) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341883) (lf 9297969755648862617644) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490653) (lf 738667307118723080) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 720660607338283034) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9740061028098481635332) (lf 3162395) (lf 1062952873400696874) (lf 9740061028098481635332)) (node (lf 90068884532267569981440010) (lf 1135014321366990912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925327) (lf 135799215603720) (lf 1925327) (lf 1925327)) (node (lf 136355080093864) (lf 103358656905224) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 117110136283269) (lf 3260753) (lf 8781641085360360095824) (lf 117110136283269)) (node (lf 93091568025198314593337380) (lf 7822131139562495524888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 78073312083982) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13577380161132323242064) (lf 6936696424625011425292) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 121508719730829) (lf 1008913529116033048) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224227824150620029082) (lf 1008908581582143546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265136760400524181660) (lf 108856349327411) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114833147) (lf 78069889318926) (lf 17114833147) (lf 17114833147))) (node (node (lf 15235063971) (lf 878297596391964716) (lf 15235063971) (lf 15235063971)) (node (lf 11806492703664705601592) (lf 6862999539014284247086) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772442787) (lf 78068144259080) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841377) (lf 7674737332057157451802) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1597573) (lf 141304359002361) (lf 1062937480237760544) (lf 1597573)) (node (lf 125905692565637) (lf 963877534318641198) (lf 125905692565637) (lf 125905692565637)) (node (lf 1859779) (lf 954868681635692608) (lf 1859779) (lf 1859779)) (node (lf 1099008066820260004) (lf 1062930883167813640) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9961593097067773902854) (lf 3195179) (lf 990895278289092668) (lf 9961593097067773902854)) (node (lf 130303739076749) (lf 1144031966183538774) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 114354578415624) (lf 7449862223) (lf 7449862223)) (node (lf 13429788193594314407980) (lf 1044943972181000200) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 18143619768341) (lf 3195245) (lf 18143619768341) (lf 18143619768341)) (node (lf 93696104730989123072213014) (lf 9371900836136794882072) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120868889) (lf 84665818234906) (lf 8120868889) (lf 8120868889)) (node (lf 1859763) (lf 8781496932788888633356) (lf 1859763) (lf 1859763))) (node (node (lf 122608365609119) (lf 116558702665812) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665325) (lf 1144037461124431968) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612375) (lf 130849870561348) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658288700) (lf 8191048004439824875540) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 9445723845626832846880) (lf 4630585349)) (node (lf 11745419399) (lf 1116991672963498036) (lf 11745419399) (lf 11745419399)) (node (lf 5436399625) (lf 9372081013107238862932) (lf 5436399625) (lf 5436399625)) (node (lf 1908841) (lf 87965493886984) (lf 1908841) (lf 1908841))) (node (node (lf 1712289) (lf 3424567) (lf 1062963868517138500) (lf 1712289)) (node (lf 16040583343) (lf 1117018065000661092) (lf 16040583343) (lf 16040583343)) (node (lf 15101206733) (lf 140746078707720) (lf 15101206733) (lf 15101206733)) (node (lf 62129856929839) (lf 1062971565098647560) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10404368998033136959498) (lf 3473785) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1515577) (lf 1144001177240715294) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 936836688792412192) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 8781587004781436207116) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528793625) (lf 774706001822973982) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084401006900703232156) (lf 9372080983420424912926) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329633) (lf 1112519963803762768) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664527037) (lf 1044916484390289428) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 999889283538518052) (lf 1543626759)) (node (lf 15637749925) (lf 963877535526600768) (lf 15637749925) (lf 15637749925)) (node (lf 647179) (lf 1144052852273938544) (lf 647179) (lf 647179)) (node (lf 7047258153) (lf 1062939679260966920) (lf 7047258153) (lf 7047258153))) (node (node (lf 10182981044251920580612) (lf 3227973) (lf 1153052355081388100) (lf 10182981044251920580612)) (node (lf 1466419) (lf 1144050654123114616) (lf 1466419) (lf 1466419)) (node (lf 120960574963860) (lf 1112516660705427468) (lf 120960574963860) (lf 120960574963860)) (node (lf 1144045712428351662) (lf 7674512144379207122956) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 103914386186389) (lf 85772108652568) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416524441) (lf 1144008873822109740) (lf 12416524441) (lf 12416524441)) (node (lf 1567320846489067604) (lf 12013043754) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 141303956283625) (lf 693632412504244238) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 106113677893785) (lf 878304193193394216) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 9298023798844391161900) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474257) (lf 891789696731021320) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358887615) (lf 84666959085594) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 221195) (lf 3293467) (lf 120952453627946) (lf 221195)) (node (lf 59926403964965) (lf 1026937272601968724) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925339) (lf 98416625664008) (lf 1925339) (lf 1925339)) (node (lf 7315742763) (lf 999902477677985800) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230218758660702340) (lf 3227993) (lf 9445732879214366670928) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 6862963498122637312024) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 936826795805245454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007733) (lf 8560009903114404757516) (lf 1007733) (lf 1007733))) (node (node (lf 8117414155484147122316) (lf 107212585173016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738222026805) (lf 1144016570403504186) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976408625308) (lf 114354578554931) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816747) (lf 8781496933888400261134) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528357437477) (lf 864785690951942188) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248559295) (lf 7084387492795500675124) (lf 17248559295) (lf 17248559295)) (node (lf 59930430971973) (lf 936826793187459080) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023808577) (lf 8191291202118238208026) (lf 70927023808577) (lf 70927023808577)))))))
set_option maxRecDepth 524288 in
private def p33978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48d62e28558a467061c918c5b9245f04a40e3522d824a00ec06f491f923e2514479486d928a21b2915c44f1d41457e087915ea453216444481cea44f049406f40e381c621be49a886e90ef21dc4a188da91fb24f447e5225889e3c821bac2eb06e9488e74c844f2155488643b8943110546fe29d91be91172334445521f8d1a1a2c391521d86020cf290dc03109091ed62ee87b4a4331f942d352178fba1b7290ac7350f99484e3be8374a423107c391520f8b7204a40e7520d8b5613028e5c5b10ab5247644e891c88bf117c22d91caa417133407f485d919a2172904c7d90db922264918888a40f251448144fb8eae13ea902c8a50ab5480e29d87dd0bae169a900c4471d1147fe04380cd0f9d47e601c91f8a3fb03342a3814ca3f700e404651f988ba479a8fbc7570ea616a28fac7570ea6168a8f9c46f08d247c631686daa3df478406391c690fb248c43e47b58fba169a3d4c7a90f6a1c8a8f6c46f08d218b436b51e7a3ce02328f5c799051a1a7c892808ea3d30bbc1768034a3cf449434f49219226248434f51e58c5a10ba2dad1e523ce16d42e09102a3cf479487c85ad21fd47962db85cd0b8643ca8f1c0290036124404b51e180f6010404551df80820244892869ca3bb244c49048bb86be04d23f5c11509f10dce3a983e711750c363a987ea84230bac1cf830f061a0dcc0288211019a00d28edc7710e961fd436387d481db0ba40768357061d44de0438adb85d644da496c92d14e22b6c4078ad0a3b307c489151bf8bb215ea477c8ef08cd464e42e88cd11f544de1f283728ed31d443b44851926a2142530c945123d272e3a891369387464c17c497386c644da4b3c96714c2272c4b94967938646fc4b349c38386270a086c02d005600640108479022204321b5c2e306d5475e043808513af0c9c19181ae93830f341e989c11172275a8eac37d07ed474e467894f92a2253a8e8d19307ed473e3a883610ecd473629c8193027d472e063813ea393470c04648dd928a23728e3c13f238b44a442951c390ba233447248b5927a22d28e0c0db05f1230e4a888c2a37f07044b149cb837a070c4e551bd810e0e8c8b951bb847218ea459c333025d211e42388b305f146e63058722a36f06d417c518d8ea20d848c651b58ea219bc3b3506d897241b28d8c751231944d638c87c895ab0fac36d4a8b863e44d444848b987ce46c2424c84911710be617082f894b71d4c3bb87e6935f2a2c3ff8a5a9337266c40a89ae94eb0ba41d783530e820c3a536c087010600a400c80fb01fe0eec0be492d925a202c4038a6c925b2b5440a8a74912f24b444b51b3810e02142ce81b0a363021c175878306f546be469893b927a24ea8d6c73d0f91270e0df89c286270ba4189519b810e0bac8cd51ab8eee1f1a8d4c2e906a60c3a0dad191127106c60d883330369469e0e391a590aa468e4a28884a3431c5c3e241b987da06e28cfc7410f91235e42488d6a33b17c430c519b87b60dca0dcc087010a04640dc491b925a246a8ccc7510e6e46541928766a32f1d4439d83590ecd46562f8863aa32723448c8c94b116522ee3c187ea9097212c45d831ea31f234c44ac93d1129463639a8766925724b4495518b8e8a0c428c4c75307d61fac3f6871b05760cf28c3c7770f8a0a5c3e451858446187a0dcc5a10371460e17587530f061c8a4fcc9f903fe07f451c49f9940e08044fc518185d20c32188c2e906210da61718368a2ff1ddc3f4517da2ee037a8bdcb090a2e2c0a8bcc1110265090e0fa8242a2ef2384438c92310e145d626184e28f9f15040a6430b85d20c2a3e5c7cf0e1a1f2a8b9c2eb0efa0de28b8c7570222130c27c516f8ea21cdc8a8516d85d60dca8b4c75122d145ae39f87cca29b0f3c1fc831f226a233a7acc751229918863aa823d0bea18e2270c70d0e32138230dc61b0e1e188209bc4cf09aa3d62098c137064e04c28b4c3610e721daa8b3cc2d189620546274c5b985e316c3fc8c5ca2cb1d0c30c516390520f843f55161826a067c19e515f86b6075c09a440b88160ffc19e48df926a237a3b6c35d0ed9457615b915b863e22b449e88be885f106c21744e78ea20d843b644df89be1c4427351598e1a1c6426e48af925a22ba8abc35f22ab044409a515385de044c88b515186c21daa086c10f021a16942408034a29f0d8c3b6514d86c61daa8a5c2410be218e28a4c7370ec909c60408270913b250c44e51478bfe1a728a2c353081d450e42c88a59246241a422c845114945062448033005612a43428484911f244c447513f8a861c8a89ec6850d65227e4a2889ea2770284893d127113d44e62a38484a247010c891808d80f6023289bc7350ed1028603e80a08aa7154c3504931929624c289ac951117544ce01980250c5a10ba898c121038d44be44e894310a544b603080a0a2370fb43bb911aa257214c42fc94310bd44a64a18876a24f251443051259242244c42d5123840e448642b888d926a223288fc6010d3915562aa872d0f3d44761e682e304ce0e041b4511b8ea6167441087eaa23312c436f51178eaa08e419e421b896a02c2107c20f043600d288ac35b03d204d2889c7530daa4446120863ca21f443c62c8659179d443e320864717a1443611c8638a2170d04170820307160bda884c11109f1096e131825b0679441e1a0837f07ed) (ReplayFast.packedGroup 6 0x1e7a990c18f013d4c7e1f28374a63b018424e81852637027c98cd12b01154c5e24687bd09b615f298ac6852273021c89c531387ca23b2976d2ed0e450a7e248829f009e025a988c68524dd4c3e8e19270a61b21c442c530b90de21ea977c73b25dd4c260a881db0af6065c476409183260242983c4a10326028a982c0f90e8e03ea981c5e10af54c06344925f8d0e1c8a3adc75b24bd4bfe07c80fb0e8e460297ec74506251d76063875ca5f7088c1138617061d4be63db86b4a5ef09f4942c68303e24a1297ad09d0e461a2424252eb810a12d4342861325d54bce45e890ea5e31a148ed52ef86b21da2976c0cf0995499e01782268207499c18740fd8206006c07e52eba2c24b9a974c5490e454b9e24686af24af1ef43d5909d24ae1c8a972c3e311d94b8e34282930d654b8626b80dea5bf1ec439152dd8f6e1aba49ac85b10a6211442f8934a5b720f496a52d98f161aba96bc89d25ab214c04652d3a2560232968c83b10721ddc3f752cf87ce1e0c3f751b98c2246e2966c5f10c714b2e883845d04e14b2640f87c8a58f128c1579106a58b11a423b86b2a5870234960d12f04e14afe446885701194af626184f8a57721f423352b98bf61aca95bc53302854ad62968558a52714b494952b391ca4ac642e808aa55f184c35952ad8e7e1f2294cd299254147b63ee91ec923b18140f886a1123a09c2955c7dd0b454a1e0258605250d4aa61528270a54f044c08b8034a54b217c04f52a390fa219404f52a1818e04fa94fc861013d4a760cb815106ea23b438c870d09c615f294dc0a5224e09c294cc87724e14a5e0f88270a52b18b421552938b5a156289cc4b122711ed623f87b4a523035401a528f90c20282946c35723014a2e3168674a2c307dc8b0528982aa47ba943c4cf08452306384824911814a161578270a50723144685281857a0dd293fc2a5016149f60fa8034a4f714cc0a052798082023293bc69f24eb11942ad52738a8e1ed2938c4d70845492e2698558a43301449385209a25214cc904813ea42744a429981432413004442752038a6647c60638142a3df03340a651e58072022a8edc4ad23e1473629c8090825b015c04f412b825604b419e51618c1a18a42fc510780ae02824acc4af00d602c24a8c5a712971e0c1f383749293064c3ae89458012027a4a1c06b11b124f602b885310be028249ac0a1001609c2499c10f22c1245e03f91ee812301040484913896a492a486c68d24111ed625887b48faf12c490c475d80fe4732137c08104dd09d604082748c4f1d343134277810209da139c08104e5108e209842289df1d3c27747498e921d723a5c74b0fad1f563a587d4828b01fc0a2413d80fe04f20a1c07f0285050603f8140827f01fc09f40a380fa028a17bc2e105ed0bee17082fa813b01f404e40a580fa029204fc07d013d23fe1e69106811701ec045408f80f6023a476c2eb2425236625691e4919b12c490148c791b2231a44dc8d911350c7e49e831e80cb24f403248cb919a232a453c8cd114d2206466888090e723344394869919a21a245ec945117900564a28014907f245c41f48eb92962522462c94b118922a64a888a891d3244c4ac48c992262322085c9350215210649a884091cf24d447f484f9286213a41ec943107922fe4a1890c8e1324cc384446791d6119a45ec8e908cd21d64768466909f239c233431f917e0c7a426c8bd063d042e43a810a80cb2134032483f909e019200ac83f0029210e42180149083210400a483d907a00528e3c087010a06c2896c49d00fa44b24b9c75112e546ee1ec91daa36b1d548dd47eb89921faa8bfc75322fd46661b091b4a32b19a48cc516f8eaa46528b1c75322c51f3e04387cea29f1d448a751498ea245223b6c7510ed945463a89150a2971d548a5414f810e053a0a5c08702950546043815082a7021c0a94431883610c2215c41b0855086e042821a8163021405847e78ea61f9a1bdc2eb06f50de617583788fdf1d4c3f747e98ea61fa20a6c0870299132e20e84ca812f020c04b476b8ea21daa3b3c7510ecd1d963a887648fdb1d4c3f640d585de0352187c2e9061d18ee3aa863aa2231d54888463d8eaa18f231bc7550c6d442e398910aa21b1d5488646398eaa18e2216c41b085917e620f85f883f30bb40fc5133895a44ca884c757221113de3ab84f689ff1d5c27f44f98eae13e227ec75709f927061e889c0924719bc8b7491192462442048c07b018e471c0485271867a04b418080f8a4df12b4242525f8fa6317284ec53f24bd39ee73d844f213949b615c8242924b244c49251df80f619fc14291dea4d71f4c366526985821b6a933c051044d499614582852089498e39e87c692631e642ad422d863e1c2449888bc844b098419e401d845a0074112526183420cf292fc53d0e45497690f86d6a42b211443f48c1863e236446051a3906e485441c4879928a21e2481d1a31205496e33c86770be218f292cc75f107521564a28854a4af10742425255a13e1e4485451fd810e47f2483c90712462382929c53b0aed49463c0830ca49f1e6434f524d89a6037a925c7df058a1b721bbc2eb07ca0dda924c5cb0ab5491e1758376a48b1c8c90f841f0909490e3b18838a483130c391523f825201da91ec04d02ba0334080523b9c5a0d9c7355239804a089a91bc5fb0d39)) (q (ReplayFast.packedGroup 6 0x12bc47c88f1124a22fc2c58587030613a40588431054a188c367548b8b5e522624b84baa90f126424b90d2a7af11b49eb54858f3219f48f3548389321b9425d521b810e152c1b8921aa90313042ca929490fb01fc33f828306ce119c43a887d108a050c007940aa8ff16cc2968930a70f14b445f885f0b664c840c78055270d51f622e828b0d3951ee4838556a8f3184c35854778ab651d6958890aa8e7151c27880d3099551c6244946f8bb61302a36d1c5011551ae12d833d08020b72a34c7b90d614ed629d85d72769519ea0c808ea65301b49945465834e054a741c44f1d05016e02d884a97c72fac28f8be2a8c7113c6f45461834a0dd2a2fc3df03660c9c207545da8ba3ab675684471d2551762278455217d49be20d926e95d30bd4574545b80d612bc2165295895a4a521adc35b081d516608884faa8af0ccc1918134897b10b425e84ab0bd9392e725844f205d486e90d8150a67b005c99e48b386b622cc20754558306086a98fc151263e0532a29caeb16ce036c5c05451832604b2a27c287011951363e187c10c31512e2b3873f0f8951262ce944787da1fb29d3c48f02ee025a92cc4fb274e13e25aacb5316a20dfc5aa4bd7851a2f5a5efc29327e12f6e27c843097b31ecc92c4bd785020a1c8264bd597aa2f7c5eb837f17b52f56a238bd9070e2f52a23c383071a2f4aa1cc455089e110c85540f181e250e2a22c44f088642c2a21c0450119510624d80a0a86b00fc01e8d4ca6ff4dfca1a8e8a929344a442f84a1129150fe305909ca87b015c0308ddea87718cc21854398e8e0c42621c7b30e8615e2591d43918862c842908b229887149c2918c42a8731424287851116514536118914ca86f126c051543588a21114855537f889210f422b8e88929b1cac9bf4849909225324a3c8c3128d2f3e32586610cca2f3aa19c7550ea61b5aa18c06d085d50be02880f8a85b11ec240832f00e247a2065c05101fa03ec17480caa85750aca1686650cae2f2aa16d42b17a2197c62b542b8cc2199c32d8bc8a85318a484e542789521302a12c4d32835508e33e8499109d4a9602b92a510a5508649a808e8b1b060c274858ca7174e2c42c541f8a46037aa0ec533027d506e8f09419a2861562a0bc5330ab515fe2968497117915e62bc846d0afd50562d581c6a81b215442f940d011548169028466a8271f4c2c552a18a664a82a08c4d325251576483855ca81f464c25d529da53a0532a06c001013d502e33f8274a813011404553278242031c06f886b10be44a49935407802e008c2a0816502a21f3c04b857b07ca0e9c47654058fda1f9c19186b98e1a1da2358c6b108de1ae2a01c2410c71458e3bb859522c550062a3814ea7ff16548b18719221108ee01a91e904760cf23bdd18f07f11de63bc877b09094ff61b18134a7f7075405581b6a7f30f643ea53f78eee20843e241e783ce0eb420753f5a0521e4481740ed877603b29f9c74101d90dde0a38376a7e31a1435a53ef8eee0c329f6c4890981472e29691caa7d701f40c98539273e027a9f4c53b096212129f3c04327cb0a2c04653e38002022a9f0c4b50db544663ee9118a7bf0a4404b53dd8fa6312a9edc67b0f161ad29ecc897116d4dde9bb91eea7af11fc35953d588fe15da955c5d725554f4e0268173012d4f460ae91eea79f0d949e6c54102a14aae25892aaa79721549e4c285011d4f1e23388a50aad4f160aa819923dd497e35c86b30ef2497a9e1c28b20ed4f064208856a6e34a4c2969370a77f1edc2f0857b277b11fc35753bba2564b1a9dcc86911f5005606380149f5f061404f4fab9f5e09f47d551d984fa47629dbc24b04fa448a9dac7b70ae94ece4768152a76307c410353afa326022a9d6c0390d3a4eae892808ca75314cc45e53a7895610ba9d2c85f271d4e8e2a381b6a7431a1436e539f90d223ba8fec1a723f94e7623a80ad23dd4e263a293888197032c19e539b81620a94139534f854a4d3a9c6c84f27194e6601a80eb04554e5e2f88722a72b012c3028422a72714cc91a53918cfe213a9c7c061093a027a9c6c90124694e2e4529234a71308748c04415825210529c3c58909d210b29c2c67f04e14e0e0a8931302994e063c885cb0abd4dfe1a38748a6fb15ec2bb873f0ef21c8a9bdc0c726894de63c183e70fd14dde1f28150a6eb23ac3ce41c983060fc40e45373855e4a6a9b8c8a508cd4dbe95a932110d2242a9b6c18301454c9e02b9326a53f0614096441580ae4cca00ac07f082a01840c28015253d4dae03b82f1048a088a91ac4cf24694da611e85f503f14d9e08c84fca6cb21548f05363893e213a9b0c87312154d7e2108a68a6bb1364980535b8a0e071a9acc1ab035a0cf295ac5b325694d5e0b09355819a05429a9c48502a21e141ba53518a7615d29a7c18301614d36067934b89e2132a9a4c0c3001e0404178820aa68f084c01a48c786d6231c3845345830e14e409f53438d0609c2033c06700d20cf29a0c1a524c14cfe2998185027e48840e352a38a660614951813ea67b0094114533b909622441295139a43e44e299cc67f050a09d4897808ea44f134c9135337a24e028a99ac5150a3a071a988c41b26214cce0c785b926634c84997c1c7265b2224432532b89aa489a994c06f06794c862509320a64f061422f809ea64b031c06f53238dc6) (ReplayFast.packedGroup 6 0x281c8a881eb23ae03244e789a9021a06e44fc89e922ae04c454880ef0a0629fa0dcc08701060214768410d810e021408681b9050a3f740c28f728373021c0428f6b030a3f62086c087010a0a2c13e8f7b030a3f8a07acaa101ea04340ee89a8821b0d2c55040f580f201648a880c90382070c4e791d712f10326503951329c101e602c8a0707020f348a887f1010e021403c80c913d20d241fb88cf11a2253c475833f154203d44e783b9238e1604a788ac503720fb454881af0a1a04344bc43b983aa0d2e291897881eb2a841a589a903ba03d44bc94df0a4a2af21a5caa103820e0477b89a901eb2a841c083f10fe20eec56087730aaa29fc3a380f506220d6441d433f87021fc4043808313520794a778ac10ee62ae434b90190a9e1e740bd84d101ea29fa078c1db2366471c9f28ac4819301e402c83f106ca032455080f112f2149c28e8511157a29fc548873b1056537c2619175078a05d426e40f181922a841aa80f103d629fc8ab8503152103261aa85150a4629fc078897880f3016400c802b044e01e45038381079a1fc455c83f7119e230c4a780c91542097c8b440c985a2288c9fc911d158a1dcc4108ac080f30d341a58abd12f21cec12f8f5880b32ae48a8808307f245342c188d3112a016415181fb2a0a0b5c16689e914460d241189521049a2af431f94ea80b345441fc914d0b06233c46183cd11a622d449d889507722b043b9836906d6234447583f105c60d943f8808701060b5c16689e914460d24118826d2a462af44128aa10aaa29fc39c80590c7e538c51c83c30e5e0be43ce879f2a4e035c377854f02f602fc651833e80b3225445a827912ba01e41268253007a549c37e872f063e016410580c9111e210aa93c08701061e7c2a789a9076e28e417c80d702f607740938978aa471c94331874887731fc440f8abd069a54841dc8a39129a198c16b89e8aa43020c15181fb05ae0b344f48a230cc64fce118824ca29b0df41c1837f158228e44d48821103e4fcc550914d1579160e1e687f12a490fe6562858312ae235c1fc89a9079a1fc4a918aa12a422b041c1952585ae0fdc1a489e8aa430ef42b69520aa470fc48a880830b5620dc1de82a32a4254142b993f314fe14644bc43f98fe22b141f889a903ca2a8441b83bd07f145463f8848308e21abc3dc87b722a22af4a8b881f1056299c5628aa12a420fe44d44583a7f20b3451143f98376021c8b98a4d0eea0f340ee81d112f2273c1a585830e96255c46b83f8a2a3120c23886af0f721edca9089a903ca07748a85521810e020c0be89a8a2a32a848a6c52512f10cfe171836514ce06ec3b594e322a23d6419f83c313d225e40e8914d020e273aa8fc08722da0de4191870d0ed5547639582f6aa370d4ca8cc7412301545e416835d139554561bf8a390e82537c55e837f147226a418993f301ea54464bc851f14fd475e8eb93c2a9c3020c015801904563bcc0158019140e08aca8853c3821e04d2822ca39010600ac00c8a070456099c1c2904527863c3a811cac10d2e0e2483b50198d2e203c3d04ef781063bdc811828520313d96526837d1472021c0418ac107861cbc3b994e09ebb3d8c7b283671eb93b9608781ae9da33b440c28ee4aa27544c145901f84fa407aa89c0831dea3c0613f8f00aa23405c808c285202145a62908515157a45a453f53f98d8e200c3ba93f8a99f021ca67550f8ee60daa1f5c3eb0fd954361f1837aaa170f8c36e5509a5de139c11455078e6a461aa82c02b003208ac16b82288c4f1934313550389364a9695291e4aa03021c1d39172a9ff233c4a787d4a9fb2274894827304de11940078142a9f7255c46b83f6a7cb1604a78533789464cdc94251c3808a4f948e19394a9f30234890d121041553de02b92daa9eb14cc09f91c5011d53ce2fd84cd08451eee3dd857aa9e31dd43a554ef810e020c1dd856d02f953b61aa874504320c42a75c73b29c55366a6c813ea9d30f7c20752cb90a6217c42d88452595259e0dd91c712cd1dee1a4877b0499539e1ac830ea9cb03d42b984e122d5538e1ac876aa9c305ec2a7879ea9bf0d6439d9180a9bb120c23894db85261ad24cdc99b1369536622d809ea7774eec8f254d78e8e03d48d454d58f721ad2a69c91f0d3d53464a78890a99f0f8c8b654cd830a261aa65c7c30d695326142808ca98f106c20e9458a98b207c4e554c38fc2067c2d3549fa93e1622a60c869122952fe2698fc0a97b05dca5754ab82ca025a3e0d4ab217d016e3e0872280b3016402d54bb8af615dc24287c10f5e136490854b985fa098411154b78c6a0cf2a28c4a128a152be02794aea96b1c8c90f841f27d152ce2e484baa96306940669352a95f0a6c04b54ad87e20f22423c7a70e451cc64268731108d1b3e09281c68d9701ac47c86cf124a119436554ab887642caa54c07f06ce1a0c90954a788fa00d2a52c05f0312027aa51d0851e560a048525239802e48e2366c867124a1b32a50c0250c4210baa4fc91510d2027aa4ec533030a0502a4cc27d210921fe1e7915c88c7116486b446188c20044231949906ce21fca4dc84504e952661b38142a92f06140e58885110621e442f80a3013a116c004813e832b03440ca814ca92b0c14111549382be47f2203c169080e0f22a48d143011d523e30b860f0e455236a0791e08d9f))) (q (q (ReplayFast.packedGroup 6 0x342e17182e50d6644f433d8cb5144531e608781b68137104c03e82e705c60b94670940900ae216c4298845225204f40a1809b08ca09dc64540e398f2135402282e705c2038ca044c799a1631e2686c7c3140d342e022841300fa0b9c1728057107a214c8fd8d0f1a1609f46864d0f8826011403e82e705ca015c41e885323f6210443189531a2a343c68d82851a19343e2468f6514462f7c68687c30502343a7b2d2c71a193d6629685889ea7060c0a94f51a716502278dc853117e162a786c6c70b1532d6157827692a7254c65a8447193d32d67868a23008a104c03e82e705ca015c225884110c64b1c6b3495380fa113c7a88d9b18fa2b0463c84a5099e104c17182e519c2502402a8859085a22944a98cab0a4632042e2855f1e364fb465a933919153d4621a8c969e37151c2cb85db23de32fc0af8795191d3c3621a844d082601f42278c97195e236477bc05519c13b463a286189b3750248e282e705c64ada670c2e705ca01149e0940895ab2b5436b4a239b36104c5118ce1008a01f417382e52812214c41e805719753a1e2f8866b2219330e14392bf15212b1629d85d90aed2b0602282e705c2478426b80e2957b0144a4a4ab9808a4c3c8f04ab58b8e12ea550cd5904fa35b2548c2e505c2010c10540e381c6215a443c86f110d288e51180bd1b7929fe2e4855894cf048406e4a4d82c247fa51cc5df0981288e2238d9a940f15040b3857c93f306642a38159029927a6004888510da037a4e7c4d527290ee61dc8e8693830d8c3b449a9a966464c04749798b9e1b3a4aec1110859255e25584848aa74e542a988bc92a7133c94948b98ac6121244bc0f524391e7e02b93208dfb4bbc33c46f58a5a156a36fc1f10c064eda36cc4850b071074908455582424c92103c0770016081a291c547278911e6250938687f3063c25085b30a5a527a1dcc44f21510e9e250809e8743013404b435b8baa13021a5c4c309ed0cfe296936283af063c99841d183ae0d6a0dcc3a725c906d636f84770db10436a8e81b51299041e248809681eb106c037927c81e31fb41b983e1078903b63b9879e80f344bc9c24059890611c4041802b003211e402c8079140e03b455e80f513d20b6c1688a6715721acc5118815020e099c0868a4d01e222e41158ac50dba46f43638ac10d2e4412083c0ed157a03d44f482db14ce2ae440a8471090601e43598a0700b2020c01580191e3642641468697051641e456080f104560eec4d440f580f2281c02c848308e2020c07a81070d66043478d828b2131043613e827f1ea5041e07a8079003200ac1228227140e016424184710d6603c207ac079090611c43598ab901da2af402c8815100e204c3fd8a6715822a8456291630eee2a44a25850514fd03b603c8a0700b2120c238802b00324bbc1158ab90d6603b456095170e6a272c533836113d227e4078880310322b1455088b90eee4fdc3e3856d077d03c6041907320a20a1478640ed88e2120c03c86b31572281c02c84790d2e03b407889e905b60b443368a6714462ad436d880f0d864412078c0ed0c7e01e45038ab90d2e01649778a390e5e0e4423884830d6600ac00c822b068627e417b9073116e203c44b8a67049a0b4c1188a2281db01e45038ab90d2e11c424186b30056006402c92ef0456139c3b689e914ce27e4407907280f3016416c8a6700f22b04a808a4d01e20df41bf9515147226a414992ef0e8203b4a729511157903c616c8a67059a288c1e782d713d20d2455c805901e2041c55e8663102a0fdc07a88d30d1e2254a90410781e201e456082d914ce0b5c4f4834915720b345118059010600ac00c873525de1d94114863f05461a3c07a880310322b1455091870ada26a207ac3cf010a0fdc83c8f8111aa0abc49586f481e301e456083bd1351032603a825280f30b6453382cd14460f3c16b89e904620d2455c8059090611c4041878b101e1abc03c83f711a6233c46888b51276253c475952323762af456292ef117228e4a828a4d05c21cbc151877305f20f0c06b8f6503ba07444bc89cf020e0c7ca938cc280f3120c238878b0d5e0b6453382d713d20d2455c82cd144601641be8383071a293451c88b925de2b1455e91bb29a2548202cc0830fe2454402c8a4d11722b1403c950115820b5c16c82cd13d2299c5118ab9106a0d2411883d32376254c4ab889511ae54941be82a32a3e07ec31f824c80f3016452680792336299c50394cf1446021c8b98ac1071e44dc4e088b9158a1fc40648a3906820fdc55c88cf129e46ea064c059149a021c03c83790e1a45b4191919b140e00ac00c80c9044e460203cc07900b229341d089a88193016452691bd158222e456291510906020c23c82d115721b7441a8a230d2e1ceca7186c7212e3d4412f827d20e101e602c8a4d11722b142028a6707a60df43f88a3906820fdc467894f00f20b4455c8a2323762b041d489a880f3299c45c8ac507a61fc451c834107ee234c45a808713d227e417b872f15821df41bd83e305b9016602c8a67080a454402c8a6700f20b64503802b00320b6c16982271572288ca8d8267204501e602c8a6705b201645339151080a41141698a2280b3454402c807901ea04344bc80c903ca26a2064ca390682281c1c083cd0fe203240de89cf29f603c2086c0f50056006402c80790456) (ReplayFast.packedGroup 6 0x69c0d594b716fd082634284b501521b741f69137016a2a8416d823904ca0c9c1aa8209036613bc383c3c1028e0f22277c7b927dd082604d86bb06320c6c55080b901521a1489b8239111a0adc45688fd04ca0d540c184b50dba1c1c18e82e305c216040d385a104122dfc600842509dd2236132835505c60b841048bf6815302e455082e305ca0a9405782c10152319c65d8d1b0bf6452c7b98683257e09dc22488a11aae22346aa4d1b808a1ac43e187b90116216c42a884511e632ac2248499253252cc6e04cbb9976372c6b686df1ab1319e0228d1a96db318c634843f18cd2a8617382e5008a104c03d80b516da349c69b8d3519020a04046885b10a6211441e8d0f1fc62a82693cb6d01720b7c69386130d621e2c6a28d3c9a970d4ca744d3d85c60b84022921d0116216c42288c91a7a35d49398d6c9a8b184c358825f003a1d0416084b50d0a50cc97586dd05ba1ddc41187c89a4f2db40228d271a3735147ec808d24e2216c6ac8d1b1a91351617182e5008a35d46ad8d4b0d0609f47bd4d3d8896323c7f18c8a9a4f104c03d82c11b8a1a1489b862f0c5a12d416086dd28662db405c83ed03060b7c17182e1008a2dfc04581a70342216419e825b11120b741f8840b06ba0d4c0e583731812301c5e988131fb20ee25b6cb6d1a4e184c12f86b1197f00741d782dc954301746a2867b1a7a18b489b48f59b62017465d48e59a2a01142bd857d0b56133421188e511be217447a808d154232ac24c844b09761bac65f4d279a4e02e46de4d2796da104c03d84b50d0a44dca1986dd0c5a18bc6938dc59dee086a693c0b905be060c1f68b7f034251aa5bfc2e705c601140458853225204f469484331a4d2db61be80b90c7e0a9415e82c105a60b445b681fb0c261ac400e87b922fe0eec1d1824d862a0c6c18c82e316f22dfc5a28b75049a200c8c783f69b7b36f40228dc49b7b32ec2258dbc96db01145b68dc58116216c42284471955355613e8a90995735546b3827d1fb9329e2258c85997e32ac65386eb29152db617182e51ab235b413e927d28112dae2258cae96870b9c17180450116214c894813d268a060c05884b31b6e11246e2437785c21acc35884690efa35ac058837716d62db45a88b4316df19640ff8d568413091416d826506aa0d841d485fb04110ea617086b10f720ea45b5930f16de2d9c32a88151b9908261048d5508963212104c2e505c20114104888f10b6022a5b0cb7316da1b1c5b0530f87520e8c5b652e5891a1f0c0b791bea4d7127c935521385c60b940228d671cf636f4341921304ed48760228d671cf648746de52db8e7a187295fcdbb086e10bc6d152af90ce011473d921d1acd219e2198866887b10f46d852998dd21bac6e6527da25e09ba21ecdbd087a372a6d6c449086636b2939c281072d49c6022808b10b6232417182e1050e330c1cb92658bf61e2c358521d9fc6484e14092d6a4230c1400e52099a86112469f512185ca0b840228ced04fa4484a0451ff851a52128f5c4a52901475e25093ea802b127400a51c780924a6248ec27f1239471603f9212a37b01fc90440f194b603c28ddc2af266d46ce2479406812314e4048519b891a4efa8ccc0492655464e03d91ea821b0d1c08646278466189a8b4c5dd2985458e403952288c3004c230516188b251128abc03b264d45461469264a29b0cb4a1641e786a6079a89bc2c127c144161f493faa1530a4c9575099809249c20e8c3df03a1425e1a3951ca0f3129ca385073895a50ea838c11127f941460cc9272a08b123c9e95019891e52f26dac3ad29ad35ae1d7951a9a1720ac4b94d058d1645823f5c7570fd532d639b91989447288c682495388ee1ad204dc09b052e026c4a9807d05c60b946858d6b1b6a1f0c82293f10cf6288c68a8d5100ae32d46454db59b8211446534d6b8912123480c8db49a1701f468585fb0c26354402b8c8b1ad63212685c09b12a60114209807d05ce0b9435887c31ad2329c02b88411142342c244844b1b69411604d90238f86123414b86b4a03311246e04fdd85c60b947b2c68304e935ae0228c7d85ca0b8463e4d518826338268ac84510b6502263ec27d29f1219e6d684491b45040e24694ca81c7040c00e409b9aa2038c68a8d6b01c6219c246809b008a104c03e82e705ca3d94140808d10b6214c422883d1a1e3f8c02b867b144631f47ee8c969ecb11446454d6b808a104c03e82e705ca35ac7b28cae9fc71a0c6874fdd810e15049374fd985020a1c6a44f818d063dee046912f04e93dce6b584491acd35c669484491a593546071809b12a60114209807d05ce0b9468a8d7104f20a4c0468d511ee6216c4298845107a015c6538c7d19161234043854125ee4c445114d7181c6219c2468d711ee61bf6309825f003a1ac43db86fc9ee70114209807d05ce0b946a48c851ecb0a04a7b4d71808a104c03e82e705ca0a1c661808d0bf6216c4298845107a342c02b8c8a9aa30114209807d05ce0b9464b8d5100ae0a1c96d486792a60114209807d05ce0b946538057107a214c433808c9a430abc0c793369a371a0c4228d0e998701146614d15882601f40308ce09a1f0b8c172828104e9219e1408d6881c7356c4a98d73013634842a08087091a0b8c17284351ae24c4451184a30d060abc13b884510ce038c0b0936d23dd)) (q (ReplayFast.packedGroup 6 0xf1a089c2ef05d6054204dc113021e50ba039c5bd0ba6440a032c0650136093467e848900e60a4c6768cef052e33c413c82e305ca0b84022808d1986216c2fd8845119209d41cb867b25b1093604d824d00cb02e405a807304f20114046841300f60b941738853107a216c464884510ce0ddc2a7809b063a0c6c18c82e30d1e0c541378fdd056e22b445588eb00ca1c0c38082e305c234fc73d839707260fcc3cd4065889610cc03243159ace01cc13c8045011a216c44782931a922a4434782e105ca1c14380831b062a0c7404d841300f60b9c429883d08420114046885711be216c447844b08461124219883f1132246412982050c110dde05c80b500e609e404d831d05ce0c6c18c82e305ca0114209807b011a216c4298845107a24fc14b888d06ee22bc6cd8fe304de34a415b843308960194456493f90ce026c0398279008a023442d888d082601ec17282e710a620f402a88bf108a22bc47a84471a7e359c90e8db71a1e0b0425a868504361b7429685b308ba060c3e8858a91eb12cc0d388e5859a02c2457ce7b0896323a446c8c9108a09e4381831b06321c0417182e505c21a3c6b98d411ad20e5c1c98fe304de0fcc15b879b11d622aa433c29700e51b7e3a184e289df03340af8051060a040221ec54b25d10dde68f8d9b1ad10ce62de9488846f23cca454217810a29340b094b080e701cc04d821719e20ddc638833919fa122435985fb198633b4309823686ef026c022867b19de0a0496b8d0e832f065c07a921885bf12343e1857c842f026c0398c71042e08de2288d02842f01cc04d804519de085c2fd861318fa33b210bc09b00e60ce467e8489042e288c63282df05c24f5c35886b30f7e1f0c3dc93011a02366c5608ceb19ce034c0af815106da0e8c8bf8b61058e0c9411b8241139619ca19cc073013609362258c70842f01cc04d868519de085c24490a9227a17ec8904217813601cc638844b19f9083ea07808a841b007c019822284130bf400e412f819a054a057c745230102b61e0815906f502a603584af085d01ce55080b9016a482455080b9025e02a403980ad054a2564957843c815b484c2248b6a815301cc09780b915420b8c172807b041202a47b980ad020611dc33d8d511a2a015493f8276815b02e4022841300f6022c670885b10aa015442288f3015a256416e80b111ea10142598867115e13ba056c05505c60b9415280af229609dc217868311e902a6104837d00e604bc05481fb15420b8c358801d015a1eb43dc83bb07460ebc8cb82bd16f22dec5a287e90cc60932104c073015202e4550841300f60b4477b80ad12b2021416f80b1168611a423984771ae2083c35a80d30f5a2db4a4740ad882601ec6708055258a02c2039c183015601cc10680b901562a840538b430152097412b8d71034a06841bb407381562a8409780b9014e2d0c0568183015202d416f82090c2e183c6b881a5034e068410b82dd07e210042028377067207d455e8073091a059c84e87c3075317b42bd4073808a104c03d83a90116338442c8855111223cc2778073038913be6428c9e8753370c5608d1c86ef0b7c19e8c6318d6115c634421785be097412b8e8704ca0cf42188b6c841302ac05486b1197e1ac43dc87c301562a8409780b9014e2d0c05680a9016a097412b82db231a08241f6837684130b7c1048265042e10c4343863886ef06940d68d2f1a5234c469585eb0ba61f4c8b342178d6611ac35887b9231a1f0c04282df0112082413284310c42445c8a980350342085c02883a902f60efa132c75702320cf2104c18305be2dfc5b69260825f104c03d82c11b8a0b040548183025e0824106c2dd07e20b8c1708045082601ec0458ce110b621644648889038a01cc6478c8b05020e4a104c685096a0b0436e83ed014e44dc04282df05c60b8412e82db222e454c0d0810f22da082410c8a31041d082635892e3180211ac1068217006904be34284b505821b741f680a7286644dc05480b501722a84081820905ba1004202888d061a17ac38c870d0e2e1d9c0978337023210b431d412f85be0cf40fa8635157a13fc0978b2284131a1425a82c10dba0fb40538183286644dc05480b9010a0b7c12e911722a622340d084ef16fe1ac420d820e815302d455080a91a8634d464086df1a6502a605c8aa1015208244ac893e84132a841048cbb18ce02a405c80a71686099435885fb1ae2069c58782dd080a0ddc24681670a822392587caa10152082405c80a71686319c13286b11ae206840d380ad05b63a1c38387450c3a1c745ed893f9b5a327c457cdbb088a368a1bbc0450116216c42a884511e6329c6554265997601143e187b90116216c42a884511e632ac2248ca7034e34b2104c0a9082601ec6e282090d0a12d405486dd226e1aec550809b062a0c6c18c82e305c2029c1f6826505ba0ddc2f8861d0e1a1cf439b874506ea30245fb8c0718162f048b182b7115e24fa1bbc2e305c21ac41bb8d6b180a301c5e98b6f178109961f682e305c2104c03d82db047209941aa835f06c2300435885f10c3a1c3467083751812301c587866100e632ba600c3ed05c60b84476911b17fe2c3c0e18c02841302a4209807b1b8a1a1425a80a90dba50cc89b80b915420fb410482dd0802101444684ef061a1ac447ec70d0e2e1872446c18305be) (q (ReplayFast.packedGroup 6 0x137296cc2a5048a0b7296bc4a30a72064ca0952bfa5de1da439b8228a5770f8436e52af87ca06da939c7a7106d0aee15d92728d030bbc34051ef82be47ba94cc7550ea219da7c0c0451f0149fe17482ed044549f60c1938ea4e70afc19e5271830a484a936ca390ed219e2933c9cb0ed21ce42be5261949a2dac9898c0286b7129c1ad524980d6095c31a926ca2cb01441828dc1157a00bc0fb91650201490e147816716461f3a90ec1f1281548668d2808a8487102c921406980d2090a909c3672816003c09e521190564bba905c40505b9177605a85dca413153424251fd862a4b520cbc793032d08261478208a39317ec6e0504f85160a1482751c7889e463e21a8ea29b5b113c6d65155928631925e9c44717a531962238c64918b111c46245dd817e17728a9c44d089e3b22752c44f086a3a928a3c44d089e10d474f51378c5a4a54a1886d715aa13e438c830ca22f128442750e78f22065a2eec5dd088e439c2278eb0a2030a9449a50e7888e445c87391010bba0c6412f804518ca31ac316913311b219fc33a8677002e17ec9778223051e39ec3c993ab0d41448614782dca22f111c18c90e7088e113c72b860522021774022807b08263ac463288d91cd6005c02a867f03e2023442d885310ae4774447883d11be1a849ca8793099a2db473d8169269144262ca86d6a1cf111c5e98447089e19f488080451bfe3e04873510391c221c40725101817e0a1484e50e7888e39aa872c023085942762238c6a996332cc658833ca0874ca427a84309fc719f4371869a9fbb1d4c0da4fd98a5a155a7b9c3a302a1373617482eb077d356e7578d5b0dc6359a34fc6e30cfa359a0cbc6e30d3d06562a08195032d37061479210832f05ac02880870a824a2406681969acf1e4c8f34451888e1142696c7510ea620e22eec4470bba02fc18c493f8f1620ea2f1c28f127d17766e6844f088e3dcc6e0807b082602fc72b85e30bc2177475388db250d178e05f8e57008a47249ca80bf1cae3704757867d0bc63a9c3028045099a023442d91dd0d421e2c6b38b6c8bc701148e492868bbb178c2ee85e11d5e3aa46968ea69b8302fc6528ca118ca1f7e256862d1b8250c43ef825a9f4b19f4372869c9ee70a2c1428e4e9b9b02fc22784471b9a0a147354dcd889e02fc6e68447194a32847b98eaf0cfa01147358eaf1f03128c7bdc2af126b24d40464f73817e097c6e08c649def10f40a94ec3a2d213d419e4dcd888e37fa6e5c325058d37166de873d0cf1370e30a874100393706256862d11b219dca18806f0ec60cf43efc2bf0fbe06d26dec6790cee17c430f4dbb86ce53f496a4db7890e177ca134db180d610b26d6c4351d3936a63c892489b4b133c7d24da38a82059c2bd4bc1860a2f0251cc4871471300e0b08c029b37121c2ea93509aeb237c4e74d738a024d6a37ac5b30de935c61b394fc9523151c5484d6d82c247f26b4c67d0dc2451a5bdc15b16f5359e0b585789ab719fc7354437886e44026acd34112b1355ea3693449aab107c0fb80348d030ba407f4437886e439a29bc6810a6e213a6a8c54102a5352639e861e9a8b113c7164d438a66471a6a0c00b270934fe24f831a9a7b049c06f47d78bb214ec3eb46d58daa19ca69bc4e903063d6269ac5331a67135c2ac4d31860203f2697c081272134b633e833e9a57060c5264d298986442407c4d278e861372314c6290dad347e26a93248537091414d4d1d824a073a68dc3e10fd9225e02888969a2f113c6f047b38f4e1ecca5a4d158f0a0de2687c5390b150b961b382e49a071fac08080fb06ae455218ac0810629330e03f8cc29a0316bc7234cfd8fa62072678c62d08611a7e33e869e99df1f8c3c44ced891e05cc2be4ceb82ba4d52673c5970bd9338603f853925e61622661c5332845247633f891c997f1f742eb88389977000ca0e44ed8bae15e2085c0c32415018e0628063023e13b40854caf86ca09da655c279246d329e26d8722993b057c0a84c8f8cfe09fc94b4c8b8a6621f20d9c119036506b60d68c85858a256244bc08502c2293406681010342069444b4c819902329421c8da89903112c2198c9c915b12bc4564c7d807e048406392e098d7113c7354c698a661562633c41b086a3692632d439086a3a62481c1cf1206157a631c3050781302624794aa85370a6c55e422584b20892602c165180715042be42438c5e090a600d1dd0d4116260c385390b112fde2278e4297b701fc29c92bb26f523162278ea8909b23144264bd3889e3aba5e0c0cd02be50ba5bfc4d725692dee2a0814e863701fc18d412f8a8e04ba5bcc167029d11465bc843708a23a625bcd0e508723aaa5b7c44706312db626a8e16842f150410b4b6b8a824d5a5b0c5cb168b0fcc0e54b4384424d1a591c01b24cd2c3e089815101a64c02560c181025e05f2550d14301192a460d3821b12a7008c0a9493f860a05a448cc403079122be236847f0d6922b63aa875700d610c2455c4c309b9226602283671f012236299852d1c61219e2d785c71d8520fe26784d51a2d1e6e14b87058f861ac2381c5af0b8e410a380c1f12685182624692f4872711a44a943779ce20a04740431d892e0c6e29c884e8633113c2268eaa862b14b434193628413097410442e78a6614b47ff42e58a72061c0a042e18842157a126c2e905d6) (ReplayFast.packedGroup 6 0x477a909c2f1295935d634f83190d3e239622c90bc8d3f51b4911869f11ca385c6f08e8b1cae356e6ba91e091cb4e6c34f805300d623942278fb920b642e4090828b0262137c269946916062bb485d88f502f52396472844f1f72416c09091e10516214c42c9129111204c46ad8fe926f642ec03584af083602146d8842f09ea13c4318862b2521356e035816715ce23d416690bb12b22db60c19230968320dc5ec94d691cb00e420d808500d612bc73d808b10ae21bc2278fb920b60484a0380c3006a4da4217469f8cfa51b434f88e51c2e378474c8ca519423a2c020807b095e01ac2098db1085e18c48f0885310ae21bc46f8b411d4e0cfc84c8ea90bf613d4104951b024a347c7164b419c2e51b474c91e110ae21bc03584af1d1610bc3188db100823284652813116da049468f8e2d04be059c9218aed0c2a45d2472d39b11ca0a14635907c91cb4e6ca1c8039011a215c437885b108a477434f828f04be23942278fb92172048487390c324160a9483e9385001e4932472c039011a215c437844f1f72048403584af051e097c2178d5b02ce3fa406380df01ba0bc400e81310cd2146c584469f9cf61a7c4728e171bc23a2c7538041051a023426b879910b222942e2855e91cb50e473d88e524261a7c0c0825f1682547476f8f231e723bac950930b18f9547601c808d10a644a42278fb921724a847f44b41895e01ac0c180b1059a2d02909ce7b11ca1a7c0c092132737113c79152139cf600e40468859114a113c0358fb921720484a3f90bb11ea356a5a0cb4100ea356e0988ae68d3f39ec12f946d0d761a7c70b8de11d323a2c0208d5b051a0234758885710de237c5b68423024a347c2fd80e51c5a0bc400e82cd00d612bc2178631194232944ac93410ec619e42fd8b6d08451a7e73d869f11cb0a341418f1286070c0c30a801c8d3f39ec34f9439089e3c8c83e8fe9007247ec6dd885b10a60a94422912912b2060c909469f84be39ec33e9439115a12bc035842f0c62113c7918d8120fa00e48fd869f10b621648ee884511124e6c33c87630ebe23929cdcfb9024212bc6d8806b085e17ec30a86690d4204c48ba939b2176175c47a917b160d4e6e918920f03060e0c9cd551ba6820cf415e80b091cb0c3c9a088e5003954560c1837f0389544e8a1855eaa2309f4733543f8c2250faa82c0cd02f9540613d9296a9fb115c79454fb80a20a3c12f8305020200bc55e52eb84be4baaa7cc68906f5330e7468cc31c51477e37091dea9ef532473554f1834e02c28efd1df1cd54d8e9b188569ab70a346ad54ef908a4e12921c2092682490aa61c5c9291951b6a61946ca9d709ec6ec54c38866530a6d1c48d1b455396122920aa9c71edc35854e185a202c29b6c18726f614e49b654d78fb61c8a18ec5bd06392d7e3e98b5ea9a30d940a9495383e2323ca0582a506ca254c058439786ca0e5aa67c7eb0f9d532e729843f20b5530ea5e843f28d952f621d8e8aa96f174c37584baa93f09eca4f546d886a51b2a5ac1a7025d52c60668c9ca957082c1c393faa93f0d9c9fd53498f264d227f1c7911fc5525600782768e030a943808e66a9131e642af5485862a240437a54818e820c4aa38c435088638faa36c4431d151ade98086b68b1316249bd546b88764302a34d27927234e4442c431d8a72061c03d849f1aae022c008885310aa22fc18e88f30b161af419c544b84fa0232a22c043289d50b6a1690bc8b1316244408914a877174c25d542fa37a24029fec6ab0f114fe69fe93f91e0d4ff614593fca85b10ec858541393f608045045407808e0bd406e469f9cf61a7c86153fd84fe3c429fdc1f11ec94fe61429046a7d717b462553e58b9e520a9f0c5cf29194f4e9e982870502411a9e9d05304fa41d29e2c2f504154f0602180411f594efe17a94f8a76f485409e53ab886611248775391914a50429c5c435089a3cda96dc41f08d611f435a92db0d654db643c890f0b154d8e46f84229dc3133c77052ff821e4bfa383c3c90e0e05ea36cc7ab0f7a1a9c36c51358e2244d26d2c4d51b494d6e847827d20d508b62fe822ca52307e49484da38f86368a6bacd7510ad43b621a90eca093165c27c47afa25e1c0202dc7af00b5407e80f828b050a4122039c5c900e54d5e2e590f2a2a3503c0464bd7a2a22f5a0b4c169060a0efa71ece3d050238ea9aac74309ba1c7430e5351827a0504007846504e94d261f98394832b05ac0ca5055a74605427e8c3b701fd3eae26a8faa97af2f5c82a4fab899e3f427d4c25d04ae0cf24a2c185128a507211fc4890d5e342c33c423b847608fc19e4f6d9f560a041438fa89ed73db414082871ed53dd67ba8281050e393a9a3c2811ef14d0e16e8ebb864a3aea7b9c01d16464f5c7b9528d80520064080928d01f53aee19182c682ab03340aa815090cf219c75985bb1d75343e0c98d0ea5db123498b857d0f564bb222ec45b08ba050e0a1800f04e922660f88898a66f0a5c35887bf24bd4cc61b28f64a6570d940974aa1808a2a84993c79523954c4e0c38f60a61f0a5ca3452f588fe15f27c0c6831f01494e3ca855ea0ef17549295055a0aa09f483b506791da1ac280fd08b04fa419a80bd01f202d4bae3098dc0a5d31e943914f759ca209f47324f6d9eda09f47ba46b78f86123435b52e1a0d209f484647158e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd44018c20983f30ec60f87f9187930966188c61186e143c61251a18e7a468430f4ee19dc23c942698edc9dc313547704c6198be316c61acc5f18c130c661a8c5b18be30c261ac7fb10061fd461a4c61901e318262fc8150ffe317a618c7fb0fe630c262fc80b18bd4e46197872109f14d8e022936301194ace02292b308451b3e2dc86cea0c34e448f04e5d9cba41829b2d36510c14dbe2a081610aed4ac695a936f121600049584c9d8a963272981c7b7260554fe1f981ceaa7b22bc2bd553b814200040049226aa732b04a005537817251b24abc547010e106c4ab5535a24e09daa99c8fd0d5d251643c885f128954c62028836aa5f173425d53978a86151423f84b10fba4fc435986d70f624e5aa57c2a10f724fc272ec44f1cb94ed60b194ae8beb12349da423d847a17d431d552d830a4e3a93ac08f10b621648ee88a524ea1a8238ac35d0e6e20c43b4425185ee4f6412842fb868a036c17d470b8e161c525bacba717461ff45cc4b5596aa2dd45b2838116cd2dd61c5838516e94286a96952f1852200c6274e7f9cfe113c850552f9002206461b552d902a204c3fd8c2caa570144182822aaa531a1c2fc5527850a3e02a92c79123cd0da63ba83688b3316642c88484822b12343db93f081ab132408a80d4a7bf013c9ef43a780ae0e9a453c7390ed122062218e928287220445381429b0349cc6c055238d0a421aa90c3e107b61e22a8fc49b220d485e2589216aa3b0a4c12f86130039546e17682e900a208a2a7dc03f009231ea6b4c15b1ad153de342848d27d1246e6438c73197a4bdc64648b7923622da66dccc5030a336a3f7c7ef1065538624681750f8614ec2be4aeb95d606fc5c1540d91e6503447854d785d60bbc6a853c583e2011c9e25469a40e126c03e85c90a6652cc45e86910ab54e8e24d8185025a217c4788861240e015c03e85c90a664a8ca59855b00221a4445e424d82ea093266dc18305d60bbc6628cc9031e054c2a38cda82270cac19782eb05de052c9d18112a8470a047c053a5a74a214a93fc183025d47f616d927e9b170bac1778183030a063c69191fd1b1549369268caca7cb06140e3424d8f8609329f0c62d085a16840da5345889e31b292fd25f089610fc6bc5273888e1154649525f887632624e1c34106fe270c47f524d830647f62a38152970f2e1c1c38b74a24b059c6b44fa5826a03e26d8c2a1020d35a62a081129acf03ec1ab810099c30a048fe4cc3852e097c309947907760072655c48d24be1ef43584bd9851e1f0ca3c4b418c22182244bc25f0526184ca3c801d0cf21ef4a734007a8da001c34f485da24a3e9234fd43918ca3a22073c3250662103a003c00701ce183622a924c89db397418cc4491ca5001e34f80e7000e0c64205c4471bb90c6622a80e6800f102c22a84ed27ca23cc47888550632524c0458447000e330a276c45527ca23cc42a93e70632111c649860d1ca5102e22a840b27ca23cc42a93e711e201ec2768007008a508c7478e530a7232ac71444eda75e4f92205c45527ca23cc42a8319a812023c1468e7681cf51b4073922284bb222491840e78d3e039c6f0825d08163a2ca498e2d008a0c647538533246a242c42e94f686330c6403584af085e18ac6d884f1008a3284456867d02ea183402d8e5705161814046885b10ae477446f869d272a1b8c26684ed1d61102e754867d1d16225c753840b0631225e209807b067e211e4299408881712bc7458db109d2104c754849f0cfa16e467094d71c59097673d825d1d160a34650806b095e22b40228319011a36c4217885b10b213d4278862b0c62477445294691d62102c4238ea7099e1714a4448478bae2f64423839e84bb3aa4146807b0cfa1a3c7458413008a023442d885323ba359c19f8d691c5a3a9c44b8eaa84af01ac25788ad04ae09745a051719106071a6b3d1291a7e00449a24c9d819a0dc464e40e781ce4e6a306c175115a014412f8dc1051e0c14a7d860d157a1364017805b01f20f248af82d312b132ae5e084ef22e2516a5a0d35929c10e6e166895881cf01ac257841b0d3e19f4042839b089e42e409491e50b8a216c42c88451112071c0c1895929c20a94166907d050a4a5c9c2905b03de0144111803501ce03ac573439b8736239618c88e4918b0d9c83e439f907620dc3b187e106790e6e01c839b00d612bc456867d1b6210bc27a84f10c6218ac1cf844f02523604045885b23ba231473d817500b62bc445d8135222a0d5c83883c9195619e2462cd81051a359c8f390c30f16175c2058b408c7310043b4439f8dc6113c6c090c30816175c5ec87230fb649ca1cdc0390736022c429867d073e42ec9f08fe8873f19f446293e11a890e6e03584af08361aec04280cd02c229345b581a129ae36c421794a109f200d4388871d09b201448868639064a0ae409a80fd23020e7c1cd82dca9af1a3c44bca4d03422dac17581a5115a096c0b0806b095e36c421784f90c621c4426c951b112e36f4838835901f952b626684ee98c70a3c63153e1a2524f8469f5469851a065a9f0c41300224d147f44d67851a359a9eec5ed27b943fe3a28722a1f343e42d990fea5230fb44ac524d888e490e2298e90a3bf112470e4d7588ae3efa34fc69f0dca12646ba84471bba4f847094d7588aa1a7e34f8d751c2e37847458eab0bfe) (ReplayFast.packedGroup 6 0xcbc6658321026a0ba417780ff00a25024acb885711be154c2ea8c868aa7565c25284c1090e321a10fcccb0e3e1c4c34785530c3e087c2fd827906420cbc9a29363099a04d4227868109aa31ea648c44f1951154e2a987cd865a0cac190832f089e1134658455384f2565c2a9825f051e546c05c844f0f9a53ecacb871306560c8419782eb05de31b46418c8d192231cc0468f8110b6214c65e8845225212a4938926d18fe060482a47cd8d1e1c6c38983210e420cbc17582e90bba31b46678cd1198e04cc271812709aa2c44589838706ce2c746648d690f99154e2a98ccb8bba4d122a9c2792b2e1c7c389832d064202e416b855319ae011404688570cea237c31e84a924da321a2a9d5970e260c84252928b24da154c022808d10ae237c643c44f190e4a1c6544cc58cfa128c4774553882631b46668ccb19b23314671860519b601f433e84a3025a218453088dd0aa5566e22784351931335e636843919ad566612f801cab2f49cc2278ca0ab2b09f47c05593855e529e021827d126951960c193a4a3fb133c8e14dc990be4a7a68cc79124e933a667484151a31351e17582ef0a8e519269ec52d0b5e51da683c86f018e34f2660c2eb05d20a3c8fe83c0984b1c6c195830d184a341c6608d47082a3722947c8bd251d318638f832d05da0cbc177863b00e2529c36d4c399862318461c5591890e0d6aac7ccd3050a357a893c03923cd3d6697b9127258d24f649e91fa8b6716cc7ac558d90b22294925558ba24e5102ac4c64f157d4bd62e385cb204d2e8e2cf925096974bd45a5866517454bd6333866116912ea620e846b0af613925cecba917362e745cc4ba9a5ea2ea44068ba2a5eb204c97a55878a8e52c2ac2c46b0d6a187aac1d2550205560677384471dd555f63a2861ea2070f841864f458092426426b910290d7217c4354451979a11449bf4f0b9e8a3c943028f0aa02f0104abe5011a02e0a2c80854a78906529a780c48108f600d2779cf011de511c623884810af955fe318842eaafb478498680e4aaf355e4a94557b89221abaabcc46908da169aa16c3b91cfe16ec73d4dbb850236ea97ac80917492e764038b9c83eb07d41134c3b894619f461d525588de4bd2887c60d16de42f26a8c25b0cf131666f3844b1e79315e309867897a32f4492a8e8297a31e543c990c8973b2ea44098b9c979f0a041469084979b1144a1646538ca62f3c327866717992f2e5688ad31685194e5e78c590ca62f4232ec5fb0cba2f2a62ac1811aa205e2629cf1d05063c4232bc65718ae314c3308c5498af193c3258c568caf191432b865b18b1415682a814a8cbb197432a89ee979727c45698659157d2f1e5e3910f18ae2f2c62a5577851a1e6493a5575899e39da88ec3cf223934f601d84d31a7945c60c2894922e155ce89488830d9d3c360c7852d0936172443088f3121e028c78694b28d231a4437a45c38b861e44a0b49e9831e4ccc4f486ceaae3015c1fc5469808a4b4e9699320a5071d948a487350d5d48a691491e4813f126c0c292a3013e0044430885f11e251a288ed11d25060fda393c7270caa1d223bfc77f0fcd55be2098314aadb135ca0d556b89321ba4a59515b89121ad215ad15b05694f5623793d4aad315b41da87ca8e571cac4a69375a6ea24e2974d2e926021ec430886b0a5d31acc35a86110c164ba2ab3c03d00ed55963028601218d558e1b382e503e24854a0553738d064dcaab0d08306ce3fba2f9d0531fb60d9c82341f98be607e29b3c59726cd557e38e87170a99482638687170c3d17de01981f90e3a1c5c2fb9208a0171c7438784dc979719345e54bc9831e06148054bc7978e557c5e486431799557e32e865118a52f1e33186490caa2f1aaaec66d2369556e3608954aab31aec8885161a28e4584748411b8fd600d4214811b09f9555e36389558faa1be44958954874305c41d055558286242a9c3c4a1270d097612e8858aaa729345b5816101a24abaaa8c949108d25e60c18978aa9f17142698b18aa9b09fc942554b831e1b3aa94c4a7098152be39f9174a59b18aca944947858a086a1d0c49105420e821b5c7730f3a251c1b547a38e2e1c6427f83370c791e863d086ff0f4546de33492cc9e1f3c3c1c2839116f93c3e5b2838916e12ffe1c8838917fd2a66293851115313c1639591b71299317e1fb91af1299302e1c0838f0716302a62dcc3118b6317c6194bd79d062f5c782827f1e1d4ee6192833702690ce699093b906714c0e3028e5c98631f446184259891a4c0a034c25900d1018e0c580628e07172438141f78c1e07da9bbc0cd26ed0bee39982fa86d30f5c1b453c1892252ba181c26106054d362a1934c8faf01149e0419f833e1f5aaa4c7391155551e1499478a2c70d448b15105821e4412610c119184152ee0ba94baa6a7021c9a946cb893e1b2a9ccc05127314df623f937caa8b1dfc24250a58b8a519a741ce8321494f8e8d29408a49717049255387a70e0fe442993e2aa87128403e885f109e00349905541894606148de88530116000400192a2aa4b06144bc494591e625144784b418c162d020fbc1f70c6654a295ec6d715aa49427bdd159255930fe14586e30cfa549261ed199261a502261dc2851ef5034603680d1085a04643e74c23885650c495e4c218b2e4af260fcc1f1842308c4078c3e9843)) (q (ReplayFast.packedGroup 6 0x397433d86a303323c5c1b281f104ee0a944ac95371e6d155e4ab938a862b021c35686a5090a00c40a683a502a507267a482971db256cc2a380872b62397466f8cdd0bf607247799117094e31620e4d0991e2e07c4471884503320d940e482770d0656d20e4c2af2b6906662a3909911c2222443881991dfe04948cc85c51e8a030c178815303920f0205bc5fb1e5202dc2368f172132236c47088a509ae155c20983151e9a0a5c9f840b78bf6426447088a516fe3bfc45c8ed9016e316245cc5fb213214b404388db082622e421a867b1e6e3c5c18a8f4d2b6649ba2abc52d0f161ee42ab85b11e9d56d69f88f4cab67122462c419982b20664a0055ad8d0a12a436e52538b8e494a98fd5ad263d536e24494daab63184cad7cf29089e379aa6cc18529b156b617780d3291d56ae120916f0dad51ee26b947b21312fc63aa87510ca520b64168c8297d713547e448cf919e2fc45f687fb17d52fd62b1856d27052fc6400881317e9233e5f88bf30ffa2fa23a5c3310c762b5237fc80306820fdc46988cf116a253c17c86ff0e953f4607f8fd129bd56a630e82930c31569e3bb8735103e1f1aad2c573255946be8d783ce9a730bb40998d38a2f745ec28c852517c94f661ab822285ef1cbc0fe82f727b24fcaad1c3ad2351568641889c0ab3f203c1fb504982324122aced2f30b150f3e1e783f683ab043c0ea8134ab3732d435855978a7615eaac1d3290861019e03380b0aacb262c4ca82011355090636b82410db908f611e863b083e00d24a2c49b128a12ea99dc3cf04620d2499d553d8d0a1b5aa8dc5cb24a5491626c84db248953ee2dc8125187a00240eb54e7a192559482e53b1894e1294857530380964ec22ffc5ff2605535e3b9872a96a30e1c5a853db85023f82203c7b9060a0a742034cc18f86330235bc29d0d6d4e4646c9295002e340a660c1031982560a9c7c53f0af94d169a68722a2a3126c8a8519b988e31244058c268f7717843dd4259a336096290ec8452439466ea1f919aa67f3f9c2208feea5731d5c3aa842aa50f12949f6524f89121aca926c327064606da88bc6a30d52121280ec7c32b053f467e880faa0233bcc35a469d8cfe09fc34e4f05868e3c127ebc7a50f62160a77ac62514d53bce3d687bf0b05388e3a0830e9b7b01340ae8d4695b72b6c5a94db38b7e4b5a6b2c52d093e4f1a6a9c68509124a0a6a5c4d7082615644808905109e237c33d92b9213122f690388bd27b6156a6a3c299020d34262a3814c99f719f424d8285055e24d400280012b164e12674d21118ad338e0b08541149a4ddc0db4cdb8b160a943e886dc8b3f131c2cf854c99b30d241fb4cd7904e1fa2668c3b1081d333e8088ef31de9332e0678cca999b13c42184ccb80a205d418284d9020133264a48900998f4074223901a998311fc98b935c997b122489e463580de18d42174c238c5a308a65bc67f0506493a658c405106932b6342902299530a2c8fd4c998bf61e6a648ce23089e3f5a646c79928ed22e603e91168ad715ac45c4c87903e4fba641c35d0ecd31fe1ae8831114d31ee20794e907b6053a39dc72f071a0bda071c3590e76038ca6f4c6d8e722702612c3ad1a952c4e39d94e6956b1cec1ac831092371ce48ba483f898649623aec77f14b61ad2340c4990dd62ad22b8c27b27f5154e15081770f8654f21adc0fb01fe0c140be42ed826602fc6c0421f8f1651da099c1332b2e113c05e8c6c8267565c04482ed043e12242a9835b107e15c4340844f0e261c84271832f064204cc196832b05d63234641812512da2c4c576818102f60a5c6a3931516060b1c1338b0c8ae30bb42b88681889e31ea2b8d59701720bb41ad883f0aa6087c389872109c60cbc190813301120cac17582ef036e15c4648818102f62ae414b81530bf64f5a1adc5532b2e087c24482ed06560cbc612835b036e1a04a6b940910a644a42278c73195a1d7463f468198f633a46844553817e565a10fc21f0aa50bb610f82ed0aa7113c65b42ed8d02014400c80172b2e122417680b92b36129421693910b1e5024988885b108a113c48d42edab2e02e424484c1017e1294254855305da3262340d59706420cbc643827919521a0424487130e42133426e856926c615cc2fd86af08ee1302654d59706420cbc17482ef1951321eacb8321065e0ba41778c87195332a407c4c87ab2e0c841978c870d031a04654c0bf0269321eacb87130e4213742b4857307264fb2612c0b92b2d2e2e2b484dc8f9b1c4c390856709b91c7e063933e8aa710e46a98cfb1aca3d646d9421fab2e02f410f959a85db320c02282eb05de31cc98e806118fe5024429885f264249349c7421fa68a565c2a982ed2b2220fc02287cd043e0ba4a04885711be108c2fd9599190d0bb638987210aa6138c1978ccb064204d4acb84a50f9a087c347832b05d60bbc9c8945b085a06dc00b82ed107e15c40bd940902a62164236852b114a130422785ab0ab232a22b8d39115da14445c542ed865e0cac0db871306420bb41748487147213043b485710e3e0b6c1118dbc8e3f1c4c190876927221c6c6e687c7184915c638982eb05d20bbc62a856d19820f0416d8dbc8aa70cbc6658321026a565c25287130e420ba41778553272210b400b868101f213742b485710981154eacb87130e42154cac884dc8aa7) (ReplayFast.packedGroup 6 0x106ca198651059236440f095ab1abe4e2a0f0c65d00ba19441648d91083642c422290a308e611f4a19852508f611ac20f802d004e00c435992e725c61abc13c8299218e546472e878b1e5235aca22885b10a62164464885f114a3bbc8e582f5219e3efc0f0863b066223b478b83952ac223d40a9927d1f15078613c852508fa11cc56a86db0dae23b416581e11e2e204c539465d80ba19441648d91088a428c239847d28661494235841f08360c9431d86db24d21b5c1528f8b210619746af86b325c609e414c8e5d1e5207c4a2292cb1d21197623e846b0d6a0b2c79e465188fa11ac94142c988e611f4a19844508d6197431186db0dae252c328864d0c92190455f89f114aa0b2416793f1141e1994539465188e61974311844508fa1b5c4a586db286611ac5698a530c86194455d89ef05920b3c9f88a0d14de19966af83811add197602e841f0836448c95680b9088a017420f801f08e6106c32e82e905d60c84195832d05da35bc630863b081e0b3445c8a508cbb11cc23e9433083e106c76c91b50c76197412094350cca27c276cc47308fa50cc23586d71db24fc46af913ca86b1494403866313d6357c4f952ad883601742228d81255a11cc23e9433286a52f46af95aaa97b11ac20f847d08361acc76c91b5285550d6292847d08d64e2e8c386b4a55b107c20d912395a62b248da866713dd357e23e846b083e00b423992570eee46b2222c05d0a4a11f423984451b2a357ca198da09abf106c6be87550c4b18943738ac8888b017420d85c1192635e42228d9080bb149423e846b2152017481182970d661ad42fd878b255a170469c8c93286a35346c08d870b96357c05e81f119a609f48f2899110b6448ca3b83b5108a091423292a905b94ab623e846b052e1ad43a887531a9e1b64956935f8be62b6456987ff14dd4ab614b846b003e0ed404b8d6304fa33527a7c669059a1b6a0f0c47b003e00c43bb894b255a3c5c07f810114ca07847a7519f8eee17ca6b5c2790a4a2aec6b58a6f26be2b4c3ff8ad90eee252c8cf8f1714794d7ea6f8735147a160c3be8f169ad70b546b589ef040228f221fd05b0836416421f8e52a5eb4bd485c85d32051466623e847b06ba5484207518785b23cf679e8ad715a6202c537511b9fea2aac5568807155140464dd89b3100e26da7fec43b1d113fd67fa8ad710262b727fac80d10122b4a02ec05d08363d36a1c8f45a97a3a2278bc52506fe27f45298803102a2964a838a549ddf1e2c29289fb073228f44018815148a541c52049738eee17cc56c87ff15a51c4e51b88051489017623e846b2152149405e897300ba0ba4175832106561c4c38d82ed1a7235bc6a6840f07e6357c5238a33133a0d9c1c382f51a4629dc68881610f9125ce05e847d08d642a42398cd5192a353ca198da11ac63d6405c8cf88db3285450687fb141d017620d805d1e42110c6ee45f39e9a200c40a8ae080bb11f423590a90a4a107c20d8eef00ba252c2f986ab03721df447695ad0b060cc439a863d05ae19ca2f9c1d10be60b6453745f383a217cc3fa82d914f117ce0e882d914ed07460e88803101e2b8a0e8cad90ff22b5a02ec47d08d642a477785250be6294c02e86af15ae184416c8a6f0706202c73b8ad30cde27044f7807512fd01762f9847d08d642a400f8eef0a4a11ec016847300621e2c36c89b31e2e06ec02e8ac1030229bc6b581d11ef603fa02ec47b083606ec1f98ac120a639dc84d909f0306010c02e85cb28ee02e422d931b1ef917ce23e846b21523bbc292847b005a11cc78b81bb1e8a1b644b985f31032200c40a89b715562b847a7d11b158117ce355847d08d642a42928f4f230e1d042f9911b05b229cc4098a648be711ec0188153158226644ce85f305aa55927a7c525083e106c7a682cb05aa56b433980e70c793d3653c87fb14e525ce35581bb003e11f423590a90a4a107401894df0e6a461c7a6951709ba25cc4ce80ff03013d3640183f3148a2b1c829820105ae27d27a2c52508fa11ac23986af0c220b3416c82d71e7a19a44e086db1e8a0fcc4078e7713e63d2603a89849e8b27845358a1b12d21b0c03a8e949e7b3cf453b880714e53cf640a880f15b93cde40a8aaa9e2f02fc20d8e3f08864092777c52508fa11ac20e86b30d6a46e43bb93d3141a285440188010ff628045028715141d282e3268a0a99bf063c98d4c5986ce4d424f6c63f083e3bbc4f686590cc62adc66f8aca8a4b316420d8ea50a493bfe42a91fa9ddf107c324864d0c8227c466f89ea9db311f423986db15960b2433189ec99bf1cdcad44cdd847218f262cc41b1d4a42da5c3c74706252df65198387148d26269af8a5c92af15a407784de928b134c4b648e1931206f44b048db91b60e041c18a1091b728041c48a76917322e45008385146522e61c0837f13f51a9635289fd0722295a352c385070e2842351c5c91289170623e846b052e40422abd2ef01fd14962218e968a1729f45438315883a106c292850b12da516453d41c99fea10d47fe4199801e002c894885f29b1037e5c3837f071a2df205bd5b11e5217ec84c88e1114a02dc7778d3501be170479e40df9e52426447088a51a6a350c72e804b10e2135c06380df037e02fc77f40b79e5202dc7a481c9033256cc2ab41998a8e12cc0d383150bf6426447188452b62))) (q (q (ReplayFast.packedGroup 6 0x1b6693186728d4b149436c86a507c217549f74bcf84d604ec31d805d017a0ecc1da83af128a19444c849f7aa2e04ea135c13b00ba149423e84731b02256ca19826b0e6a160c3bb82d30db909ae09d852500ba256c239847d2866360420f841d04d60ed402d92f50bde269a135c52500ba256c4c5847308fa50cc6c0813b0c76103c193826b05961b743bb87c70e7a3542135c63b0a4a01744ad898b081e098c09d826b128a3712352ca051026283a135c3af228904ee02e852502760d4c135895b1316103c1d6901125de04ea135c13b25de04ec02e852505b227dc51083ad179d04ee31d805d0a4a314c09d826b0d4a0b644fb8a21817a2312352c3b113ee02f44a28651a7f21942135c13b18a618ec292826b0de21a941d889f720fa09fc82d894584be0832352c52504d61bc409d8e7b0f26290c56e87fb15c60b644a586a484d70b64292805d027618ec4fb9085128a09aa4c5c47d08e60f7495d49458066007c131840104463a0c13d906284d70174292895b210a04ec4fb847308fa314c16982c90dba099c1f0840f073a29544038a568277314c1f8805d0a4a0d7409d826b12b628844a290bf205e174c4c582a5057e0b042078f8d02ce525c7f8498b86ba18ec02e847d003e11cc20d86db0dba19b48ca83e113164e9c20749458a4a01744ad86f11289288623e847319a20b2c95d494588fa00cc00f8473083641f416982db0db6088c8ca905b1b2209fc4ec426b82760d743b488a70e1a1cdc6cd910300ba1494019801f017a0b6416d822313164fe450887f5142904ee09d8c5304d625141ae801f0062229c07f847d08f611ac2398031098202f42f482d3030205ec36e839d0b3a054a4a2c13b06ba0174292801f0062229c07f8a21205e43247e081251289288637190cb1f8640c43c88125130927361ae83e10d721fa2135c35d0a4a4bd42f7826a92b7256c37886e32181256e85f86eb21b909ae02e8525155a1fd455983e1081e33441ce8a0514961a5c842826705a6288209dc13106ba314c09d817528ae103a09dc35d278611ec629835d1b3a36841d88171073a0fc423584730276130431d811d07e2017429285ab2b421cdcacc826b1486284456193f9092b080c831426ba7ea09ac9fc84118d262822135cf2b24523a4a09dc11d00ba14942f792f50822106c5568a4b139a28144ad93f50d2e42cc85f90851fe21254135813b039e222c4774da188f63674292840f02fa0f8405e92f50bde2ab43fa8ab29b3b05740af8161081e53a41ed8ac098a71494629801f006204c40808c6d2021314e02e852508f611ac00f803101f22f3c4dd899512c220344d38c7f0afa268406d8fbb0f223f025e7d0110a49282e235801f05b2025a4fbca110cc7283c4038a0c8cbb28144f38a21146e0bdc55643738b3a0dca328cf2b2932418a31dc2d905b6198c02e8525083e106c1698bcf0de602e405f80bd118a27644fb863b0c6e282c328463b88fa107c239841b0cba1b6c31d840e8de71bcc37686f121791bce86b86f3217d2f3e20d8a0d118a02f422848c5a946314c1428bcf20e9198e02e8525118a198c1d883b5073a0eb416d82d3060e08346ce908520c636444ec89df04ce276a6cec6ed141a26b655d869915ad262e1068f2b210a418c6c8827d13b10c1e20f8033003e186c30c83070445198e462805d05b626cc4c5864d0cb2198c4d689ab136e1cdc8ce4d9581f2138a462c41b22c118ee192863a862f25a46bc80751d11095673d88c51fd1093e12a8317049d3646a0981fd03fe28ea6bcca770a4a107420d8f3d14de465440687f514d6299453c84270e76297a6b7c94b14a935ae4a58a309abf14145474ce18a1e297a630c3ed22fd2b2e1b089ca94a3141452e49ed94ba141452f47af883e106c53591b513c1197e32f8667157d1d2e20f841b156e46d44f5473b8b2a13da32acacb0caa2ada32ec47d083e11cc20d874a8c8f07b488d46458ea61ddc2c1462586821cea222c6452b11079e06d8fac83c3196c565405d80ba11140f0865d0836107c31b852508fa11ac01684730c4a079c35992e70d5e0a4c14c8a510f5e27b455d86430c8e2b4c8c689ee93db19044f68649231a2afa3d7c2790a4a189432e90a321b2420c72e8f291ad61b0c3d7944494a311f4235805d088a078432e81e70d660a6414982790d5e1494312802d08e6107c973841b0c6e10440138ac9156e294485190d9210639748638f290dd6010c85e8ce1288a26b4867885b017e21140be928511ea3e2a528c9ed0caa4634565465d8836107c31b852506420cac1768d391ade35e46c88d9d081e0fcc77a41e788fa11ac292805d03c2197435a92db0c4a111420e948f1abe079a312c41b083e18dc6be8d950c4a36820f3c05d0a4a197496d81e7117300cc00f91970be732d411141e788fa11ac292805d03c2197435a877d0836107c31b844508f600c436c88b90be631845288ae114b2204c3248ab3214643641c295610d8626f45228153145e0fa40f34a518ff6294452a82cf0cca28aa630cacb0ff62b3a528c7fb0d8227c432690d89173149402e81e10cba1b6423e846b0d6a1df420d841f0c6e2b4c5648ad914a61ffc537866505a628a2332c2670d92421a32ec41f2b521aac39b91868ca3436484182af1f150b265148a2b100e28b20f0c44500ba149423e846b08e6) (ReplayFast.packedGroup 6 0x201452c466d8cda05b400a80db0a4a1ebc2b48a8903a20da451047af8a4a1cee556881915ad19b60b685251022203c00a80db03a2196655483690ad215ce54b8503150910fe0b6801501b6038c02e8525087e3cf44588ac3101e2aea21fc41f0ada10fc6a48aa3102e2afa21fc8b11546206455d43178a062a4a0f3c51b151105b6071805d083e05b40f3861f11621d0c21f41e781c629a40b6801501b6038c02e8525083629bc0f38a771e7a1a4c8599063062e278410081ff1466262c500431781c6149433684e683cf107c20e856d14ca20044098a7914e61d4cad3805b02ee0ef46cb958f140105b618b80e302da29a453b805d0a4a106c5378f3d101a1fd43498a6514f242cc1b48a5f0ae64bbc0f345738066007ca844317802a036c071856d0ae6299428a8a5c82db005406d80e300ba14940b683170ada1cf43e38a650eee125653c880114dd0c5e071852508363cf465a873713820c5c4f0416d851e05b221fca5d076f146c539416d81b60054071805d083628040b68a7714de35e434b90b282db107ca2683bb1289005606d80e300ba1494019801f002a05b453b87cb07760ef41db822304561cf465a87c5233e29ba1dbc0e302da29dc02e87cb077a28041dd8a33234219445348203087d05b6071805d0a4a1cec0b6861b14d2539c3c890d714de190432c87ae82db149402e873b118612545e880e302da22c4534866d13c208040ff83b68cdb19b45378a6b101a1fd42138a6514f20da452f43b794020edc519473b8a4a1e2c0718f3d0a4a017424a8bd10f16038c537880d0fea299453c836914be4bbc0718033003e079c14788b90455079e019801f1af2109c114866d14d5005606d805d0a4a00545e881e7076e05b4147852500ba230c24a8811101e1e2c20f841b116207445548abb147a0da454b820113de202c8da873a9187418c3c8905c901719b439dc4271591125620d90b30f2242b21b4c41d08361cea0f3c525101e01740f3816d1162283455d880b0d32125451e41e78a4a1e2c07181e71e7a00cc00f88c283cf00cc00f816d196a2584115416d8a4a1e2c1b4401581b6038c02e85250066007c0f38a530f960eec1de801504561cf44b987c4802b01743e583bd0a4a00543288bce802b01743e583bd0a4a05b40b88163179e106c21f8c53216642148178ff11f8207c4023801501663e32629c27f203641fc7ef80bd0166399c83e93a31eed10fe05e843e979f283c40a8a0c94a7079c1b485248cdf107c0fe81ff148655f4561436981c63cf20f3c0db06d219bc49081e713170edca6f41e79242079c1b087690e722a244c587391512107420d8a5283cf290c02e88b11586107420d89f30402079c6368a8914a75164510c5031539079e20e81e7134b1ce426e41e7930a007c0188a891fa2079a458c41f11612486292841f083a248410e8cb50e6e290c4f981d12306295c1bf89c11e920a3c73b49218066007c977822906c2229c5448921131714744c2492184be453a337c033003e19bc490822b044e258612f9196924300cc00f8cb511874bbc111466f86d2284406d805d083e202c33788b18e6e187a405d4df156a05c4328466f86d22b0c50880db00ba1494521838b0406418c337905286d3036c02e85250f961cd41dd83bd041a0da44018abb10060eec51e880307760ef4019801f0e6a08341158495141a19be20d86510406058c0b690591fb6417480985331b522404059885f2a5a3dba24ad063040628321b4c0db00ba1f2c1dd83bd0066007c39a820d04561f143bb8a15148a0da456386950929083620f86190c3e19bc10643698e6a01743e2877715b1036e071805d0a4a2674405898b136e036c4088805137626f439a87770f89036e4c589b701b64bbc4ca40db934e262c4db880b01c6267402e852508fa11ac00f841d08e600c417883411442258407c89a513761f2c39a837d09ca1f149fb89a124361df44de873301b647041df899910063f047dd8f9d116209e429988c30ab60da4484867f12412696071899d134a1492510c98b136e038c4ce85251a1626ec4d2c80f1365262e071899d13161492405c0e3133a149440589b7131720544d9480b81c62674292880b134e20644d9480b81c6267409d8d0b12c2159c4d0847b08d6107420d9267064e13ec28389a48277149423d846b003e107401889bb0afa202c4db8c6d25de1ce46ca40e3827607b4071495b8a0e2a5a31dcad315b21fcc56b40e38276078c07189b283d31ff456940e388fa288409d898b003e00c40f480f9260a0ba431d805d0a4a00cc2398bcf14a61d4c2c182db0eee02fc16c82d32236256c07186690db5294e977813b00ba149452980bf12b5294e510805d14a614925e7c0bb0275262e510805d08f611ac20e898b0f9615dc39f84e294a711cc23e86dd05962314467498b8a4a446c4fb813b03d2262c5548a850a3225fa4c5c98b0a492886201813a93ef11ec39c8ba8931726ec352c80d134d19960f6857a827718ec02e813b0cca0b6416d8a0d083627bc3528945147a19440fe9059017a532a352c3ad1365199609d863b00ba107c20d82d9141a0b4c51482db13de1a941a9840f06620f841ed898b15b2294c31e866515911a965068945147a07f483190530506411a135c033003e0d7495f413b827609ac4fb8bcf05b201743e58a210d49)) (q (ReplayFast.packedGroup 6 0x204614b94d490130e3c5ff47f7900630d2113c125044d07561af81d48e9b0d8c8bc41d383a6309239dc4a927d91c562439076858720bcab44069858601a235cc1331b011a9639a882c8c6b12b431a40e38f16038a1cfcd2d073d198e13f89528cbb0a0c938463b895a44da1d4c53d0751170623693968a6f0a1c9df4437864e410a1ddc46f26f90eae94c925a86d300ec53342f7893252da003c1bb000d0b261408898832b35a40ca4233893e14da115d3ab086d089e0248d1e83ff11fc58741eb81c6042453b82d30a4a038c556810914ee3fd456b847d08d600cc00f847308361b6c8ca8ac30d5e05fc4f982d91422089c34a81ff284e41b20bfc41f08365572071c52502fe446c0bf823315a614940e8822b03d6005423e846b08360b4c16482d90cc61ad434b82f701c62954133908b087239ca071c3e10f060dec1ce80e285ef252c741838914a908ce0f5852503a205fc115880704664ffc2878a9684671494403852712fd08ae570880715b105fe0ef87af03d60d743a8817f03a200541159199081e0cac1f085830e6e1c6a115c1df0f5e07ac0e8801504561c5438d422b83d6077c16d837d08fa11cc20d82d305b21db431f89cd0e761ebc00a92ef0466108451289eb141208ac51d423393c628745018a3504570d0c17b41df83d60b6c0f583690e72320c31f8c6d02fe0d7429281d10e9a1d441f0840f002a04cc2e0837d083e106c1d58233045627dc66881df041a19d4889863b101a25fc4f78a29068a0bda115c52502fe07ac0e8874d06ba0f842078751002a04cc2e0836918da1ce464183ab046618fc20f847308d613041be847d08f6007c0168031083652ec07c817119a2077c115820d199e19d41dd91130c7725dc1a2865c87571ce4239846b098211ec1d683ab0af62ea450581df060a333c45889a7077720342e585d315764b8478543698a4a05fc0f5835d03a21d343a883e1081e005409985c100660da4458828f196a2af411587372b461a944d94369802a14941d1880d05ab0eec53e4233946e203451e41eb8212149411981eb0212074453c836914be1ebc2818a5c83d7042420e841b03d60b5427b8a5e85ab04242878a7284d7064c64841eb82121494539880914ca074453c859514be07ac289896883d704240e88a790a4a29cc4048a650b2a297c31d895714a105fe084852502fe07ac119ca65101a29ba0f5c17f021208cc3d781d114f20da452f81eb14ba141c4b4417f83da05fa0efca05101a28320bfc0bb0a4a07443a683fd04660d740bf86b919ad05fe119847d08d611cc20d817f05961b6c8ca86af046605fc16a840304d60a8a0bfc1df02fd1d3656c880d1565077e11992ef045505fe23e846b0d6a100c119835d03a211ec01894df0e9a252c3fb81df03a6054c453847b08d6007c018817e8fef100c0e8847d08d61ad411994df0e9a252c323417f81fe15d40bf474d942a29141c88bd68c8f1d345eb89908467149432382328e9b26441c48998846704241198525101229940f2863b82122672272c54f09c908ce0848a730c8e14920e8c1d10a4a1f44119863a8c9b146c56e42338ff61fd456e41d1802a14940e8864d0f5e1d343fb871504651fde292864d0f5e1fd40e880150e2a0e8a3a6ca890fea2a12326c64d0fea1fdc554464d95ae20045564317a98e0c5a0e8c1090a4a29dc3fa8a6e8213149408487d103a110fe544823388422b0a0b6c59502750426084843e8277143c54e410982762b8c292841f083a106c4088cb50e6e46544f99183159a05b456b83490466295c3a6864d06d2270417183cd153a2614084884b11223d241294811827600542928ac302da1ebc2108a888f5f007c20e803118da1ce4453866d06b2365209dc52502da10fc09d87ae9017144453d47af8f5e149440783a300291ebe292880f0e6e27040e88a8512fe0da44ad473ba32a1b6a38dcac708422a3209dc41d0e7219b409d84dc8cdb10742b489a48cb3106c63245f3944a108450e449593a210844e3443f8a4a0fc479e43bb88422a8a1d1cabb08422a121b9c251092905b639d880f10222aa2071c47b006205441b9814c81b71cfc20e84dc80bb1d043be83a30f8d0056071852501b600540b6805d1e7a15b41dd852501c6036c00a816d00ba3cf440a88170ada2aa21ddc8b9155508a620f8ed080bb10fc0b6801501b6017429282290ada569c128c80b1032200c55942298be60eec0fd816d00ba149420f8033003e106c977822b0452248439b9195101e18644e08ac9147a25fc4f7863f04660d041c6872f00ea09422f9d2ef0a4a05b412287af03a20eec00a80db0456248440788110cb110fe0b685250e3607440b6852501b61c6c1dd92ef04562484408880f0cb20052115c033003e17cc11543bb802a036c21f83bb29be05d455a43bb887e05b400a80db01c601742928f3d0a4a15b41dd8741235619b221fc0e30a4a10fc79e843f02da005406d85250ada230e45c8f37155122e640c881715a519b63368ab30ffe2aaa336c817100a2b8221fc66d087e1ebe06d80150ada05b42928acb0f5d202e56c880515511ebe4f7881913cd1c6e3a88015083e107402d87138642272a21fc66d0e6a036c00a856d087e17ec0b6805d0a4a1c4c38d8d4d0f8e0ef46c847138e6a1d4420f841d00b6160cad3877d0e260804829837f1496) (q (ReplayFast.packedGroup 6 0x146c20d8a8314f61b0421390ee845702dc16a802d07461c6c20d82f9045610843608a82860f28040f380b70e360e8c3fd8525105e145a17cc0b708360b54016822b0d822ada16ac67912ee19c20f3ca010746043423e846b08361abc21f82d50ce2079a16aca01016e1c6c1d187fb0a4a20d401682db0cf1079e87686930277146c54040ed93ee25b205bc0b708fa11ac07686af0836451c33c82d7082210d491540ed8276079c09d88210a4a03b405b83a3102a280209dc0ed07e202dc3a9846b083e107423984c106e6149409d82f913a21ea41d182d5097239ec1bf894b13550be6239846b0982106c92f8c6682771d4c3bb816d016e28ec210813b1469079e3e689d082db107c20e89ea827704cc4e840ed8eee02dc09989d11312208c88186592b2203b41da89a081db11f423582d90d661f2a05bc0b70266283205bc41f083a04ec17881e702da18dc07680b7150e1d0c8c18a09078502de076863706fa04ec0f3816d1e7a10740868f05016e035c36f8a88821b107c20d863f0cce193c33083b113dd02de09d81e702da3cf431b837d01da0be41a3894d021a3c1449c894103f623ac46b80b7079e0c1a05bc37d0bf611f4235861b0d1e1ad415087a1157202da183c94d127223ac78280d7021a07ec20f841b060e187c3a18a1d22260b4433b4307883e10743478611060e1bec8c1877314910be620f8a7714de29743308743129a0434782893903f6035c475861f060e1872076c13b03ce05b41db813b03ce05b431b864d1e7a146c1a0873306fa14744c183d111a6234445a88eb05f2135c4db80ed0f4229541d2852087a30f3c1fb8a2b07a227542ce91048c9314744c146378276079c0b6864914ee18dc1bf894b14ad19260b686488e4b1074693464985e2192431bc41b086a113c73c452195a61a5c50743b1a36a2b220b6c82901c62b7441480e305e211f423582d90d6a0ec40b691028763107c3869209128a18620f3c98b2236149441d813b03ce2aac554866107620b64554847d08d61ad4502869707223a0a1d8c37d134e0ec41ce8a0514961a5ca6b41e783ce148456941e788e611ac260813b097214840f38e7b070e35ba0f3d11b0a4a101441d413b8276038c0f3823d90520876239846b098219620f3c13b01c61d4c0f3823d146624843c187d9148e087451288db0c6d08763a2841f0836087211ec1e702761c94520813b03ce1c9451e866104791c960718753083e106c49087450fb21d2410ec21d27121c9430e47498ea624843c18a250c6e0e3c1c189fc8e4b0c941aa83aa847b04ec0f3823d147a11f423586b513f61a5c1c78e82847b038c3f8834d0e4a1d2411e82d713b908f651e894111ae22e46b541e78276038c3f8837d0f4628f45198a410cc2225446a823d03ce0b3450b48d5947a198420f841d11a9225651e8a410cc20df420f841d112a235646a87731462460c3a1851b146923561be80e30fe21bec34b82d713f5225652080e30fe2107c20d86772226079c50b47a386fa038c23e846b0c6e289a37dc725069a4dd43a4463781c61d4c49087d90fe2107c20d91130c6e18fc37d8a6f15a6079c51446fb81c61d4c49087d912ee106c20f91130f061bec50d8a2b1432276c4a991628df7106c20f80e30ea624843ec86370c7e18f411789770fb61e8c3c1876f0df6338453946fb81c61fc40f38a5513e20d2445c911d11a623545078895125626b4129868f08961bea0f3c725069a46bc3a4413b8ea6106c56e8a431242079c08487db0fb2288451b87a3027528de23e846b144f289440889ac94431d1420f8a21144a08749c4861d06aa19da512c74508fa11ac20f86b52b0a186410c867694431d4c49081090fb2107c20d91130c7a25dc192938905b9079e56e89bb1b6a079a50ac52712d926ae5248421149d26864d084211355283639e8644941720ac4e54a09883a1d0c5c54a01950e108455f49f7884225ea47fc64506425312320c34d083e0dfc47f8c5f11a618fc32088b50e7a18740fd909693d70ba43a087228e531d2439491591509230e3bb873525910f361e983cd14b10dce4618a6514e6204c537425186e609445324517862a142ca6385171abd07a60f488010ff62aaa0f4c1e91551274639f86448d931fec4098ab2805b107c20d802d0c6d1b0e36486c315b11b2636386c9159115462a8884e939b0f341fb49b395121a4c54249ad843a2692272c4dd14f50c1e07187f108fa11ac20e868f0d5e184427287a0847b11f423586b5060d00b623e801f005a009c23980310836090411e86d6934b107cabe4921883e107417490fe8cab0f341b54649929624845be46438ea21d4c41a46418c822b4c3208ac90c862aea320c6550c82192455f4977883e106c66e43158a160c5428f851915550c564bb83151305169e23d841d08e6106c27b84fb0232169a4c8c41b1799078622281e10e95262e56e85211559042608480e314ed074607181d115c510464c58a11082228324c5c9ad0d2e1a5456147e98e1a1fa24b9c34d0e4d25a620d8961a8722262361c6c3159d256e3608a2692a7250446b88b892430e341c18a3091730d241e683832b3d22666328f44912f0f4caad43d987b2555a337c1fb0cdd20b65ec88968a6f011c29b4437865e10da1b9c5ab06e5083639b820c862b145c18a47bb82de1eea40cc34927e5) (ReplayFast.packedGroup 6 0x39c00f8109004e1d7c3b180e3083a11cc20d865924da176c0f5403181ce007c0848027104a060c01881e90ebe11ac23e80e30d5e11ec20e8473083613a42d486590bbe137438d84350b0a43a20f5c4f709c9079e281821d01df039c00f8109083a106c07781e709ed03be0718421152500c6073803101de07ac21089b283d7038c01880ef062e2a02077c1e901ce007c08480270ebe11ec235841d09ba138c07781d10af500c607381e9003e0424013875f0c86107420d803109ee13ec19785830fb620dc0f3c5db0cb100c607181e70062083434981ea841b144454b41eb8a222a4a0f3c0e7004e261454e850d0a0e2ab4544866d1375077e0718a8308422ada071c0e301ce007c08484730e4a28e432c41d18bbe1962071c1e90cb2009c33480e7003e042410e88250bb61d7c25b86430c7e1fc407182eb0b061dbc0e881df14ba2a0c44b8a8c83bf107420d84f703be140c54a41df883a106c27b80e7003e04243f8850314be225c54f41d1883a106c27b857281c711f40f4802701ce007c084821d104a1d7c321847b0f1204cc2c1403380c20fe200fc21d003e31fc013403192fe1a4c4bd401f804e07440738033003e00c441380e305b60b4c16c81e113e628b4508866f03be079c55e92ef11620404208839d209a099c52b41e781ce07440f3863f104e038c0ef81eb080604c20f5c2d91422078416d89f30cde0b4c5168a89130a0d3c9f9889323220bec52183ad1375077e0ef81ea83cf079c0e841eb87c20d74413840e83cf079c11e80e283cf039c0e8820d03ce209c0f5420d90521db401341eb8a2e2b720f3c3e101ce149488d8c8303d61fa20efc1e303da209c0ef89ba83c311f423582d90d69074607381d1043a20c401340e781ce009a086c41d0836145c285831515561404a2c8a9a81cf545c39a88ff041a4bbc20f81e70ea2107439a87690642016c06d852503c20434073420d841a19620f3c65903c2569c10685250f96079c1158250841b11ac239882b0981079e0f095a70a4a09440f087cb0a4a1964ad3847d08e6106c2ea856d01ce36b48ca86d7137a1f4c8e341e18cb211f4239841b03c2009c39a882b0a4a1ebc0f38645041a0c94191835d06c2039c8ca86ab0dae0b7405c82c6841b0784505802683cf0784013882b0e25078632c847327d906e6a368f3082db23e4474881c82771cbc31288490f390436458828f0419039e4c483a310061c6a05bc1631b61009e0f480e7026611ac10a847d004e1ad47eb833502da1e940868375016e0b6c0dc832906761d543db87f1027611ec20d90a906e602bc64080b9017a176c0db8ac1133a26544db8999079a1902086c41b17e24a640f340278266085407387f1027602dc20f841d08360be4086822f0e8a08a44d2863f253219dc0fd87230ede009c41a82dd0f4e1df488886bb03c20d4416a889b049d0b564a0892f0e52111c37c424f889e093a0f0cae114e6283c52a83cd07021f548e98cd8804f04ec086822f0e8a04cc20f841d016e039c17c822925321c8c3b789a50cee18fc3f8847d004e11cc018841b05a61b7431e8337222a07845e58ae11456260c36383d900ea10cc75141e1883a106c293850f09f625c2086c0b70276039c17c8133042a1fc423e841f083a11cc0f089d913e227d44f7874504524a6433b8723021a20d44f982d30d2e1b744ed86c705a904363b7810d13de1fc43be89df060e20bc16989e713b612e41ec430787ae276420f841b05ba2784888834d07021aeca7f83f685f3107c16d88350e7a187c12f861883c300cc00f89d9044627c44ee861b021a37144f9839103c108be10a816d01ce04ec05b8033003e106c12282230c3648246e28835106607b41ff8375045e319405e85df0302191c4dd422f8836107c122813b042a00cc00f82230c3619dc05b847308fa039c6e2883505a61b7431e83370c3e1d0c018911501fd0856073813b083e107417c873d0d56187c30c8215253204cc39187a722b2039c09d82f90e7a107c3558619016e0b640dc83730836187c10a867708e611f416686dd0c7a0cc4192822f066e4a6420e81330e461df43d3829103f605b43f883070bb63192183c41b083a13fc0dc863f08f6179c05c8135036e2b041a38307079a23843bd4373883602fc6324307860e278a1a3c9ed14e50c1e4f8850513c90be607380b705b220d20b6c0e7016e05b465842d5883610d487841e193e627d44ec89dd13de1dc434b872a82db039c09d841f0066007c20d873d0f72187c30c816d04be0a3c90581330cee4a64a5c82bb222105b620f841d065e0cec3d440e7816e14949af82db016e04cc09d841b228e14940f0935f03da074423e847308364a640b682d30dba039c1d5416d8e7a107c019801f07660ebc77991848277196409d80b708d611cc0b684c10457159c2ef81d083d3106c8a341e79b5e10e4659416d886a05b409d80b708fa11cc20d844f1d3e19e416a86dd03ce036c167883483cf036c0e841e183d22b843648ad883730dcc41c852482db107c20d863f0cbe11140f0874b236a196c4f8413b816e1c6c500847d08e60e8c3fd81e7060e26241a683d304561aeca1986dd0276108439389371272253c8c887d50ede1dd40b689ab146a06e48858a02845702dc38d8a0107461fec29283071072043420e841b05aa00b411585db09ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35cc2d946dfa132241c69945c18d0a12c42e082f8815b02b448c46c9a88a450c9494637808a36ea301c8fd0c6e0c34ad5438d871a0cf22bec48d09cb056c27244f78c061b221a5c34b09ee14f42be46c983e214da23dc6b127ae4eca235c081008e07c41b3827b08d6031c23d46c3a4ca157a360c5bf16891a5e227905a8cdf22f4442466d883e46e489e4667891a0c4c3a387bd0af90bbe17782e9065e0c847d2466191121b3a135c18f04d5197e2e5878d0ab5196e19193ee8cb316fc0e743b1883e0ec2327c04125a51936140907c8c9723f4324d55f0a9a1c4430e4647810e033401a464590424fba321cfab297d032e02880ff2a0a032a320c37f061a06944a38023029518de198916f15a918be12f91208c33097c8908609880603022f9c5fb2a55169e14791648b371234686459989b64d722c4ca4d28c22daa034c2c1096201a412f912108020fec10680668b0b332c2778c9d194d09963f885ec833f1f0c0ba829d060a0f1c1e483db06f5066e0cf840d1a5a07844668cbf03361d8c15d82650c5e44621fbc48d07ed160e2d78fd888671a242194573902e30322b5c78b1a7914962e386f122a1148697b8e66846f15fc11b45178f4a20d2286c6f12875142e40781ce8a130d94a05450188aa377227dc6f10b764542275c7b5242d13962a0929c8973049457a44959d1e414474b4485889e417223ece8f25ca39da23dc84308ca526a239ce530c023a4a235c0c700fe07c41b3884110f647c2222c4d51c3110fe0b9804d1a8d032e69880ca88733a3c2918e28883f12c420f44338a8a0be2213c4b329e1107e2a2868d05f110760f78cae88370cec19a81af23ed076e0ed8f10882321e444f935087ff12c429d91f5091e020c18b868d02e649149ea43f78d0a4b721ecc6f10f22534ca5943d78f321724a5988f3240e298493b42eb85d652ca1e8c349151620621e7c1a71d1d0f360ae83c3819a4ddc18a43b785ea03821d9c4e90b110ec62589433227e0be21d7c07f27510eae37885cd22a108be145822e87470a5c3d693f0873b1bc42e3820e837b06f436d4015802a445a1c8c0150ad50e3600a92a68477005411d411b802a046a1bfc01526290dce00a859886c30054a7b4355802a2d021a8c0151685085e00a8216868f00543044337802a47a2194c0150ef10c5e00a93e8862b00549a94307802a4e6217dc01522710be600a8484806b005401a42eb923e32da16ac703207d099e152827d252d094614e9478849f0a946dd423d8526184caa38b2327ae4e0a11cc27b250908be377911e84530d94ac3414586ce14e40c9930710c221e444f8229028908ae21d8447204908a6007826e828348540a0421d8f0e0de210cc52d0b5e156a10ac46119150846482886f01c104f6985813c841b1d547ee41eb852a4e9a0f4cf592035076e13d81da83cf09ec9e24067a6b2019a0f0c53b2555077e37887910b8e47e425d41db855e562c94241d18306069c9508c9083830df41bc8b54837b08e4335916e82ff0abca1b413b8326128498d411795d607040de8aee821f1d0c920410d8a66245a072c173208a020c2a080e48213471447840e5802a03340268ceb029a4ddc0db924d021e045c982821101f10386072800301c103be030849d2546000c98e40ed802a05842a080cd27064ddc526848f009a4d4c2bd939d0b36076c92692ff036d039e24692610f86300a071d3af05ed02be1aa8219015d036e329914b285500b600a92512a8a0c32013c0552635007e1c6813a802b009c20e841b002a007ca2c802d142a2a1a016c51b0c91007e00f851b0a062a6a00fca870a1e29ea00ac0db004e007c00a847d08d6106c4188825105604242b980e3151229745468a7b07a61dc4073802d0cd218fc3578a81136642cc21d801f002a1fc420f841b07b22554aac8a1c81cf2a3400f847d08e6106c36b80e71505038e00f80150fe2140c54e8a9f14be1dc41e980e3096e03b454a864b2ab503b654f83d3003e00543f8841f083600b431f83d912aa556450f40e3953a11f423580ed132203bc33486af15261a4c07140ef953e11f423986d7152a1b040774109803e005406d841d083613dc2ed896881b7009c00f801501b60434084881f0b4d036e013810d08d611cc26080ed1322007c00a875f01b503b600f841b26fd036e3a8802708d611cc26080db003e005420e841b0b0603b43ed84f70213042428a850914f50426547850314f900ce275803281db11ac23984c101b61d442c1801f002a20dc0f080ed01de0b4c48640ed803e005441b835d0ed611ac23984c101c603b433482d9082103b616980ec81df007c20d946b216903b63618a290d86256c51740e7884e1b0485a40e3803e106c3e040db803e3602013c027003e0054239841b14723d32013c01f08fa11ac20e841b01b61c9426e86af0e72009c018c8812165009e01382d70821009e20d942b0cf2458200fc031043a039c00f8109083a009c32c87390bbe1372018c21d0062038c073801f021211f4239841b004e0e8c0bf882503be1b5c38d86c1238d00c610e81e901ce007c08480270ebe107401881d109b900c6073801f0212009c412803103d218fc07187f101da196438d8495074610fc25b85db0ee20f6488285f281db038c0768031083603bc4e39367101503be28380ee806308740f3803103d2) (ReplayFast.packedGroup 6 0x5600a814b0cca07dc174951c83ef12b4316953d0eee1a1456a94330c2607dc27984370fba089433992ef0e6a4cf4666872289e712b4342862d15aa54f4a19861325e207dc9f78645190e208c36a854d04c2089427995828ccb052caa380148b63078c33242c597c62c1a039c073058a16c49ab90368e0709ac9898f688d5b19b47c4902b030a3fb2336c26b1ece061c7af436f8f5a0dbc1e044e7988e19b4624438da32e139c00e421385fa084c110838c807f00fc02480451ba101ce03990f9207516c62df85b120690b162e987030b7640f208ac2c502290f9e1f28c84815b100c1e083e70f06100c056444988922e741dc46a9936a146c4cf469796aa39ea336c7f31895193602294768c93252ca85916c8c83466c3208c4d102a30aa2b9cc150ae63042320c80f101a201c61446378fea203461642c5858a0aaa0a5c60d0295037e06f8b6516e20e0c5b346098a8a33ba0d2c1a5128d145e28b92df106917e61c28c168b83401484990c30c6e3d022cfc38b0702301a2a6c83b0fb24b7a29ec8591112072a21ec43d029913b63268f2288933c3c5ae8b5116a50f1e39f88aa86a342848b38c470ffe309a1a2cb9b0ff62e7a18ccae5166a147c59e42d5936a268c289895e820b04145ea8809181e0e1460c42c588ae112474b42ab9d92112c86d4149986230e462d87f7100e30da082c3f118162f52055c3511c461ac2039c07305a90056a3680150156488a00ac015020a0522150c15706460f6c8c583c882af0f1c1e283532315041635c8104829300540418491262212b434281570c5a54f456a814927822e8c94a4149802a020c2489311095a055c316953d0f021a14a1982990d721f7c0a441578156052e0a58b6f1d15052e22c910e822b2dbc86140ab815651b490094390157005404180ab06c249cc2488685095a4c4429e860d068a50cc1aa83f6820b020c2489311095a0d84342829927e250cc08a92570c664af2055d46d020a1dbc00a80ab27820a84939849101064c440a5854d0689052e0828e5d058a0c62055c10528da02ac3b741198f0e0dd2055d273002a0aac00a810524e6052c72d84ed015637d472c85af01061244988852b095a49cc342829902324fc43c582191202252439c8e25031e055c71c44ed82960414276414b802a020c2489311095a49cc34282c5068a50cc3ef40ab81061244988806b0156052a162c751020b49cc08282c5002a0a84306854d89221a1404184b105f2150ca19866c858b005408293c105420e84248946d0a9a219c1628e9b1d3a3854296913d27e23a242fd878b28f51536162943888173f3c090903c858b00541628104868b12b4342862d25790b160418491262212b49e082a10d0a44f49f892bd0f7e18b4319861c820b041439942ab89221a1404184b105f2107c14c9433055502ae0418491262215242a588ad095a1a14978862d23720b149eb957b2a7a0dd404986410106124498880930d0a1aac3d880aa855717040a4414b895a18b4a9e84310f02167a0a4c6b3235a22ba083c04d02ba041a055c4ad2866152c3e4843d122618cc2fc88ed0db600bc055814a820b005415592730232020c25686852866124414c9311115e0ca4359873d0f92170405981050106124445783290d661cf429592730a92055c0ae814923720c4c1a28e771d1e37ec71f8e131cce063c17a827b17590d161a2807d0936102c2248eb48817102c6a591de8817172468043458892381208cc083095a1a14a19849105324c4445783290d661cf43e485c1016602ec6a391e3002e04642a68649098e33c208cc73d095a50cc21e85f120e62b5447690550232052a155d273002a020c25686852866124414c9311115e0ca4359873d0f921f7c00a808309224c4493984ad0d0a50cc14c88af06521acc39e87c90b8202cc3c5844b0c961a14a1992730a9210f48dc85f10db60a94153849b00ae0284430920708ae433c10c90c6854f115c7c541058fbe192200ac01508161a5c72b40d986fa015c03d803d03e209f48fd885b10a6215c965888f107a214415282ab054e0364122860905b9036613e81f1007a4764102956701b20d140828730802b0054205946d2445005600a840b2736378200ac779002a1dd435c8297095a1a143168ad52a7a50cc46c92950fbe50c4011802126522e8c12d840124de19d433b80c10d520d6431d83c113f21f8c1bd40158eea102c73d8287095a1a143168ad52a7a50cc97886b912960b4446c92950fbe19d433b932917464bbc1ae8021002a49bc3568bd48ef3250c3bacb6f08163a2c20588e48ee31e545b083f3030653441ca476f88aa39523afc18f0d811d566fd89491c51102e22a840b088e394a3a8c4571cb9102e22984550ea2102c02187330eaa126c3af876f1d224bc41528e6704fa0234429885f11b20154050476f8b0212b4342943324e62dbc3ef863a8ebf1ccc22a84ad0d0a50cc93984471d224bc43169295057e3a3ca9e943109e21f8c12d91b90ce91d562238dfa8ea31ccc3a5c9430c191d2627485868817115420547398936217c45f8cdb286d1cce223946d08aa3a22395c24500ed1ca602b8cde8e4f09e435847258a6642922d9c859114a222442988bf031e12842d992b48e3f002498d45f7805617da38dd24d29d11c4e02a94688df71714092871e8d87135c3618ab88b67)) (q (ReplayFast.packedGroup 6 0x1f4c62583ed17721e043a9808924e6551c188866d04d6011422580e31be50c4638b870d0646053c77b8ac1019a0a5c188836e8b63005422384488b3f112c7264587831e50322c1d0311f1e063ca818e948afb07c413e92c288d7112c6f2443d895e01ac37585bb093e1f4c47c88f10d96249445f862324d610c42328748876f1d745f941db820a312c1f88a5b280a19020ecc0b306a1012e05a804a8293112c75941059896346c613404b8176012a078c44b1d8103662968d4a809703c40ec8f3b002a3cfc76a87f105da007478480d9029239ec6f08057009616dc78984a103e21a0c157827b253604140c18a4d1dd5012e3f882ed003a036400a814901e2076476a8de100ae3c2476f8f230096104c03e80151e7e39ec78981f104f611ac9428eeb114215f4061884083b303c400a80d903b2111c79681491e3a3b4c6ee805703b5076607887f105da00742238f0681e303643f882ed003a10f40ec80f10b0505b698683b681e300540b68ea901e243f20b6c16d089e37fa2b9c2c91ef105b600a81491cf61fc4176801d068a1f4c2b9816b02da1fb49678d1b0fce296c191870d2302037a0b6c015029205ac1a287d31cf612340b68d45149a03342a0930882db12842099445059214e44298ba702da39aa2b9c5731c2e3d647d945739cf60a1c00a82f5288a024442d8845250a15cc3f692cf07da2dec7f045739fc2056c2a085728b07113c72b45738cce2dca0ecc7f105da007421e8f85002a416c86081d91d1510f6223801501b205243f882ed003a10f400a80d902921fc4176801d0b76521c22486eb0ae6160c7be940f2889160e02186eb0b764f4c8a845739ca6114601c820e8893115474a443d9f1239fc869905f050e511442d8845250a42021fec77f0fce296ca9941498fe21f0c811816f052e100c48c877f25de052219ace9508ae4362162c44721a5064ea229143264d0416251819325ae530405240f19f2a3d6484740d981e2104c06c8015020a378479c8ed51e7e3cec296807d0946015c7898683055e4a3a082c0150fe20bb400e80d901e204141628eaf1bfe565473542c5889e03c20f6d45103c7530496b416d80f6217c42786bf220d0416209906f1cae41ac7848f7120d2127c03d852d20961a0c9cf92c681e303643f882ed003a00540f140d98fe20bb400e801501b20fc420180f1066a0ff421e86eb0932112c4338ddb1bca378c25d87950fa605b2078c105290e03c437584bb11e623e490388e903da0b1478e8f251e4e1e5467e443d89321bac3f8844b10ce12ec47988551eea510a1fec35108963a147608eb9050e2a8219ac7f1066a1bac24c83fd008a112c433820e81b3111c06c43fd8896375a1a8c44b1bd50d1600a8bd2866b112c73040d98fe20bb400e8015020a521c06c80f10dd612ec47988f911e2481c47488bf03da0b1478e8f251e4e1e5429687d30b06206c2828586858b12ec479885500864f4c04640f1a1a6429c8658e951e5a41943ca803d1a79036600a9487020a036425d88f110be03c46ee8ed31e5a015ca20811b855e3c42078c0150fe20bb400e8105290e036425d88f110be046c021820e81b30a5c00a87f105da00743758a2321a6367c7c78e951e5a419401e805702763fcc0ac80f1210e036413e89ff1006284a110cf2908ae37720f6d05320be4c9c82e41e39e463a2c82d8f85218207667ac907c8237411c8328f6f258e394a00ec0bb003904568bd82c4815f306c1c28c10815b42841a880ad102e201462e40ad86a2428461987fd185d00760568293015e184c12f801d18ad036e01c80451d1502be08a80ad015e1a9408d87c3002a296c3068e7b052607b44678b6f09d902be056811b091a0a4c00a81d9015e1acc34380db221a195c88740db8442443a057c015052607643e18a5b066a183473d80db05ba02bc5aa856d119e42840f140db802a076406d910e866b1f0c3d5917311da056c2a08335263d078e2b9859f0bf1046e08a80ad02361a9400a8a5b03da078c5ba82ab868a204c4008baa84430b74a018bc6823702b400a8a5b0526046c0ecd18d268646c208dc5b50bca0d42082c5c70b764312056d547020a02b42468293115e16c2082c0ad091a0a4c00a875d071a197a06dc2d101b502b622880bb05260e4c95c86b10726005405681050eda537420483fd265210bc21694a102361fac11083fd0d62185c30781d903da078c21e916d0891046608c916d010e0be2082c29302090a763f687e706461c343b341058d62185c0568015053a473c057811502924b3c082942d0bca190214ec6b10c2e183c45780ad002a0b7415283eb28060a7419183e30ece05241dc8105061e05542e0865305550a7600a86b105ba0fac30b865f1b961d9a056c29d0d62185c00a85e3080602b43f687650cbd02b620186b106461d9c33982dd29da02b432f467386460ccc20191890cbf052408a4655915a3562324cd150c9111d623a92bc8b0b14c432f41d1a24a161206dc63f01b506760ce81d08a9b0e0c32a424d849a15321c6d149071918de40786368ccb123497c410f8eae043a0fbcd5303ed10de25584368c8b150c9a546098d1a18221adc05106b50f4e1e986fe8a9b05d466044f380fa3312265c4a326e5098613f956281930d3c0644015a8da005434f401da5de272c130801c844b3c0426541f788a2) (ReplayFast.packedGroup 6 0x16fc79f8eaf2812216444481cb039e060c0c38121200629347e642698fe2075c3f880150b7e09a43e985ed091a1fc414b875d0f8622bc3cd82510aea31443a188070c6e18e462742698f3617ec14b87c3115e00546df8f3f049a01147e685ed0f86123400a8da30aea400c266937b10ee108a11bc0db046a16fc06c804b0fe2005486087d3046e39ec18887f1009617b406c82350fe2012c2df80db002a43043e982371cf60fcc2468269010a51b485584af03b230b416c84ed03b509a67c282691d1508de00a90c1093e361414b824d1f724db41b78fe881b7036c11a80d9046e39ec1f9804b0fe217ac2df80150672124414c875d06a243dc3e98c2d01663e4c1f5c18f0e362eea1a8c2990fe20054248875d082639ec1f985bf0a5a4c9c48083510fa6127c0828aaf185a213c35f82d317f90d4600a83459d5e09a40598f988673036c11a80d9046e39ec1f983391e723a9ca0488591112483a19cc33908261e54a428c6a867316fc00a90f71e7e14b43ca864c81b708d406c82371cf60fcc02587f10bd616fc00a90c10fa6041406d83119d1609a40598f8484d3063c3cf932d0d8108de02587f10bd608d42df80d9002a0a5c11b82510fa60d1486042518fe2041462583f114b60fac320959b05b908de14b804b0fe208d406c8015046e094424883a10eba0d14059849f0fa616fc13483390622423219cc18f1ef10c46296858b121e481c5bf8fb284d31fc42f585bf0fa62abc1348f931d4e3f240c782af02422eec5fe9105165509a6341849f082614b4ab78467120224445bf858b031e3d5a128c23700961fc42f5823501b2005413483110dce0944a368d170dce16fc3f88c6b002a0a7487a90e106721fb41f5929086730a5c5f6827d20d2330c5cf429daade211a128c5bf04a242347bc8f130a5a0a72128c49f0826020434182511e723b54296818f2b390946209804504a20ce47c98f712ade09f496a4339893e063c15780a310c22154a04425186723e4c7cb82510f16521219cc49f031e0abc98c80a28623005414b85bf21ee3cfc29680451d5e4794ab6947710b23f343c5880f111222bc0e58183030e47bc801429d8942063c78d940884d316fc3e987f521ee3cfc296864c846f0a5c02587f10bd608d42df80d9002a43043e9849f01b612441d0875d1f724db45cf81631fd1036e00a90b90fe217ac83e8f2300f614b4860849f0fa616fc3f886831d16036c8f2947710a6203c4278ab11a36298a11ac04b01b22fdc81341db8eba2fb20ecc77f0fce1e0417c41d78bda08da06cc0d90166012c11a835103ae0c443f8801503b503660eb835101b212342dd804b0fe200540ec82990eba4f7414c9045092e16ec2cf84bb11e623c447d88dd10be222c134833907e61d7c704829d1eb50ce67bf879f1d0909a614c81eb02ee00dc27f41d983ae0d4406c823500961fc400a81d903b71f4c2f685bb0fe2076a0ecc4970b763c0c76d84bb0672063c47988fb0002237444581d90d823c7a0eccce508260a5c81184ff049a19ec0b381d883af0054025823506a21fc40eb85ed04d1075e00a804b0b7608d406c81d70fa60d4424687f107ea0a642c143f58fa6125c2dd87f11da63be40c783f51e3a0fcc082843d1a3651245db443d977a1c6c61943f5a0463c4433d82af0d9a05fa1a8c0d9046a16ec02580150dd6111c0eb4311802a0d4214ec121039d08de246855283b33b8c5ed8ef083af3cb481882991d2a41147e1812101663e3c02b81d681b308d402587f1002a17ac22880d904d216ec3f8823703b109a62dd87f1046e163206cc5bb0fe20a7406c82378fa6076a06cc59f0b762a9c11b8299087a125c22580d8846f125c2dd84bb11e2217c4799207154e2a947a38edb0b8208dc0c79437052e2fa41348f18853b16ec93987f107ea1f4c62587530fda4b3c68d87e714b60fb43c0864117720a7435695470622124414c875c88a3012c11a801508a216d437581d88b833d1c9938f1e8b6b1144375858d81663cb2228c6eb088e0fd221ec44b092e16ec7428deb1d7238241f98491053214b403e818f0cde072a06ccdeb1d72382424883a100fa036471043f5892e16ec7c78f2d219640c40c78e95025a21944448b612262429c1d08fc2846b0fd411a85bb008a125c107423587ea08d424b85bb002a11443e9946d097623cc4788855117e16d403584af087a163436545b5a3ca3a222c6c2a50c4625642c6843088a3114474a4587852e09321fac4470dd60b8e00a8448846b08d402582e307ea161c3e9848d092e16ec3f88015097623cc42a944304f2160a2d8c045041d161e025823505c60fd43e9848d092e16ec02587f1002a161c2d884bb11e623c447d8855117e222c8f085b51efa3d543608183149a1ab22dac7d30fe24b5c3af8fe51f6a2dac9bc93ea8b63125c00a9021097623cc42a944520260a4c1db82812035161e3e9848d0b76012c3f88015052e160e3ae93ea87eb16ec00a844707e913fe3cd94f320390fd624b90311f1e161c25d436f8bda368a171c44705c50cc69f1875e85c71bac02580150b0508d62dd804b0fe200542f585b10fa61bac62581050fda4b3c68d87e714b60fac199833107960fb460d86410e321c5c6248bfb17720b8c14e838306de256411584ff0c7a0fd40c5818718823114a87874f046a21321b7c5bb0dd6))) (q (q (ReplayFast.packedGroup 6 0x71481b8185019103c6441885f020603260598f94815f01fc039829900ca012c3f88015019202bc0a1854102ca478c3e780b3249a075c73f8c7b07e603c43758b848287036c73f83f301e2174c17b88fb1116072c2258e31030a02cc70140db853241143e190230f3640640bb8157054253e2057c06508aa3a3a03fc07300ca012c03f90371e7602bc73f83f301b6174485d940910b222240e581cf030629347e581211d51036e032807f1e7642ec02580af1cfe5024429912910b621140228fff01b6423c082c28118b1040e251929e81b740dc0c181851f2a51b48718959049e423a057c065009601fc81b8f3b217636e403987f1052e02bc1268fff1f9603660638c3c80ff0194064801500e601fc3f8804b06de39fc22383f30ba63c9c86982f701c623ec020888b1f7a34ac0e540c980ca012c08140af8d720a5c064407f80ca012c00a807f0ba602bc73f83f301b2050c7a5900d008a502421d885921d622240e58183030a3e6c4ac824f2129036679380db21a502be00a806500e6012c03f8297015e03640a3946d020a09344568daa828f1bac24c85d305ee16c44788eed1e2a3b5c42f818502fd041601f80e308d503663cd85fb052e3d2c6e3824d256613547ea40af9e4e3634869824d1f7a0104071407f9dfa410481584990dd617342d8407380ca012c3f8801500e617ac06c849105321d740a3807f217643cc75480af020e3f2c26b8121020a058c73f83f30f2a240a082c7f117320aac5c68c6d15dd02be754801521fa0b9c7ff80af1f960e8473f87950166156c7ca890109463722057cd3326c231f203fc2990fe201fc083810501e21bac0a48e7f07e6309c4598b27015e31243ca840b1d6502be5f48a75015e0f6c3be91ad20cd0526375816317310416a4390d31d1e3ef4375812109762e6447d8163111654fc73f407f8532124403f80f10dd62a940a4849908260414225888c80ff521c86990c51fda1bac03f8533154e041645e88f305ed036602587f10bd601cc03280d9028e041485d90f31e760114a04885b10b2232444488a5037239fc3ca951b28ee135c2958fcb019a1dc4140908e8373005487e829703a63f2c0af81b917321b9c87d41d3a812450c36141b9852e057c975935b16b104160a3804b0fe217ac0398065002a0b1424c86eb020a39fc1f98c2703723d0c79382f711e6481c26792528373083c16c804517d20a048404105802a019402587f100e617ac06c8147058a1bac24c81b908d6019402587f100e617ac06c8147002a0b1424c86eb020a06e679390c529863ef40af8b98828f012c03290370207111c81540d980961fc42f5807300ca005406c81031cfe05f41f98b991706346c1558b9f06ba103c1ee8b630d8e0b1487e4103802a012c03280d90fe217ac0398297020642ec87e90f31e76104c173807b008a06e468d81db0dce051c87d8b9f03a62fb20edc7f1002a346c14b8be917320ed41d686b109ce304439b8cb519062f0c66181fd20d506e600a90fd052e06e412886e721f6076c407947683b70a5c5c18bdd03a7330c9ad41b980f6051c61387f928ed051e3fa86bd0d8a4812081c2c50206050e2358105808a038a081cf2701b7038c01c8e8e81b31fc40398efd208240dc81580450dd6126410740c9891a1f0c2cd816702061ac41d487432601019606d82350b7e036402587f1002a08dc1348e7b07e601941a287d30166123400a82990eba03240b291e30f9e4934a748b88819339ec00a87030362081419c4065846a036402580db046e09a473d83f3091a16fc3f8801506221f4c064808528da041403281470372378425781d90285051e13c8045011a216444481cb039e060c526839b1f8e048474c406581b6012c06c8235046e0324082801504d239ec18887d307e612342df87f10eba01940dc8de1095e050e10b8edf024217b461688b31655019624687f1002a1f4c1348e7b07e616fc03281430bda1d740ed8c2d173e2eec0a381d3183a0e1460941439cf612343f8946d0fa60fcc2df81830322062c52685ed030600543ae80991cf6076c616828111662cac16d82d3178a2ff44ac8231069e369c15a4105802a09a473d831128da0fcc2df810504f20a4c0a182651dd63c2478982e5242a527a132c0450a7a02320a1c183030e0e6c7fb410584d2005473d83110fa60fcc24685bf0fe2099400a875d1cf6076c616945f1776061c9ed8eea8193005406c823501b608dc02582691cf60c443e983f3091a16fc3f880c90c7e1b9c082814306a20a4c1fe843d0306063c5268ed51ee23de427b8f5686a339ec24680150eba0edc21e818f268e3b52064c2650191050e00a82691cf60c443e987f10e0606c4102827905260d4476a8eeb1e2614e41b38db30d06050c48a435186623d842b98f70840b12343ae8bb1167e15b435a8bbf1a2a0e245d940c9802a09a473d83110fa60fcc2df87f106a209e4149833901923b547848d211e25032624f841300f601940228331011a33fc7b88f7910b6214c42b81f10d06223c422823310de09c47b2884f05520d9429a8b6b1eae14dc17a86070bfa108410280e10e12226c06443398e0606c419c8d1b17690d4600a82691cf60c443e983f3091a16fc3f8875d03b630b419c835107d63b521a8c5bf06620a1c5cf8f971ee2058441643398e0606c45dd431187e6) (ReplayFast.packedGroup 6 0x11547448e7700a212dc03580b51c7e01fc74a8499000e3a4c1498e6705021a0c04789a910b6214c374884529523a44714825f2a3a184c323830103ea07bc954865480ff10ec74480b51c7e17240358e77096e0054160821b1d262314128807f1d1e14cc0d38e2880d3140400184b700d20684057410b8dde042674b87df1d2102be08484551c2639dc0209243015e042c7494109896e115471f8e131cee3a546fd8041002a126c7498e67118a08542928251092a38a2034c00300d2093c25b860d0212042e12f8c5716265472084c00728b902be37291fe80d310ec25b80690b9211547098e771d123a548f0806b002a0b0442c821b1d2622940c1947f079e0562034c06903be0b0425b91e510a644a445f80af092e16bc0649438815f02bc05a822a815f0b0405a89591f4606748154069816a40c2001c003096e1ae408481bb018212dc35c80030212172421d805102163c44790806b00d23cb424c80070d063cac9758f292ad623cc4789207015e06e477340af8a6646f48e2855b03060d943c5895905a6318a034c43b1e4212bc035810903760c1402882c1044201a40d9815f015d042e25b86b9000604240858007096e1834975945c821704242e4843b060a014425b84551cce3a2474a806b002a0b0410d8e9303060a14047885310b244a444488a5038e04745e08e2918d2042ca0e4109851e153c0848ddd1df2178c20181690efa04aca86823729f904260d281091c7e406c7b3826d206233ec81792eb027509b67b3849b1c7e00e425b8015205e19fc1428457126a0a9c8164109851e153c25b85e308061e2c0b483650efa04aca86823708aa399c6fd8e291d22126c1368e93002a101c74a8e970d060424340426d8cfe0a1499c86ef000a479a11bc28f046d04ae21d854f096e04ac34f423784be4bac6e1920b0f8904ae028808709de03345e0836d01ea1c2c09541a5834a077e05a8e3e834b0c141478039034a02d480d813b25d6566481785fb050a2174a6441b98c8e188405441a5807212dc05a901b20620054160902f050a532442a88f303be40cc202912104be04ee22b902c8007140400184b70d7204ec0d28e131f6200e419c80e308ae001c7e28fbf068a3f020d2c4990082530c07186e90dca11547498e97068a3a4209dc13b096e06860dd80c0827710ec11b813b03723edc7e1806b24920b0410d81a5268206847d48401224106e609d854f037610ec14784b70082112400a84b5058206e4744924912b219540d3840105fa3a3c2b587068373478442a88f310b2222442b88510082172421d91310242060c4ac80b1216641ec02a828503be01dca7290b68293330c1a8413b8a9e06ec2e4843b051e12dc0bd813b08aa384a09dd1e110a6215c42c912910de229409d8015096a0b040ac818312b2052483d4159a3c22164444810d226238a20a4c04100f6256405890b31fce015414280c72406263c5a7826d108104ee0208e951fe604840639417245203743c592128007140414781b902b2000c24c813b016a0cda09dc54f205e406c7d18c9102f60a1493c8533131e34bc4294003800604ec05a8fa2827702d41159031192201ac160853328aa245a001c1b9029212dc06082e31f823f0c7aa8e131f3a19fc1428057093600e409d8003126a14947de8183054a13ac7e242e385c6115492141598372056419b824f816a093a19bc14908aa0cd66fd8cfb1d2505660ac824e854f0a9430c4159816a06e40a48159051e12dc15382e31f823d54709867f050a186424d803922010b8e8f0885310be216c42284b70c320a9422a8dfb1d2651041428d40854f0a9c8f08859114a0cd4171845b24950b8e8f0885511e6214c02082e308aa3a4c1ce86ef29161252171c07b21ae0e7433f828521b6263c828884f0a5a433a0dcc2e3066e0d3c0ac80b506a206e2153cd751c2506e60dc82a706710d4614795470c26097c7b942a7a3c22154479868110a6217c341849900f60a9c74b8e910f721ba4a4689b10aa22e92153d2c7054d0cde25b80151d2a40c47e1840323c202d44298f8f10be547c15284570c5e4362171c2e3069e0cdc0a4434f9c7e479442a88f30d02115c819902d068b1ee4aa34337816a0ce48f0885310be0cdc71492c71ebd0ce67aa93bb1c250cde299958d23c10b8e25b82e2837f031c02485330dbe42646a181bf22f9081610291ee865b1e643029395065a238c2328c00865b15749ca416f8a8e54e202dc16f0a7646fc2ec84b123ea016a188d19308ca01fa173c533283250220f1c1e3260d0b16a0f8d3485430a845f542b58f9632743e24003a9ea000c38f42ab8a3a2c9a150c4d3099e3ee20a1c1430fdd09a69d2808e84cb4ca4abf42518a5a16bc03f424f88aa38fa0d9c4b500d618b44ac8431036a0fb40d94237915a35f210bc1670a82085a11acdf3030e37c210bca4d040b4ddc63c8bc083b70cbc1968071066d075e26792b08373399c22b9082829311547334147854a487c8ed40af8c5a02bc218414390760f844194103898e13240a84101894203c601c87288193516c69b8958815f1fac694810080ff52444984073877e1a5a032c52d2149012e032804b0fe201cc246807f0532411405790371f96075c73f83f3019215040b293df23c61f3c333906b0166493417a8c7b16cd032681b8ea90242005487e8fff01e2)) (q (ReplayFast.packedGroup 6 0x12ac29d82f90b9e02447498299087e399c157810b1ca6013c80c829f2a3a551c6048e771a2a1d04187856d1c520d9c75d8bf8821702ec71f8e67053207c40ad816523c6042a0adce2901b6061473b827b2375024605d8e3f0b9e520c47d888b0122394c02782911812411471495251c25024605d8e3f0b9e520c479889f2a9a399a03fc4551ffa11540018e8d096e1ae403f874b08aa490c22a8ddd096e1ae40018e8d00fe024406040d3854a446474b4091896e00547498e67050a19fc3168dfb093612b464a816b1c26010449a82a523e61b6c23f868b032a3a3c04884fb1c523a5c0ad85e10f760eec06984e4832b12dc00a8e931cce0a142ec819b07563a5a0b5ce671bf6126c25b80151d2632540b58e53032a4f2c9e488f310a6084c74b85e103361d5474742138de254ba0b5c16b1cce0a1433f862d095a32549f394a703e2216c42982a5108a22fc8f986db036a09d4241847f0d1a1f441b2924516d62b142bb8e291d1e16ac687407f8c1a3a546ee822f00fe3a4c73382131ca602d4a8e954717b238fc178878b0f6e39dc74b828107e60bdc1cc88cb11f5084e733822f1bba09f41098e13016a38fc8f0885b10b22114444870112f22562109cddd096e399c13e8043045e325411a8e3f011a216c42293fb06ca2dac714831d04223a3c73b82130f3501fe74a822f096e01fa117c4991bba37ec11b8e13008208bc7338683055e529c49a8e5305022f6473b422f845e377211bcddd1bf6126464a84b7045e12347338683055e529c72982932152184c65594e30b323a5c9a6804a846b377464a816b04b23a5c02585810a4611f473382111c5108be19a8e6684230844a22419d833a3b2a115c165095a4a5446c92b90fbe008c8d98ce70f9d0886316848f095a020c0268173208a07ac16b82cd23b608340da847f0d1a491492a93d52b4e208436c421b85060d9c57f4219830a4cbc94f421585ea2bf2109c4af010a0d54278945a83d307a48094211a25e527a107c65123f505b68fd812102d90816145828d20ad07e613583a6815f14cc14180ae83eb07e401a41df8fd613e42a4814c8373215443c8cbb011506ce3c5839e83571a4407141a5801202820d0c26b046906767398e5f02d31a0cac9415996aa1a9c06f411986ea1e1408c40fb81f6359c9dc893282a30b5c3584145851a0c42057c0af126104ee634936126490426108948880df4b6403b40138a8e0f32001c003096e1ae40378455017602cc7338e3f1bf6126434180130a6606140bf886110f20ebc008813e802738fc6fd81091d260a64157868300fa17247148dbd027639dc0a28e8f0a5a063c78695430afe481c44f888300261bd40e5838304ed051670981091d26124414c843b1d1232542a781450dd61ba474b8e9125d2137ca394145855e1264a5988f311e221b442f953a827738a40848e9309220abc34185c902c64ed48f18e5303e2042c747852d031e3c34aa19207113e220c47886f514fe09dc0e582f70e5a1532085c2af0d06151c684815103060d94a9a817e82130abc34185c909321b94a4181090d4623cc4788e771c52227c42f80e302c602840bf8e8f0016060c6579400810314cc3418081293e09ec422846110e9042624c86e505d5027e44f8cae80df12dc35c80030166115474a80bb096e00547498dfb0936325471f843b1d12027c714806f1ca6042c73b82890211042e729843b1d1212dc00a8e930936325414a8e670cfe09fc1ec8e970fbe3a4c748861b08e61bbc5f7409f88763a2425b80151d261a8c04f86ef00aa2364748406f896e00547498e670cfe37ec71f843b1d12126c64a806f1cee0a0c1eb83d9021501be25b80151d26399c33f8291009e37ec71f843b1d12020c0b193b508da18340378e8f040a038c70989012821038e296954281930a544df40af86ce5552037c46f0962097c3168d0523e650cc0378ad50dae10c421b87e309e20aec181872280df151c011802500de48e4684815104460f94109406985060852001c501000612dc35c80af08aa39dc729944510b621140348e95019237ec11c8e66819301a474a944510aa23cc42988bf10b6211414387010932325421d86811d123a5c05a8e3f0b9255ac74880a928b618c406489591d1e06ac2d093590b2e090a034d44510b2229442d884523ba010c14384b7002a3a4c3cc82191d1e01a46fd852508763a5c7448e670cfe323c11782a51d2218b488c40af800612dc35c84551ca602bc6fd80e31d2a04ae021812b2a220232095c85b108a1482071ce53008610ec7448c95096e0054749828b27ce149442d8e9723ba1f7c7498e531d221bbc300869d1ccd02be021843b1d1212dc0348e95093201fc7498297016a38fc2e4808b01c6083c42d8e970dd2249420287b9261e02a474886230c6219ac8db920b106a0a943e88e670d061b4203fc00703bd01a621d8e89096e005405a8e931c7e01a44a18e9080d34f9c42a88f310b64774377860128fa52ca001c003096e1ae40348501096e01fc05780c082130f5c37786f1021102be22a807f1bf6126c73b8051015e3a540958e93052604ec34084531d2e3a44206825f0c260b749eb92c503ea0a9416383e92512399c8b48e2905020514747413b91e6215404782811ccd04ae33e86e5232502be73b84b7002a3a4c4628e6704a2085421c407f8876) (q (ReplayFast.packedGroup 6 0x3e8c2278e0c83d310fc263844f03d1131e21f8e3f1c72565471d44c3887e104425b8f590977113c1a244b78822128c0b4834e89373ab42ee83d687b70f6c2ee834489330a34046449589120052191c4a9002907b60b283ed03da2ba209ec43f028602f409e430b82520c2a09ec13d0646411414a80ec8647059419181eb00361f3c9e6818306ca104425b836f89461a0c15781f12a6a028a191c1bb026205941f6841103da125424c41ed891e0c4c3a08747180904f6251813d009a41140f5827905320fb419183db03da0dba191c4a30cfa0c8c2278385032a0d12191c355032a0d3a09ec4a30822125c24d83ed09320c8ca2e8299027a09ec25bd09d0689126e24b84990646036ca2e449987520d4e227839c8647089c22783850617455c28a8218844f089c1eb413d87da125c20881bb026204f4185831306460d4c3868741248e0852113c22706a9125e0948125073908565858b0107062bfa09ec1bb0262085409e844f075112560928ae8844f273c8bb822688fb0e741aa83d9024a16e48b8426b825204946f7413d86aa0e740c28125008e0bd4063821504d6501c1c0813c88cf11642268dfa88230c44227830e842b049410a41ed8d0606520a1c143089107862278de282af0abc89d954c828710fc202815703c20a4c37e959103c21aec0a18293090e08b40f641438526177c3db94e322b6185c344814312461dac1ae934283db37946f386bb0eba0e340f38dec83c3104420584a5090e06ec35d9591147213040f085ab0252113c7958f271e5e1b8c0f687d31dce119caa9813088d704cc6694461831e11aa0abc405087e10440ab959108c111ae0c28eec88c3113c0f1c4151e4d055e230840b094a128c0dd8dd72b2237940c785b9147237646f68683055e07c48dd80a303c609e40b588611ba6376c44f95530f361f0c0b3827706ca055a230c411090e102c2528a392b22078402b844f1e0e118479541e183761aec6f48de51bda1b8c3e9846b2aa637746e9841303c111ae0dd81311ba20494233c97d03b22cb2116c44f045a3ca2232c5d52b2d11869fc8f111e4e07c40c784ca88bb0614113886b0145115e2278e4488ab3acc22790c488a7110c85644518672112e22783ba8893378c2278f24888f3ccc21a8f24887f106c21880bd087b0cd421dc44f0759047e38a95970e7e45d408f4439a8e239042279024886337542278ef8883702ec20744119b9e113c769440f817e1012205c40b081b110c912440b9bbe10d46ee44079e4e10d479a440587ca0a8622782fc823f047c2d2400380060a82039c00300e5100e001923a84ab000c12a44018006327a1fec00319410fd60018ca487db000c73d43eb80063cfa1f4c00320710f960018de087c3000c77d43df80061be21eec0030ded0f6e001909087b3000c75443d780063a2a1e7c0031afd0f360018d828787000c85f43bf800642aa1ddc00321710ede00190ba876b000c86143af800642f21d6c003204d0eae0018f848753000c7dc43a7800636121cfc0031f990e760018e168733000c76f4393800643021c4c0031d5d0e160018fe886eb000c7f0436f800640021b6c00320050d560018e2c86a3000c755434f800639aa1a2c00320f90ce60018ea6866f000c75843358006390a18ec00319450c46001905a861f000c72b43038006405217ec0031e450bde0018dfe85d73924227902c85c711642268e3e85c356bc116c459089a37720f3c6e70eb5078625185b703c1048e091844d089e3922091ce3f08b240b208fcc610b45037606e81e7023e048c303822c854f060c995429f82be169a06ec2f5008a038406e8421001e14da136c2af0d065082135c1c5110e03720f0c53903c1096614484d7065906fe26b81be84a3134ca44424f82ea169a121d52b1d0e2af211bc7590a5108d643e8dd8845f1334065422b8a8e0be2001c4470005086e094821a844318b42569295286213e210dc1271f4d084e261945a83ff250c5b741e180fa19f497992d6835f123c0b285410532478c0a69383279a0f941c98118833715040b083c2832b0d9c0c2841110c23ebc0058009276e09d2085c53b0962106c2eb81e1119a1f7427a84f1035e1ecc0854095812a2d720bfc2e10d410076aa387b7003905ae14394ea82b71774a2e410b87be20da064c4b109e218b492e40af86ce0a0c22e409f8cfe02ba048c4b5058201ac9f0895880ff09f40f892c12885000e03f80b30c1a11546fd807f00063a3425b86b90122005474980bb1c7e10ec74484ad1cce027c747818f0192394c02782912032302473b86491c5206c41b38283175d03266fd809f096e005474980bb08763a2473382211c26126c115827f1bf638fc747818f0cfe38a40d8826117b6032473b409f896e005474980bb1c7e10ec7448e670442384c2568131024a027c729804f052240646048e770c92086c71440d385062bfa04fc4b7002a02ec71f843b1d12399c1108e130c5a126c04f9525045638a204fc4b7002a3a4c4428889113e23dc647850d01a5024622a8dfb00063a3403f8c95096e3a5405d8e3f01223a3c0c7810b1d260a640258e970f6e1994a7195470cf618447298e6703e2056c157817f02ca07fc04f8860821737ec05d8e3f1d1e063c2de948311e2217c0bf8e66812311546fd80031d1a01fc74a80bb1c7e10ec744848f0106) (ReplayFast.packedGroup 6 0x21c07d8f070526046c050886110da227c096825f0c2654740a490a924720bc411e867b1e220204183841d02ad07562a4854b291e4f5a0abc129082a029493f8f2681f700bc02780990286113c25181290b8a08647738049003a0a84244854f00ae00f47888683055e07c4050886110c621b444f885104724a1413b80771e3a07f41b2840b250e0204a58958708fe115a040cee101c23b72027c0fb017a0202024c049017a013a09ec44f20fd013ea2e8049005e015c251867d010204a4027813d0b8a113c10c838502ba0d14157815701420c44430886327be227c428846d19d60d941398277050600140f783ed053601da09ec04f005e01240848291208a112a084c099027a112a027c02f010204a4024801d094604c4027854f0b8a113c26f821907520e142698aed0126058c58183ed0f3204241c58902809f00bc040804909460264225813d009e0a442278c0907520c2c1c24081805e007421d4049805e132c04080990286153c01784a30cfa11ac15080fb0252171422782191dce04b412f8203094a012478882af03aa015c0508861113e481c78882191dce3c74462947f04e602941538f26809302640a1844f0b8a04a400e82a10a9e04c477084df16362c6420a86e30091080e206802e825b08b401740fb803a3be4227802e816f151c4a8812e810300bc2278f2b005e113c02b8080814b4cbc09640819e0e055c78840499e5e176c793402f80fa02642a88413010200bc05e81430a9e133c02485c5016e029424480fb2a3a551c97590a906121e2c33d86890f92359483c8de4814b02dc040802f017a02640a180490b8a1544267854f0266104c00e84a31bd219f42a98dd301f6097c20584a51bb20abc05281d5851e13bc64e8dc1157a402c0878025085902962e285531ba6153c03e8ddb29120a0c1019371121224040058de5108a217c052827303060d940b740fb8aba00ba05bc099010200bc05e814300921544267854f003a137c0988dd1024a2bb40c080b71bd2330c17040b78aa2026401780bd0286133c02485c5003a04c42a784df1ba2049458c8413094601f433e93711bca176c6f686e31635012601780bd003a3752017c0810aa2128c1f2836f099e15cc2e2802f009212446de83550aa619ec8548b6e809300bc2b985c5099e013c00e84a301321aec756867d0aa60d540ae93df08da4f449bb804907da2f040ea93b922be0b1c890404983061714267855306aa033475683f5063a10042a78133082601f41be94890f324dc4480890b07b2217c44580fb0346028ca52844d039645648b58fa926762d32017c5730b8a133c2a78291009e020c00e84a300fa026435d84df073a04c424b8b03009212446a5834f0a660abc1aa8b0d016e3aec16982d107da4bec58a802f004a0e2c0558b108093133c57685c51632012475682c506aa058c1f6879902122c741c582c316290dbe1f280810aa210fc148804f09460ce48228c09073a0d5422e82af069d080ea44828329de24220b5c4351cf1020604080bd0aa2104c251807d013207a40a185c5099e080c6eb816b1bb6376434182af0aa6374c1b78de5031e14b4477886901450dbe0af80cd2b0e34241b2836e82d71544040809903d2050c2678dd7074237a420984a300fa37640b58683250a4dc44518de5114a546c83c8dec87434e5447188452a9a3762101c5510132050c267854f03d217142b580810266104c00e84a300fa137c6eb8c6f1ba204c4092896b16322bb40c0817b040637a424482970816352c252852b0a5a0be46f2868928e646e499b4203824a128c03e867d04064dc46f685db1bc902062a884a307ca15dc2ad84cf061e15fc7568dbd07420d5404083ec8aff4e5447188452a9a0d3a2bbc3e50ad61544099801d094601f42ad854f099e137c2b985c5061e0fd41ce8131092e2c6457685e70bde09647568299092231946a592e90a6651cc1aa4259844e09640b183ec8ae7007419a456b8296157605e82e08ab7026409e83388aa70614a178c688aa30f5c05e8ddc89e7176c74742038cfa1b8c3c89381121224148ee886f21ce1a6c10180e0803b02fc00e4359a8ea4a4a00ec01d089e13cc20d41e79d223a5c0f38e8e803b02fc2518359003a01f41ec83d70826133c1a7868326e1056e29e8f26803b02fc2a884c305da056c0dd809903d20d6400e4551817e0eec0dd809906b2056c0f48d81003b00740a5453d889e37920adc0bf02b514de22c90c682b702ec0ad440f89360f921acc0bb06b10206040834e86b302fc0dd81e905da056c0a5861304be0a4ca8e89612472315c33a92c527ae4a6421692ef06b218c4761415b881e056c20784f387ae00e4279808a8a53010c61f4169894605a2196c289065911d623f84748a4b182c96643a3892a0e8a21bc32327410cce19984368a4712545ef4521892a4fc2286c49525c5140624a931089ff02e400a44fb997a005227bc73b00290dfe24a837e8967450400a40678966019a279c85310be4b1c1a242c58cfa133c20984a300fa14cc06384f3109e21cc48082c489db113c21a8dde89d7113c1f244e794b61f9c3c0857482af128c0ab4457902217a21cbc457205108061008397025d13962278dd489af46e492744cb889e3caa264cde51bda3774296879108264f1a261c44f06710dbe0c1836e83d3130c05f81e8898f))))) (q (q (q (ReplayFast.packedGroup 6 0x212c8f78927213605141f983de845b12a404480990c5a2364100805527f208b4746905d20fe47ec0f888532596217c152932123e606d48f590c4845b02249fc929509d24ae406685c5270e023c42d885710b221144648851111208ac0ce8e531d1e399c3ef854703e2502c74b83650ee2561c73b422b91b2015400b92950c5a04a401c8077038e09146c5867704531f7c10cd0712a92155a0f3c00503ce081674a84432169079e08d800503ce4f9c8f28e6083cf0264100800521960014827885b108a214c252847903ce419484390d303e208a4a054201894a5644aa941e7800a081442c88a51112215c428885b1192214c25285c508f2079c28e93350306419474a90a721a600f402b80770f320804abb41e7a912429a0e5c39f01b20db20d2d51502a506662e2812523c2134c80b8859111222940e781c704a24e042af83410c4a06348e8412d83de191a050c185037222149f2406fa252010c0c2949d0332072c4e1820a8093030c2a785c50302071c1d28f52805f104c9c6401f824a27a200ec4a70455001600e863f003e04b424380a100de00bc35d8441089a3a242528a391cce00147498293071a56443ae81e6803b012400e801f014200bc7488e711c3a00147c084d51d8a0ddc64c92b280930074096801f014201bc0178049105a56440b581fd000a387c9b281a483fb3844a7d8e6e82d7384c74780c1a3c2063c3308858803b007c050802f003a3a446598e711f02001413c8377049a3b1200ec12d003e0284037802f003a02641019591018200147498ebf2846554474182171c69030624380991cce39bc21a95511cd2389c25282170335007e0fe82190c7e02840ce8099003a00bc024806f018207ec25186bb088211347448c951d1a3a4c25285c5052652849f68e670d060abcaa094211c520a040ea8e77045a04c426f816b1c26216409284d3284a222445281cf202e2c6c298855f0dce007a116d1ef09de090c610842a843307f404c801d005e012403780a1018208b42e2821902d6214c42f81a50526080c74881d31c390696050802f0092128c7498e731c3e0abc0d28c3c845b3ad41018eb684330074017806f014207f404c80c10d7608648b08e911ce23b1425284cf1f020a4ca5092b30be60dda10cc02f0132007403780a10182097c1018e931ce6133ca1192b323923a0a101c25f0526184ca8e95470912315c9629211098107f604c801d005e012403780a1018200140f4ce6d1cce1714a0484cf10b24acc95888a51cde52242af93811cca1a4c34c8e75051e176c5f4419d8266324a0b5d40923c2384a0b4cae70a3a2d5a0abc16b1ced030604480c0814300bc9dd80a080f320b403c411b8112046a050c0490142052622780a582ae0d12050c459009204a4017803900ae01bc0fd84a3089e41fc6ae8d610b8a47940a180a510a6215c0c6818910be2144883807705620f4203cc41521a101be0248079005e128c22780a100de05240b4819d1eb2353c8318fdb052e0c2c1268fac833b3f7c6b1908506160a5c1268fb0814300bc03c844f009201bc050814902d206747ac92c71a9e418c43282971b46222412685d51f5a552c82f419da10a368c2ea8415210105a60178049014201e49e98157258e3bfc4304157882a56448404149814200e4044800527f20234429959110be1e7c840406f805e01e422780490946055c0b4806f1eb2052482e406f825200e402b908520fe0a5c8f2814310a6215c1f8885f10a201bc8834169805e0124050807909464f4c20a826d210a41fc83a908102860fcc83c908882af00bc03c844f009204a401c80570112128c347800527f2411c6ae8d6120fe023449e81430a52215c15282b105664c6c1f88851031201dc122824905ba0c7c15188d323a905260248079025200bc01c8057094647940a1885310ae0fc442f8851220e4b1c03b82a5209a091414b82dc828704a42e29228825b00bc044801d023702640604109889e118a055c4cf256501e6017804909461aec08d8109025a171405584cf28124ac495988590bf622942af878b00f2393c73791fd033a1ac483c82971cea546c732407989461aeca938f810e4e0672002c2af18760a140028079011d04b672c8e6d2b2a02aa095d3811cc5046e0178049003a026435d8109090e046c05584352b2a39a4ac884a51cde28e4aa88e751c4e1f4c19880872aa639940ec81311c22059c25c411b8d76042401780490946393c64480ab2a4e508c7c0819d1ca209e4ac8824d1cb653ec7074109896e00ba083ce9d263a38c2055c12b1ca50286188816906890206a2783ec809f1e64a8994c8809307a400e8049010210ec027844f205a10e412f951d2a8e33a49434081809207a400e804f066a10e42528e4927da097ca8e8ce92a8d013e00e82e2809300bc00e80490072113c7258c3b20350126017801d1c7e392ca938e3a805f128c0178049009e04a40408299017a02848228107089617142278219070902860408049092202849ef80bd0532020c04c86bb0156052a07dc4d3075102ae12f86132a3a551c6619239164602ac53a93428143020405e804901020a64017804f0252007425181090a9e1714227821906220e146de813109be0ea42698b0315da058c1f6827b06890206017804f0252012402b84a30132050c150854f0b8a113c24482191dce) (ReplayFast.packedGroup 6 0x14748ec805f11124cec0e640a1ab22026410088d903fa015414294691cb6356c70d409d823601bc254804902661134227843501c6029405092b91c6638bc3ef809c81c710d4227804503d2532442c88a501c63ad42e284cf0b66013c9c0855f1d7a3a048a9878b0fba176ca9840e3850a07ec099804504be038c74d85c5099e0664959804f1c2a17ec6e08e7881c74a64316929511b24a2c3ef86770046005c2fd90712a924bbc9b180ff099e1112050c435089e02940508eb523fa3972052ce9b23fa3952050c4a9257218b446c87df00aa027472c8e6d0516470c302867f28d213348ec807f1d6651cc12282a5251619dc8f9873705f50276a0484cf10b2470c452812a80df012408d8059000a026422791c71c6e564410080619d8203047104059800a11342278eb91d8e1714a0484cf10b24acc8e188a50bf639840cc948904be38846e08e848093046c02480a5025e12a402c8061090e03d47338285011e214c4a495911d1d018609781850112038c037809d028a3a3473385c50a6602841429467023a0184a7a409d84be18b494a88d90cee008c838954906b501be0c2813d021a384a02cc0a50236012409784a9013201bc24380f5033a394c02193e7263a216c4298e8923ba252404e8e8f0c363a4423980591cce042c34e86ed1d2d01be0c280e3013a0514037810d821a3a32071c0e31d1203bc74640e38072038c98e85c5215901be0c281451ca63a34748804305164f9c2e28533037251dc239885b10a62214037414581c6171429b409d830a12a4044862d11b24fe402a808f10a6217c4a4809d054a47cc0da80f523d63a3a097ce291a4a348c01c812f1fb63f7ca6484590886214c7f78fe710be097c316929511b21f7c0fc928b0cee008c00b8fed0c2a41c49779591115603fc09e412f807204a402b8d231a4a4f9c221885b10a6215c7f38459108a217c4288fef03f201dc31692951fda09147ef86750cee13c46478737028d03d690680e3825200e490c93e480df1e443cb888f00dd0296024811b000a3fcc04dce95030a00140948039254a022c249885911124f942e885c521be28e48654061818613341ad404980c2046c02481fb01360294709816b033203d2052c4a9010e038c0a291e10182116409e84870a820be433d80a52b22433a052cdb7090e015c094803910ae214403b824510b2222442d91dd284e04bcac880a50b564a2c86a8285039e17ec9d6880f0d4104f602b81290072038c0a291e110ae214403b824510b2222442d91dd088611646c38d89218e42b43ef928b027a43342fd82850cfe17449d6850b0d41051601c80571f763ec4a6488532b22217c9908fbc81c707ec0cc91e50886344c688885b1f6e11648ee8fbf1f62097c3ef82850cfe4a2c7e285fb0f221a82024c0610236026c02480e302d603d6ac88e8c81c7038c060814508b2433cac890c681c73eb407180f4828b04a402b84a90fae478442d8857108a214409780770c5a4a5412294310cea19dc39b861f0e3a1a2c27c91db2b220a942428c8f027903d67dd95911f79012604d87d70262153c26f804901ea384a024c125009103d63eb808b10b2222442b88510a9e137c2e280570252110c03b81c708b209146c580491a2603d47df404981162164444885710de1714044819909a65094913828b16062bb4295804881eb3eb47db828b25161f7c2fd8d191f89026e09880051f86026c8f080c110b2434c452959109be432c2e284d316324e042ed90de81c74f9c895879e816f469c047409b843604947104061810e046c0308145095202dc04d8e8d192a121c2a0819b03a21a2c17c409b8952038c29b848702c229340cd824f060a2f0404d88ba81c700e4028809904be038c2298149025e5322071c0cd0c5a4a5410092990cee361c11440b7823601840a284a900a2033404380890a9e17140ab819d192a399c142867f011e216c42988591192038c44488a51d1e02dc0c181a90346071c134811d1d122f0407a8e77067a5224180822e816f151c06691ef016e39dc2ed87711d2d055e2e2854f0952033402b81290072110c8f28143082a215c42c845910a2222403b81c7048a060c0ab92b90456433c14f90a3016e0fcc2ed90da82af42bc2a391ef016e426c2ed83f3216d05160028e950072001404c814521960524a648201025d051609480050b8a110c8f28143082a21649d890d31112151c0e3818323de02dc85385db07e6437a030c11b00c205140ab8e8d1ca62dac14593e706ca216c90e8e6682af02640ab84590402431a0a2c0610236171430d81451d22394c239828b27ce55dc93a885310b239dc3c888a502be3a5c5d08b97035613ca0a2c5c5019a001402b81290072479420a885b10ae216422c90cf119221444448d8f1cba364c2a38077038e0a2c1248247030606340c4884b23de249c85181450ee20f7a030c11b03ce08b403081571d1a394c7448a4d28ca4f9a0abc12f0112083a097c05710a6217c9908443215e564485640618c7e12a4066854f0472394c744804305164f9c24e806104d2216c429885919be060c464885f11123a3c684812f225a151c0af8365054a055c3cc8771072a3a5c1f885db0fba24348d142398b8a001402b81290072110c8f28143082a35dc82c8d7b10ae216485788511112151c03b81c70692091c0c1818d0312)) (q (ReplayFast.packedGroup 6 0x3fca077c4df15da134c26a90ca81cb070c59b40e38baa047a069c3730b2a1b4c21540d1890e12a40cd40c19d7a113c867405d80ba03bc8574033818200cc9c98cc9080d00ce79380331e41032e26782e68193554421a8ff880f301e499f40c19dce10d47744079889a10d47fd405d81321ab41348fe6806312a42a0912500ba01e401840a5889e0e12050c5b3011d02762438715295e1192049c185031e2f2422c8e308107272428789d280f317548fa404d8952088494a80d102064abc0ef4049800a009e02683928027009c0098079017a012203cc027002602f4026c00517a5009e0098027007f0014796801f800a113c6f540138026024c099801f013a02f4041848f096214ec20f803f009a05cc82283ff03d64f7c16b82cd0bae08349228ced0f8e1cd46e2814a807f04c403c945d007e0fb41bc80a10822113c113839c8143125c148844f069e100c069403f807e2dba04ec01f017a004c00f848f01260264a2e809d009a05cc07281eb27be0fb422783d9061e0d3c1308354813b024c009801f026201e4227847c80f32dbc24b848f02ca4f7c208803f03da0d4a01fc1eb002e23644b0401f802600fcac88013007e007c04981330826009c04c805d00f2518c1708db709da028446c863b013a05d402a867b23ae39fa050c0972721027629e8413089e128429c823480f3113c6e9405d890e12a4043854102c203345268b6b26ee0c540db837118f20cec922807901fa300c2ef805c807f024c01384ea803f009c2028093007e009c04e844f1bca374426a801e813b564400940978952308a049c0130126123c04b80bd009a05cc82281eb27be09e41f680ed07860c441a2838504aa07c433f8195030a502c22d8140812f025c009809302620ea41e1809f013a0d1204fc3d707520e140c2830b22ae4cd4910845e813b125c247816527be10440f6827f052a2b9a04bc0bd0125025657d8af70a0a2be2049c013004e0bf46ee81e300fb121c2ea94268063175424384a9010e00c2039c059287a4ccc2034059824a04a46e84013804e004c099805903c202f426140598826001403e844f099e01640498073017a3ab41ec84a126e219fc1a74093817a0e22039c4cf089e171403980bd1d5a024c1f6832d0f325224187890912020a444229129069e19741418355019a151c0ae938316b9024e2278073017a0fd402684b102e20a5404b846f18ca052c31688d923e64a5456a802326520b446b395490ced01ce267844f0262137c05e8ead092e0e74576825916360d3c187829116061a5414181bf07da058c1aa4059899e113c2e2800500fa37a46f580591bca128420582e118de37643ef867f09910166170844f1bd200146f5805907ca12a463784ed226618b46ec863500be1f7c94a833308de47cc6f682bb15aa0a943c88263123a19dc6eb954925de41c41668abd019501661f284a918de133c2e2813109be37440928b191636176c6f686ed1bce102c02f92950c5a11bc884401380260f0c05e8013004e3caa009c0270026016405e8f2480b3004c05e8013004e00142358f2d1bba01647939571088613a4790929505c1016602c80051e5a12a466a840b05c24a5446c862d0fbe13d4011801700be11bc56a825b043219da02fc8d90042005c011929509ea18b48f580c9036a0afc168823b0ec219da02ccddd0252001479685c50262137c770841516322c6c79384bf0bb63cbc20582e10f2247ac4818803163d004e01386b900920bf41eb83bb0252004c09884df0752134c8ab8aed070a024c0b18b0307da0a0c1a24013829601641dd85c512c2013425883bb074e18b4199801302e20a5404b846f23da47cc36b8ad505a60aec3f182ff00e60f241bd82b50e7e48f2009c34507da1e6404f8283070a151c009815d019a4e0c04a405987ae10541db40138962004a024c005072500c620f8078804f009c08d80310092026421a844f1d42564475f9551018238d41008e1e809300c409980270236113421a844f000a3adc7658cb91d8a3a842e29409099e02ac254862d0fbe4a5442c85b30bf650c476688a51d7e4a2c338951b0abe096caa48e830f160fec3f28c1e8063009c0188049023601642438027094a03d474940498092017a03cc541010e49149b74049804e00c408d802700b20124044809911b23fc4749959100aa080403c90d11f821944327405980b2017e01381091d25016601380490062009c316929511b236648648e9309d2008c02a85c523ca04a401c885710b22144473888900ee08ac1228643046e19da024c00521b9009e024802728122164444844d2aa2061409c80450236001422793352566470c2fd805900be564475e81071cb601be12f928a80bf564476040598092009c0c2940910b2222499a91c3089a113c4529393023601640718e58804f012408d806f013a0114226844f086a564402f80a11c6638ac71888d9031e128401340a19b6e564404c8435089e042c10080a504be0282085c0991b5a3a9406083311c2a085c73c40a1ab22026410088d9251607f402a85fb050a51a49b184d51c35017eac8844d086a113c02f8e331c56389471888d905161c4a02fc4a9090e026426085ab2b22113421a844f010e150417c867b00be080405080a59c3a030475e405f992e326c72a901f1b5a39a49f391c30c0a01fc0c7946910b2) (q (ReplayFast.packedGroup 6 0xb3429040df802613dc06f80130056024c2f480150952122434280e50d5e14343de856d0ace4a341c840e58bd203bc2b2856d0ad2140429085230052008400c88fd01ea039407f40f58e8a4e24ad483270e3a13e483940ef8bd2005425480ef004200642409317097a10bc68186330ace56a429040ef8bd2005425484890d0a0be41c8853f0ac211d429086332b521d1407e80e5a8ae0c34071c2cd086d024e04c80010362004c00a80050bbe024c0be801509521224342898705f22cec2ef87f10d1e0f74494892f1276235c071864b0d5e2ce4417882b166625cc59e40e3802a12a42448685130e0be43f8852305260874417882b165e2cc45998b3d069a0e044e640df802613dc009805d195a17a203cc18500f103664e485031389032600a84890d0a13ec1de86ae813f3fac064900680c3001407a402b80c2000401580bd000a0e7c1b6838922ae135404f40618056000406c817b01be564403040d98056039c01580010026001406f810101c603942e290091e8e432c06c8fd281cb0004009802b01be04040718005026203940778fd31f42032c7e140e5800a3bc477186fb1e8d038e25384890a760394071410180560182072c4890f6e177c2bd81012779037e00283eb03960e4a050c73d0be21872015c013020600aa039c9a30a1e26d2015c001005605ec009801509121a1404c84df00e60284085813101be04244e595170e6a0c844eb8113022e2b940728b32822712a408983730c520ec2089c99f0a3a257a084c0150952122434285211e9e1aba06fc013005600040bd80730216037c27b8685002a1224854805309be12a404c810909f61aa439e860b05f20ec42c792952299037e009810b0d0a005424486af0c261484015800102f601cc05084a902120a5c5ce864905b24bf406f83b88217004c27b810b0026000403980a103ee00ac26f817b002a12a424486850d520424194837309f610dc36b873d235a0b4c2f88dcd0761042e009800100e602840fb802b02f6148427b810989be00542448685059a1aa41b98436814341e400a40738056004c03985e909ed01ce00980a109f604c4039805d013200040d8802b09be05ec16c82cd086e20844618117063102860988073013200040d8802b09be05ec00986ab09ee16ac4158319030a063c23086ad1f3e074c803409d802a12a434292870c5a208436b407380e601740158013002a12a424486850002148435785fb0c264bf404e864904f200040bd82d90066037c0848e7e813b0b3497840738056137c0398099000206c40bd813101260c645728b351056146459b407380ba1fc404c8001036200ac26f817b00261a1400a84890d5e12a434794db25fa192c32482f9132e26e44cf898713261cb40c2818d070e0daa02ec013002a122434288108067000401980a101560172015c13100260054254868500020264015853b06c21754811817902161c5404e85a513ae229c16a402b80261a1400a8001195a05e4085802b0c76026425484892152014c08987bd023601cc27d82cd05ae10dc32d926c80e7004c3428015091242a431d800102f204c435584f70ace01cc0b4895f024a3db208dd43305f2076ca1484748227004c342802b002a12248548053000232b40bc810b0c76026409884a90a421abc1a58113059a1b6c33482d482271a1400a84a92866122417c81db287d00ae0098001195a05e4085801509521a1401584f7021a1eac1c8811f22060b4c21b410d802a12a4244868529b6180c357402b802600046568179021604343d587bd02260064015811f220610dc165811b09f5047e0098001195a05e408581f7013206c409889670ace533418c899b031e403a08dc01509521a1488191a9086e1b5c167863304461872089c01509521a141c884f6821b00040098cad02f2005424486850a421abc086802108e21d0c8ba90732b5104360098685002a12243578001195a12a42908179021607dc04c81b102620be423a86332b521d0c16b831916962f22085c01509120fdc3db85df020315ec2bc8c43098a138a051c005231e3a52000c0010146039e05e8048814700040438013000a012424480a301ce007433d801f21963cb474a952323ca015c09480390286216c42b83f108b22114428907921b201dc86f824507e6429c101829720ca099c16e401f81ce00140248013003e113c75c85c5099e02aca0485fb10b2229483c855f1d9e1e2ca8d86b1052e3a12073c005007e039c86981011d29039e22780051d82075c75c40a38026000402484890146039c25385d51b46066a073c0a30132058408980050002004c024848919c60cec06084a5040a00148e340c18a82021c17c859901cd028e00080130092018425385d527d90186002803f00c2434c20a8e9480c3001422780608003000408180128003004c34280150912021c25482f90a9214ac1bf810b0002056c7a88e8f088642bc22c8221018100062e2818f082a00040868ddc8003063c2e292b10b66028c0458883000235cc1fc410da46a028c480410b80261a1400a8489010e12a417c85410a560dfc22a85b9031e028c4298449082a502474640a38942217c45f80a30b160a943e88436821310546f18e1929f63a32078c4a102124ac407895748213376c2278f1c820f39f4227909e820702f400a40ef824a03ba07ace37089e) (ReplayFast.packedGroup 6 0xb600a83c2804f02bc034400585260752000c02d000a0004013402b8f2200ca000c02b000202fc00a40378bfe0ebc3008310805700ac05d80008067134ca89927880634f3ca05402b805600b605f8000805700ac016844f074e0f0c00082ed00720f6c33f82852992216c429885923ba211442f88a50062052c4b088d9252a44cc3ef862d076a00cc18881f1191e502c152836523e6476c23f868b02aa0e1412a94510b860edc1dd84f100b500ce00b825f0cea19dc2fd92ef0d42088c3c9828f07d900c601c94c910ae214442d91dd050a19fc1d3800105da015c1d4812700ee052c4b08245252a18b43ef86770cea0ed4977891b0e9a17ec39b93ad0d421da4407880d08122c5c0f29452805b0a84015c3e5093600060028001005640c40008005006600ae01580bd006100ae01b80011a7200c4015802d087212a4342943309124a1c3ef8048806f00dc0008d39006200ac7258ccf007e3be469d901b1c7e404c65481f125960a9422c902d087201363ef91f3284e012602f85e8807f00dc0008e4b00560e5c267803f089e470c71c403f8002139201bc001006200dc7258685091242a40914037806200ac00080050d1e00b41cb843904be07ec69c84a9084a18b446c86770856008c00b802525721f7c8389549257e4bbc1ae822301fe0a3c01b81810f962da45c08b91171e2d1c5c98625116e189a01bcda509a63e8a015c0370056000421d402b8056000405e8334806f02f4015c005000200ac8188005000200ac019c44f1c9900ae01580010066113c03e83ac8067000403e83348057000421c802d0062121c01580010132509c46c85df00aa18ec33d86851c9600cc6488037089e40ac80d81f92796218201bce3f1c8e104c8eb4033890e509c2ef863b0d0a392c33d88d900aa12b4026955302ce131c020808b10b6215c8ee885111be00cc2278127204240cc46280770f26091435085fb251500ce71f8e3d09aa273c9b18e390bf601ba018c001087900b600082eb00020b8a015c0010861007e043854105f1004e01880d0800300ac02480bd000200ac0308049000a004c04d8f2c802700ac00f80130056564402440138056039c0098001005601240028033250e028c227802d0b72434a019c5ab00560004002803f005a38dc74a95511d8100b60028129089e3fcc8b890d28057004c27b8013002a02f40098015005a17542448685000200ac27d86af00ba00cc2c880e2806700542ea84a909121a1417c82cd052e10dc2ca88c300e500ae0098015005a175425484890d0a00cc3058611005612042a1858f0b2616441d884dd0dae0cbc1908669026a067409981291b160252015c0130066184430985fb006e00b400a85db0baa12a424486850056000404c82f9004201e403889c1139619a4536832713ae1b6c41f84cd054a102c9598083030a3f6c7ef8e2904fa07c496591e481072724288896280e3004c00a80790952122434282f90066184401685db0baa0004038817d226a137435440718026005403c86ab0952122434282f9096600cc30985fb006e00b4000837d074601c42ca859d1532024c266840b0106061403992b312ae3f6c7ef827d12c9024e00c802100521a1400a84a92866089406c84d7030a04cc69140718026005425484890d0a0be401b802d0bb617542c094330056035c0008099086e0b4c15f809326ce0f1c536945902221c8415d835700e206140e4809d147e29c456f83d315a1027628d89ae81272a642d48ee51302143c4b740798026005425484890d0a0be4019802d0baa00042908109059a0a5c21b817d0b2a01ca019c037005a004c00a85db0baa12a4244868500560004ad587e30b2a16442ce83730966006401986ab235a01e49aa830504460b440de407980f2036201bc013002a02f40168013006e164421b8093059a13ea049c013002a12a4342802d006e164436b862d086e163c2a285db0baa00ac25e82cd05a2009429091ad157a028201bc02d002600542ed85010042236401b84fb097a0b342ca843680bb03240be403780261404019873d0d56006401084b3005a00542ed85d5095200ac25e842f0b2a22ac27a80a1086e29b409a82d127b100ce009802d0002148400a85db03ee1754291829726aa05f4354402d8026005405e801309ee00cc2f4805d013a026400081b10026005425484890d0a00ac01b802d0ada15a42b2852102120be416c892d03920614038c9c50a36274a01bc0150d0a122485484a909f61abc16b8567072208fc33c802900323f42016c0330bd201740098685002a12a4a19802b0c1600b42b18567072200641778d0325d900b6000809d0066017404c81b10026148408482d9059a10dc01694cd125a0722016c685002a12a4a19848905f200b4195943e8067004c27b8013002a1224342803309f61abc1668821086d00ce00980150bbe1a1424488110126000404e817d0816017485485ab013206c42549433005617ec30580330f161aac417882b10421e9412085f703820ba4a8c8517064e0d5c06784fd00e20b5401a82f9006e03dc29594770632061404f40939cfe03c4083403380ba027404c80010362004c290810904f200cc223809f030a2cf429380b680bb0274009801509521a1427b805d0bd207dc086856d0ace1aa41c8405d80ba024a04ec0130d0a037c31d809d25e2)))) (q (q (ReplayFast.packedGroup 6 0x1a0c13e808d0022214a012c04d068a1a0c03383ad01320e14044804d0226001c1e18003062251b41df86bb07ae00e4012827d054a02344ac885b10a621640c18845225222249a88255014e031c1d494e10001029e08981830112013403383ad000e0f0c04c8385283a04fc1dd852b091a026c3e181750aea125ca0a40998226026405a83ac81330d141eb804d01320f0c0018311022651b41df806b095e029c1db80390d0609f40f8808d10a6216444e888904e20a945b680b0814f013408981a7016a0eb4a3683bf12b20d141528683004b0f5c01c80250afa0c4204cc0890226001c1d68067816a044a01bc311075e00dc125820680c700b41428344809b0e4c4b08113008302a4316814a801704841a2867f10de21440898393096a0b041e683cf06ca252ca0582730dba002c00781f308de01dc1b4811906860f2c1f3812500c60efa012c00307860224089800707260d1414283d70072022c42b886f10a2216c46488450582006c1da8041070a109c5488017004a01541b2940b2692003c1f6828f09de0132020c3d700060f0c00d83b5068a0a1401c808b10b6232402083672691010600183c307ae006c1da80390112022c089800707260d14142885b23ba0fb47a683c3068a19fc08982c1074e36049248091035a019c37992370411006e01c80890116214c894885b108a044c0038393068a0b046c0921722321a2c002838500360fb4147920b04ae097c8da401b822612d404a8027014e23341dd40058226109c035943880070f5c00a834500060fb402083b5000a0edc2fa8000800b0a048fd885710de2144429912910b621140898015072651b41df806b095e1a0c14983a71b020b941c280050132060c05882a504e209cc005800f03de0d940a9801b019a013602683a881330a04025c25d23f5010602583d702260d1400183ed050247ec42c8889002a51b41df83a71b0201041d4934d000212bc1498085091a10cca478caa80830fcc04c4003822606ec00a839328da0efc03583a71b02000c037848d0f86166c02c838500820ea409e83b500fa0edc054853b280615d44ac8597097904f60898015072651b41df85f5076e16e4a2d849f0765000e00a8bd900030004001413b8002119a09cc00104d504de0008f6a825f000443f412b80023d72093c001026d0496000915c8247000467c411f8002381a08dc0011c11045e0008cf6822700041d54111800233d2086c0011ebd042e0008df0821300047bb4107800237f2081c0011c0104060008df881ff000463a40fb800231da07bc0011edd03d60008df481e700046f940f18002373a077c0011da503ae0008f5481cf00047be40e580023e42071c0011f1d037e0008dfa81b300047b140d18002380a067c0011bdd03260008df68177000470240b780023e2a057c0011c1502960008f868147000463940a1800233ca04fc00105ed02760008c70813714ec16f40998ba2347204acdbb269e0412049c093160a2f9c28f8be08127024c581851317c9024e28385051611020eab9937a80fb1f4c24f85bf26d901e613e936280e7000444791dd0c0a19fc0f89303270a1a74a0586a104160d0c1ea82310ee61cbc1298891112622a44759323056d015e8f288591112015a038c00100de0bdc1eb814b00e2103c19a9155005d01c600080b305ed01be0008015000501b6012936924b101a60008f6680c300047c4405f80023e0a02ec0011f19016e00083390172380202cc71d0e1e183c35b404d807604849b58368808312340ba819f0f864e3a001c0030756113c17b400388a202cc001804d005e113c1c98007078500be75680070711000e4b08405005e010405a804d0b8a125c001839d09a6016414b81d307ad0166098806b03022bbc57685e709c2069c213928102dd000e017804d092e171405a813123ca21642278889038e060c1cd8059089e137c00184bb02962c0c576827d19860c4202cc3ed03022b9c1408344809b02d421e402f880a010405a807b009a0cd41c48059292600ba02cc0cd00d60164a5a81a7084e23d41f183d7015617ec23d4059866a0e2403d802f87b214b4017404d8082033401c804d0b8a04a48f2885b10b2113c4228889038e060c1cd8959054a01648f7815307da0d941a283930d060a0413940598a56087c457404d816a10ea020c0b500b601041f0839907ca0164ac085c509a600ec09d4041809a0e7419a835509a6049402085c50275016e2028961016a016c19a83550a663d441eb405b816a016c0528297007201ac0428533087617148f281290286113ca3b885b10a621641f8878b108a44a444481c70306256435882a505720d141c9868300ba0d94a4a92b680bb0f141e08c6301e603ac0fa405b816a05f402e85ab014a0fb401c853300b647940a1885328ee44a41c7838324f6060c1cd895916a60af48b6405d87da017464883750b8a04a414080b716b2060c1cd405d87da00e4299805b0b8a04a40a1947715de0e0ca2b916d16ed016e1f683e9198e36ec108836705020a94181895905262b6a017c49f069e1a0c01783d680af171491740119aae004469f4003800603ea026c039014a022c22788571a0e0ea2024c4cf0d9100fe25692b90067236401184ad11b218b4026801700da10ac15d87df05a219dcaa483630aad004e04384a90026121c2a0868505f1) (ReplayFast.packedGroup 6 0xfc07186e30cfa0cfc07280612af213d43f082650679006e24380a50b8a0444244805d08da11a49498b190abe018480591590d2616940878b24801f029403485c5164e04441938325001e4a4c9c0855f00c206cc072400f814a01a42e2811109a6146c0758b29007e1d8c07186e301c9002e0058487014a134c07584cd0246044424580ef0912017425f8469023a003c0ee806901be515c91483f10886017c008836306be006c012c03f08b202da00dc1230222038c37186e101ca02dc41d86790cee20e4968873d0be21ddc9a24011a8ae04d4994895c801f12fc05f851b0a062e6c8388b948017121c05284bf001e004428d8503188e310400581dd20e1004600785c500d20774005400f8a2a0aaa005c5151731002657880751691001e0dd809f000e02cc01780090005001e038809f000e0fb40dd8297069e002c1878003001e1334059870507ca17ec03c400f8376000c005830f07ea001c1f68071069e12343e18a07001e0cdc98785fb0b0e036c1ce83e509aa01e2007c071091a001c1f6800b061e027c00a8899069e12bc14b8389010a1fc400780b302ea53841f283d903b209f45af400f80e2123400383ed0f86281c1aa81bb0006002c1878015069e0a5c1c4839d00fa0f6404d8177092e04c41f284d504fa2c0a005c071000e0fb45ec835103761134001400783760df4003807107fa027c1fa830f000602cc1f280452812216c42988452252002c7568015091a0a4c44c834f095e01ac04a83550a82030400f8689089a0d4430995472a3a097ca718cab16461ef49c18bf52b4a2c4cad1833728e6139c056400b813e02cc347802f00822582003c00700e100260ff8c64800f001c7568289013e0d3c0f8867f0016100c13a884510b6002402194c88017001c7568289013e07ec1be81bb00160584076858900060a8c904860516b5002e2a0834f000e3ab4144809f03f60df40dd849702620e740f682f5008e0f9401782a3299212d457e885b29be0c4c5c388450126045438890490cc5001e1fa809f07fa07ec1be81bb091a001c2a08899095e01ac060801f092e04c41ce834f035e0bd413d83e500160f6447a842715fa0b4c15e948102320852005c67b04f607c4023837d0376020442d885710b22114437888904ea501c36783650186060c62a814e800f027c1aa834f000e002605983e4800f00541088388800b000c227809e8007000c01282fc800700241888003022602141d38d81000a0d14140828507da0f0ca3683bf095e01bc02c8213068e185c3cd4005875a001c1eb8039000a0e4c00184cd022647ec42d8857108a21bc91685550186003c1c2800b077601941db8547034e054c1b2801a80170f5c01c83ad000e47ec42b812100061334437922d01c215541c2800f01862164444885b108a00141c9854100160fb4008801b9eca0d12008c3650349002e0b3834526624f32003c3a900160fb41d68089000a0e4c00483110006044c04283a71b0251b400383bf078612bc00084d909b601641a3400b80120c4402883ad07ae00141c98003099a044ca3683bf095e01ac1a28683050247ec42d885310b22114894888900160a940588183020a0e140088427077601941db400b9ae209c40968384800b00b40048311000613340898085075a0e9c6c083d7068a002c002901905fa0a1401c808d10b6215c42c884510de222400d83850aaa0ea40ba84d909b6014490f81292466110c1db83bf062e01ac2b7802701d20a3c57340279aaa00d439181ef0a12182200dc4cd02ce00441d4922d0186003c0184011822629346b6818324620eda002c11301660eec00283850a6600b41a28003099a0eb417e8285214900161dd83d7000613341d68113058202cc17e806300ca00141db400b822602cc1a2802d07da0a0c1eb80090622000c26683ad02260bf48fd885b10b2232444488a50582002c1da951b07e64d241dd836504aa019c54883a9076e048432c400b82260b041f68345005a0a0c1eb91fb10a644a442d884510ae00e425a86bb099a006c1db806505ca0eec1c285410022060c52680b10752008c0058152802300b4141804b07ad00261a2811307ae00f400883850012211442d80b328960bf2008c3d7007a000c26683ad00220ea4090932510e2216401282fd04fa47ea008c11307ae00f40fd8003099a0eb405982fd04fa004439283ba80230bf408983d723f62164444885710a2216c4478085074e3604094844324660efc1db84af0a7600441c980070786166424682f88023044c1eb802d012200da004c11303e2009c00184cd075a00241d480b329260bf41db827d00ca0eec5b5836528164fec008400987ae00f40f88027000613341d683cd079e048401282fd04fa023442b885910a221bc444922d01c2030c00480c505e601dc123804d0776059c3e793cd03060d940e293fb025e09ba026c0d70a9e137a013c113004e02cc17e4027875a0fb402683bb02260f5c00184cd050e47ec032885b10a60edc4229129068a026401682c1000a009c1c24099800201361eb83ed000613341d6802505fa0a1c8fd885b108a01341d483ed068a07c4033940b0ae20042033c36516d60952026c28702d9009605981128007044c059800305f90046016839280070f5c01c80890226013404c838500ce0eb400383c300060c4401283b7068a)) (q (ReplayFast.packedGroup 6 0x1c0258009089e017a004c0050a9e013400084ab001e001c01c854f040600ac09b808b10b6215c4228851006200bc0108017002210b402a800880230d940318203001e12ac95c8137250e13c400d80112371005e042907900c612ac95c92870912005c00c801c8043021483c806309564ae49438489004600a400ec4bd086613c48dc801a8013001c101800f09564ae401581370072153c045885b108a215c46f8031005e0d940318859114a4a1c2d580090bf600448dc8645099a157c21180f7010e039a008d079091212ac04286890866151400e802102fa12f44c6859527f90026003800f010a153c83c803706ca018c01c808b10ae214410192870b561224255801b085610b431580210866003c0038039010a153c0458859114a002426684df1ef61564358852b05ae19e463692ef01f22b040c180568013003c0038039010a153c045885710a212ac95c86450e4600cc33c92ef0e6a1d8435886af00220b647e8818102520564004922915e6203c1dc4033848a48fa00dc365010a41e4031800f09564ae41019287000e00e427884f50b2a165c2c7806d0a4a006c0b78ac1025600d40198055085204a43958674806b19e46a882d105b60fba019c00725de41c407e812900a603544af8034805f4fec017401b878e054400d402b852e12ac95c8203250e41e424480850072018c227806901ee0424045812902861a0c13e885b10ae0fc44228851252e0a9416e824523b201dc2fd8055266e13c425e401f800e005622c844f016d004e2278007802a001c75680b9023d001e00a805100260f94003849b00cd004e05c806f007e0104081806f006601bc209809f0082040c05f8067090e004c028800f00560344021878b009210d4083863b012e007c92a8a07050a05d403a81a1239a033a024c06701a202bc2df811b00f219f424f86e3009215040b38ba7259e511c5bc404980ce0144007807b00ea068429c959c808702bc028800f008a010c08d867d0dc6479c14280c880870144007804500de0104009837d0c7e00ac21a9409020e216c31d862d23ba211400f867b050a1a8403985fb01ea097c33a404180de0144007804100ce00ac068852d1ea10106028800f002a0222009c051001e0404146802b01a2027c00a806f008a0224033849910b621648ee88c911122294a3f8103006602bc03e83f3269216fc08d80c906ce01d40e78013027100ce04f8a39094a0102015c0510086003c00f82850056046c0428067000e01bc022944310b621648ee88a52b22040c87380af0bb6133c05585c52386013c2af869317d203d414781008057021403380070172028c07d808500ce001c015804900de10d42268107006602ea024c08500ce5644003402b810a019c02485d100a2003c00f8285000e033c0159591020501260428067000e129c02180af28de010c0578051001e007c142867f010a019c00385db0fba129c237848700161b74081940905a6216c42c883723ba22943c585c502fd010e04280670172001a00fc34f0172032200ac01f00ce001c05c801f00ce001c00a80f500de080c01f401f817e02d404f4015802a001c0494015802a02e408d806f003e010c02d804901a201ac14e80c8809301ac244808500ce0074a9480750b56032a021c0b9003e408c037801500d6046c0809591017e034403380c9288a215c437841300f6214c119885b108a223c24f80ff013a1a0c16495010ae2213c03a82ad05520d9429a80dd16d6033a00fc06f0826122400a8477090619ec00f805b017201ac08d80c9017e09f421a806727da564451c810701a2076403c9443093e214c18d80752aa6033c098813909aa2c7c2b48af4803f02e4037867b08ee0054035809d01fe046c064827d27da02fc03f944300ce0ab442d8859053a211445280d127f6176c05792350156133c9c9951b0b0a14bc30385fd118d005600a84ff009202bc03580430d0a02fc033801f0202408c14b80910205007e00a84ff017e019c0358049015e0c8c24a8685011e511408188592b22007c44480d103421b02024c4f7002a13fc03584950d0a204408085db0bbe0344081804900dd024e0428066812314843c594750b96472ca0b80d106fe01d2047d4450326172c3ca885901a222941bf941700e9021e422888f03e252aa00ec087003902360059528810b02fc0424089823e17740374045808a00e4037405d823e113c02e4085816a020e04f8081889e044a03ec0af032e040203cc0af01a21f4c08d4075800e02e40854071830e020a037c3d70172037a035c00501e1019e19a80b901e5019604791430de9018e05c813302210166002800e80a302cc002404d8236113c071404b81a2011e2278060808310d4083403f889a02ea002c0bd0112106c002403d889e03aa01bc44f00d100c6064844f021100be22780f6805b060ca6786ac804f113c052401ba2b255240878678801f03bc22780f0801702fc00d8061001e122c0778487014a122402e84bf00d2171400580690b8a11b423480df23ca015c0a1885903060fc445285a52702157c838893f01c9006e007848b01de121c05285ad00160d6401c80de801f02fc24380a500d2171424580ef00f6048c088848900ba12fc23480df23ca04a402b814310a62164593897503060fc4452813b088602dc02f800f0036134c28180eb1642) (q (ReplayFast.packedGroup 4 0x4c40048007001a003c00b844f010600142ed84a7002a137c008812901ca134c0a18443163625ac401805f0016034c58f4017810a04c4003800d002a137c00980110252553a006c03d000d00160098015014a01842d6852d01d6005400680052836003a00ac0130022001c22780eb002a001c02c803b00c206ec041844300e2022c02f810d10b212942a0888914721b3c90780e503060fcc0738167029a00b48724015ab22020a006c127014a134c0754009800e020400080072b22009a000c54f0002001c0068009008e001c22780e50bb60232004c04d0012001c002800f0072005c14280150116216c42c91dd114a3f8c9c084210211005e02680090dc61e4433e8007000a449c0074015810a0362008c08500d100360268009000a003c003854f0002113c8f28859114a0034227852d007216b464680e70b0202fc01b906100ae4ad407594ad0d59003603d867d23ca214c19f8417001a106442c88a510ae214405081170a9e000401c80f7051602fc01b812900ae4ad403280770322062c268878f048e2302004c007002a153c0008007089e0024003804d000a003c02e844300be4a1c2d6852d0b0200e42a780bf040617a401b80f70fe2022c02b814310b60d64a3b8187108a1344084854d04fa00ba004c05d0012110c0034009803e) (ReplayFast.packedGroup 2 0x10172021400980028003004c0008083017a003c02280bf0106001c0029591008d0016034800501061604221805f094a554c086808b234a48ca000c009000202fc04140018a9e001404180130222001c0008443004a017a002c015000a00260138006800b020c05e8005010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33978 : (runProg 6 (evenMask 217) (s33978,get4 s33978 0) p33978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h36 h38 h44 h68 h72 h85 h88 h98 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3272,Z7374,(R u1 Z3 1)⟩,⟨Z898,Z4328,Z898,Z898⟩,⟨(R u88 Z1643 88),Z5590,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2554,(R Z6742 u68 68),Z2554,Z2554⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3449,(R (R Z7592 u85 85) u98 98),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1103,Z4600,Z1103,Z1103⟩,⟨(R u101 Z1902 101),(R Z5969 u68 68),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2714 37),(R Z6835 u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z510,Z3742,Z7813,Z510⟩,⟨Z1347,Z4955,Z1347,Z1347⟩,⟨(R u44 Z2224 44),Z6145,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2918 57),Z6943,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z723,Z4110,Z723,Z723⟩,⟨Z1502,(R Z5139 u14 14),Z1502,Z1502⟩,⟨Z2382,(R Z6538 u98 98),Z2382,Z2382⟩,⟨(R u121 Z3143 121),Z7127,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3293,(R Z7434 u98 98),(R u65 Z24 65)⟩,⟨Z929,Z4396,Z929,Z929⟩,⟨(R u36 Z1726 36),Z5723,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2593 u98 98),(R Z6762 u68 68),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z323 u8 8),Z3521,(R Z7692 u98 98),(R Z323 u8 8)⟩,⟨Z1141,Z4650,Z1141,Z1141⟩,⟨(R u37 Z1973 37),(R Z5998 u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2778 u38 38),(R Z6853 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z576,Z3816,Z576,Z576⟩,⟨(R u91 Z1378 91),Z5029,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6249,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2944 121),(R Z6992 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z761,(R Z4156 u14 14),Z761,Z761⟩,⟨Z1532,(R (R Z5179 u14 14) u120 120),Z1532,Z1532⟩,⟨Z2427,(R Z6564 u98 98),Z2427,Z2427⟩,⟨Z3182,Z7186,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,Z7481,(R u1 Z40 1)⟩,⟨(R u91 Z980 91),Z4460,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5819 u120 120),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2648,(R Z6784 u68 68),Z2648,Z2648⟩⟩,⟨⟨(R u72 (R Z401 u68 68) 72),Z3579,(R Z7746 u98 98),(R u72 (R Z401 u68 68) 72)⟩,⟨(R u88 Z1184 88),Z4686,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2058 u100 100) u120 120),(R Z6026 u68 68),(R (R Z2058 u100 100) u120 120),(R (R Z2058 u100 100) u120 120)⟩,⟨Z2811,(R Z6876 u68 68),Z2811,Z2811⟩⟩,⟨⟨(R Z642 u14 14),Z3864,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u27 Z1395 27),(R Z5073 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),Z6325,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2979 121),Z7015,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z787,Z4206,Z787,Z787⟩,⟨Z1548,Z5340,Z1548,Z1548⟩,⟨(R u44 Z2446 44),Z6657,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3203,(R Z7254 u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3384,(R Z7527 u98 98),(R u1 Z101 1)⟩,⟨Z1030,Z4526,Z1030,Z1030⟩,⟨(R u37 Z1882 37),Z5872,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u36 Z2664 36),(R Z6804 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z482 u14 14),Z3637,Z7770,(R Z482 u14 14)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4728,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2166 u108 108),Z6093,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2860,Z6911,Z2860,Z2860⟩⟩,⟨⟨Z704,(R Z4052 u14 14),Z704,Z704⟩,⟨(R u91 Z1429 91),(R Z5102 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2356,(R (R Z6411 u85 85) u98 98),Z2356,Z2356⟩,⟨Z3093,Z7060,Z3093,Z3093⟩⟩,⟨⟨Z816,Z4272,Z816,Z816⟩,⟨(R u91 Z1586 91),Z5473,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2477,(R Z6723 u68 68),Z2477,Z2477⟩,⟨Z3247,(R Z7324 u85 85),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3276,Z7386,(R u1 Z9 1)⟩,⟨Z907,Z4348,Z907,Z907⟩,⟨(R u88 Z1649 88),Z5595,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2563,(R Z6746 u68 68),Z2563,Z2563⟩⟩,⟨⟨Z247,Z3472,(R (R Z7596 u85 85) u98 98),Z247⟩,⟨Z1113,Z4616,Z1113,Z1113⟩,⟨(R u101 Z1934 101),(R Z5976 u68 68),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u101 Z2734 101),(R (R Z6839 u68 68) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3747,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1353,Z4963,Z1353,Z1353⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6174,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z2929 57),Z6951,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z729,(R Z4124 u14 14),Z729,Z729⟩,⟨Z1509,(R Z5147 u14 14),Z1509,Z1509⟩,⟨Z2404,(R Z6548 u98 98),Z2404,Z2404⟩,⟨Z3155,(R Z7132 u98 98),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3300,(R Z7447 u98 98),(R u65 Z28 65)⟩,⟨Z933,(R Z4408 u120 120),Z933,Z933⟩,⟨Z1811,Z5735,Z1811,Z1811⟩,⟨Z2621,(R (R Z6769 u68 68) u98 98),Z2621,Z2621⟩⟩,⟨⟨(R u72 Z332 72),Z3536,(R Z7696 u98 98),(R u72 Z332 72)⟩,⟨Z1161,(R Z4660 u120 120),Z1161,Z1161⟩,⟨(R u101 Z1987 101),(R Z6006 u68 68),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2796,(R Z6858 u68 68),Z2796,Z2796⟩⟩,⟨⟨(R u44 Z583 44),Z3828,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1382 91),Z5039,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2246 44),Z6261,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z2949 57),(R Z6997 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z766,(R Z4166 u14 14),Z766,Z766⟩,⟨Z1536,(R Z5190 u14 14),Z1536,Z1536⟩,⟨Z2434,Z6572,Z2434,Z2434⟩,⟨Z3188,(R Z7202 u85 85),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R Z7492 u85 85),(R u1 Z44 1)⟩,⟨Z1003,Z4480,Z1003,Z1003⟩,⟨(R u36 Z1830 36),(R Z5848 u120 120),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2652,(R Z6789 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z417 1),Z3603,(R Z7756 u98 98),(R u1 Z417 1)⟩,⟨(R u88 Z1228 88),(R Z4696 u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u121 Z2106 121),Z6038,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2824,(R Z6880 u68 68),Z2824,Z2824⟩⟩,⟨⟨Z648,Z3874,Z648,Z648⟩,⟨(R u27 Z1399 27),(R (R Z5084 u14 14) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),(R Z6349 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7027,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z800 u14 14),Z4222,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨Z1552,(R Z5404 u120 120),Z1552,Z1552⟩,⟨Z2450,Z6686,Z2450,Z2450⟩,⟨Z3207,Z7266,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3390,Z7540,(R u65 Z126 65)⟩,⟨Z1046,Z4532,Z1046,Z1046⟩,⟨(R u101 Z1889 101),Z5922,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2675,(R (R Z6809 u68 68) u85 85),Z2675,Z2675⟩⟩,⟨⟨Z489,Z3663,Z7788,Z489⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4908 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z6102,Z2170,Z2170⟩,⟨Z2865,Z6923,Z2865,Z2865⟩⟩,⟨⟨Z709,Z4080,Z709,Z709⟩,⟨Z1469,(R Z5118 u14 14),Z1469,Z1469⟩,⟨Z2368,(R Z6425 u85 85),Z2368,Z2368⟩,⟨(R Z3101 u108 108),Z7074,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u72 Z820 72),Z4290,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u91 Z1596 91),(R Z5490 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2484 u108 108),(R Z6728 u68 68),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3259,(R Z7354 u98 98),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3280,(R Z7398 u85 85),(R u1 Z16 1)⟩,⟨Z914,Z4364,Z914,Z914⟩,⟨Z1659,(R Z5634 u120 120),Z1659,Z1659⟩,⟨Z2578,(R (R Z6751 u68 68) u85 85),Z2578,Z2578⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3508,(R Z7609 u85 85),(R (R Z272 u14 14) u38 38)⟩,⟨(R u88 Z1133 88),Z4626,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u101 Z1941 101),(R Z5986 u68 68),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2755,(R (R Z6844 u68 68) u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u91 Z548 91),Z3754,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1357,Z4982,Z1357,Z1357⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6194 u98 98),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2933 121),(R (R Z6961 u85 85) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z734,(R Z4132 u14 14),Z734,Z734⟩,⟨Z1518,(R (R Z5161 u14 14) u120 120),Z1518,Z1518⟩,⟨Z2411,(R Z6554 u98 98),Z2411,Z2411⟩,⟨Z3172,(R Z7136 u98 98),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3309,(R Z7451 u98 98),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z4424,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1817,(R Z5748 u120 120),Z1817,Z1817⟩,⟨Z2630,(R Z6774 u68 68),Z2630,Z2630⟩⟩,⟨⟨Z352,Z3563,(R Z7737 u98 98),Z352⟩,⟨Z1167,Z4671,Z1167,Z1167⟩,⟨(R u101 Z1998 101),(R Z6014 u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2801 u120 120),(R Z6862 u68 68),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3835,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1387 91),(R Z5061 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2284 37),Z6289,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2955 57),Z7001,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z772,(R (R Z4175 u14 14) u120 120),Z772,Z772⟩,⟨Z1540,Z5221,Z1540,Z1540⟩,⟨Z2438,Z6593,Z2438,Z2438⟩,⟨Z3195,(R (R Z7217 u85 85) u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3353,(R Z7500 u85 85),(R u65 Z69 65)⟩,⟨Z1013,Z4496,Z1013,Z1013⟩,⟨(R u36 Z1834 36),Z5852,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2656,(R Z6795 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z443 65),Z3615,(R Z7760 u98 98),(R u65 Z443 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z4710 u120 120),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u44 Z2129 44),Z6058,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2832,Z6887,Z2832,Z2832⟩⟩,⟨⟨Z669,Z3881,Z669,Z669⟩,⟨(R u27 Z1403 27),(R Z5089 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2332,Z6365,Z2332,Z2332⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7034,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u72 Z805 72),Z4232,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u27 Z1559 27),(R Z5412 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2454 44),(R Z6714 u68 68),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3211,Z7280,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3417,Z7564,(R Z139 u68 68)⟩,⟨Z1065,Z4542,Z1065,Z1065⟩,⟨(R u101 Z1893 101),(R Z5957 u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6814 u68 68) u85 85),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z501,Z3689,Z7794,Z501⟩,⟨Z1307,(R (R Z4917 u14 14) u120 120),Z1307,Z1307⟩,⟨Z2207,Z6125,Z2207,Z2207⟩,⟨Z2873,Z6930,Z2873,Z2873⟩⟩,⟨⟨Z714,Z4092,Z714,Z714⟩,⟨Z1483,(R Z5125 u14 14),Z1483,Z1483⟩,⟨Z2373,Z6497,Z2373,Z2373⟩,⟨(R u57 Z3106 57),Z7087,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u1 Z836 1),Z4304,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1606,(R Z5503 u120 120),Z1606,Z1606⟩,⟨(R u121 Z2516 121),(R Z6732 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3264,(R Z7359 u98 98),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3284,(R Z7412 u85 85),(R u65 Z20 65)⟩,⟨Z924,Z4376,Z924,Z924⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5661,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2588 u98 98),(R Z6758 u68 68),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z300,Z3514,(R Z7631 u85 85),Z300⟩,⟨(R u88 Z1137 88),Z4638,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u37 Z1961 37),(R Z5994 u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2771,(R Z6848 u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z557 91),Z3782,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1367 27),Z5022,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u44 Z2236 44),Z6214,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2940 121),(R Z6969 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z754,(R Z4144 u14 14),Z754,Z754⟩,⟨(R Z1526 u14 14),(R (R Z5174 u14 14) u120 120),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2416,(R Z6560 u98 98),Z2416,Z2416⟩,⟨Z3178,Z7150,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3315 u120 120),Z7466,(R u1 Z36 1)⟩,⟨(R u91 Z971 91),Z4446,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 Z1822 36),Z5752,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2642,(R Z6779 u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3570,(R Z7742 u98 98),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1180 88),(R Z4678 u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u36 Z2028 36),(R Z6020 u68 68),(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R Z2805 u120 120),(R Z6872 u68 68),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,⟨(R u91 Z1391 91),(R Z5067 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),(R Z6310 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2975 121),Z7010,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z776,(R Z4182 u14 14),Z776,Z776⟩,⟨Z1544,(R Z5294 u120 120),Z1544,Z1544⟩,⟨(R u44 Z2442 44),Z6612,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3199,(R Z7249 u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3376,(R Z7522 u98 98),(R u1 Z90 1)⟩,⟨Z1019,Z4512,Z1019,Z1019⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5863 u120 120),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2660,(R Z6800 u68 68),Z2660,Z2660⟩⟩,⟨⟨Z462,Z3620,(R Z7764 u98 98),Z462⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z4720 u120 120),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2150,Z6078,Z2150,Z2150⟩,⟨(R Z2854 u120 120),Z6897,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z700,Z3891,Z700,Z700⟩,⟨(R u91 Z1424 91),(R Z5095 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2351 u14 14) u38 38),Z6393,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3052,Z7047,Z3052,Z3052⟩⟩,⟨⟨(R u72 Z811 72),Z4256,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1571 27),Z5443,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2465,(R (R Z6718 u68 68) u85 85),Z2465,Z2465⟩,⟨Z3239,(R Z7307 u85 85),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z194,Z3443,(R Z7587 u85 85),Z194⟩,⟨Z1095,Z4552,Z1095,Z1095⟩,⟨(R u101 Z1897 101),(R Z5961 u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6830 u68 68),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z506,Z3694,Z7807,Z506⟩,⟨Z1330,Z4929,Z1330,Z1330⟩,⟨(R Z2219 u108 108),(R Z6132 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2884 u24 24),(R Z6936 u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z718,Z4098,Z718,Z718⟩,⟨(R Z1498 u85 85),(R (R Z5134 u14 14) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2378,(R Z6534 u98 98),Z2378,Z2378⟩,⟨(R u121 Z3136 121),(R Z7099 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4318,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1631 u24 24),Z5525,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2537,(R Z6737 u68 68),Z2537,Z2537⟩,⟨Z3268,Z7364,Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3273,Z7375,(R u1 Z5 1)⟩,⟨Z901,Z4336,Z901,Z901⟩,⟨(R u88 Z1646 88),Z5591,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2557,(R Z6743 u68 68),Z2557,Z2557⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3469,(R (R Z7593 u85 85) u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1104,Z4604,Z1104,Z1104⟩,⟨(R u101 Z1903 101),(R Z5970 u68 68),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 Z2716 37),(R Z6836 u68 68),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z511,Z3743,Z7836,Z511⟩,⟨Z1348,Z4957,Z1348,Z1348⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6153,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u57 Z2925 57),Z6944,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z724,Z4112,Z724,Z724⟩,⟨Z1504,(R Z5141 u14 14),Z1504,Z1504⟩,⟨Z2392,(R Z6539 u98 98),Z2392,Z2392⟩,⟨(R u121 Z3144 121),(R Z7128 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3294,Z7441,(R u65 Z25 65)⟩,⟨Z930,Z4398,Z930,Z930⟩,⟨(R Z1737 u38 38),Z5724,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,(R Z6764 u68 68),Z2594,Z2594⟩⟩,⟨⟨(R Z324 u8 8),Z3522,(R Z7693 u98 98),(R Z324 u8 8)⟩,⟨(R Z1146 u85 85),Z4652,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1974 37),(R Z5999 u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2784,(R Z6854 u68 68),Z2784,Z2784⟩⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,⟨(R u91 Z1379 91),Z5033,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6254 u98 98),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2945 121),(R Z6993 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z763,(R Z4158 u14 14),Z763,Z763⟩,⟨Z1533,(R (R Z5187 u14 14) u120 120),Z1533,Z1533⟩,⟨Z2429,Z6569,Z2429,Z2429⟩,⟨Z3184,(R Z7192 u98 98),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,Z7482,(R u1 Z41 1)⟩,⟨Z985,Z4464,Z985,Z985⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5820,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2649,(R Z6785 u68 68),Z2649,Z2649⟩⟩,⟨⟨Z406,Z3589,(R Z7747 u98 98),Z406⟩,⟨Z1193,Z4688,Z1193,Z1193⟩,⟨(R u121 Z2093 121),(R Z6027 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2813,(R Z6877 u68 68),Z2813,Z2813⟩⟩,⟨⟨(R Z643 u14 14),Z3866,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u27 Z1396 27),(R Z5075 u14 14),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),Z6333,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),Z7022,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z796,Z4210,Z796,Z796⟩,⟨Z1549,(R Z5399 u120 120),Z1549,Z1549⟩,⟨(R u44 Z2447 44),Z6665,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3204,(R Z7255 u98 98),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3385,(R Z7528 u98 98),(R u1 Z103 1)⟩,⟨(R u88 Z1033 88),Z4527,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z1883 37),(R Z5874 u68 68),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2665,(R Z6805 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R Z484 u14 14),Z3639,Z7771,(R Z484 u14 14)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4732,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6094,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2861,Z6915,Z2861,Z2861⟩⟩,⟨⟨Z705,Z4054,Z705,Z705⟩,⟨(R u91 Z1430 91),(R Z5108 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2358,(R (R Z6412 u85 85) u98 98),Z2358,Z2358⟩,⟨Z3096,(R Z7069 u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u72 Z817 72),Z4280,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1590 91),Z5474,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2481,(R Z6725 u68 68),Z2481,Z2481⟩,⟨Z3251,(R Z7329 u85 85),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3277,Z7388,(R u1 Z10 1)⟩,⟨Z908,Z4352,Z908,Z908⟩,⟨(R u88 Z1650 88),Z5596,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2568,(R Z6747 u68 68),Z2568,Z2568⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3475,(R Z7602 u85 85),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1114,Z4618,Z1114,Z1114⟩,⟨(R u101 Z1935 101),(R (R Z5977 u68 68) u85 85),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u101 Z2738 101),(R (R Z6840 u68 68) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z534,Z3749,Z534,Z534⟩,⟨Z1354,Z4964,Z1354,Z1354⟩,⟨(R u44 Z2229 44),Z6177,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2930 121),Z6953,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z731,(R Z4128 u14 14),Z731,Z731⟩,⟨Z1511,(R Z5157 u14 14),Z1511,Z1511⟩,⟨Z2406,(R Z6550 u98 98),Z2406,Z2406⟩,⟨Z3158,(R Z7133 u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3302,(R Z7448 u98 98),(R u65 Z29 65)⟩,⟨Z934,Z4412,Z934,Z934⟩,⟨(R Z1812 u100 100),Z5736,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2623,(R Z6770 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u72 Z334 72),Z3538,(R Z7733 u98 98),(R u72 Z334 72)⟩,⟨Z1162,Z4664,Z1162,Z1162⟩,⟨(R u101 Z1995 101),(R Z6009 u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2797,(R Z6859 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z592,Z3829,Z592,Z592⟩,⟨(R u91 Z1383 91),Z5041,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,Z6273,Z2276,Z2276⟩,⟨(R u57 Z2950 57),(R Z6998 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z768,(R Z4168 u14 14),Z768,Z768⟩,⟨Z1537,(R Z5191 u14 14),Z1537,Z1537⟩,⟨Z2435,Z6584,Z2435,Z2435⟩,⟨Z3192,Z7204,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,(R Z7493 u85 85),(R u1 Z45 1)⟩,⟨Z1005,Z4488,Z1005,Z1005⟩,⟨(R u36 Z1831 36),(R Z5849 u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2653 36),(R Z6790 u68 68),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3604,(R Z7757 u98 98),(R u65 Z434 65)⟩,⟨(R u88 Z1229 88),Z4700,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2112,Z6042,Z2112,Z2112⟩,⟨Z2827,(R Z6881 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z665,Z3875,Z665,Z665⟩,⟨(R u27 Z1400 27),(R Z5085 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),Z6357,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7029,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4226,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1553,Z5405,Z1553,Z1553⟩,⟨Z2451,Z6693,Z2451,Z2451⟩,⟨Z3208,Z7267,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,Z7541,(R u65 Z127 65)⟩,⟨Z1051,Z4536,Z1051,Z1051⟩,⟨(R u101 Z1890 101),Z5938,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2677,(R (R Z6810 u68 68) u85 85),Z2677,Z2677⟩⟩,⟨⟨Z491,Z3666,Z7789,Z491⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4910 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2175 44),Z6105,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2867,Z6924,Z2867,Z2867⟩⟩,⟨⟨Z710,Z4086,Z710,Z710⟩,⟨Z1470,(R Z5121 u14 14),Z1470,Z1470⟩,⟨Z2369,(R Z6433 u85 85),Z2369,Z2369⟩,⟨(R Z3102 u108 108),(R Z7082 u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u72 Z821 72),Z4292,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u91 Z1597 91),Z5491,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2485,(R Z6729 u68 68),Z2485,Z2485⟩,⟨Z3260,(R Z7356 u98 98),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3281,(R Z7401 u98 98),(R u1 Z17 1)⟩,⟨Z918,Z4367,Z918,Z918⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5637,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2580,(R (R Z6754 u68 68) u98 98),Z2580,Z2580⟩⟩,⟨⟨(R u72 Z287 72),Z3509,(R Z7611 u85 85),(R u72 Z287 72)⟩,⟨(R u88 Z1134 88),Z4628,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1958,(R (R Z5990 u68 68) u98 98),Z1958,Z1958⟩,⟨Z2764,(R (R Z6845 u68 68) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z550 91),Z3756,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1358,Z4993,Z1358,Z1358⟩,⟨(R u44 Z2233 44),(R Z6196 u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2934 121),(R Z6963 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z739,(R Z4138 u14 14),Z739,Z739⟩,⟨(R Z1521 u14 14),(R Z5163 u14 14),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2412,(R Z6555 u98 98),Z2412,Z2412⟩,⟨Z3173,Z7146,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3311 u120 120),(R Z7452 u98 98),(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z4428,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u36 Z1819 36),(R Z5749 u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2632,(R Z6775 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3564,(R Z7738 u98 98),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1168,Z4672,Z1168,Z1168⟩,⟨(R u101 Z1999 101),(R Z6016 u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2802 u120 120),(R Z6869 u68 68),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3841,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1388 91),(R Z5062 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2285 37),Z6293,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2956 57),Z7003,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z773,(R (R Z4176 u14 14) u120 120),Z773,Z773⟩,⟨Z1541,Z5257,Z1541,Z1541⟩,⟨Z2439,Z6594,Z2439,Z2439⟩,⟨Z3196,(R Z7219 u85 85),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3372,(R Z7512 u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1014 u24 24),(R Z4500 u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5853 u120 120),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2657 36),(R (R Z6796 u68 68) u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u65 Z450 65),Z3616,(R Z7761 u98 98),(R u65 Z450 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z4712 u120 120),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u44 Z2130 44),(R Z6062 u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2843,(R Z6891 u98 98),Z2843,Z2843⟩⟩,⟨⟨Z670,Z3883,Z670,Z670⟩,⟨(R u91 Z1421 91),(R Z5090 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2335,Z6366,Z2335,Z2335⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7035,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z806,Z4242,Z806,Z806⟩,⟨(R u27 Z1560 27),Z5431,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2455,(R Z6715 u68 68),Z2455,Z2455⟩,⟨Z3219,Z7281,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3420,Z7565,(R u36 Z150 36)⟩,⟨Z1066,Z4544,Z1066,Z1066⟩,⟨(R u101 Z1894 101),(R Z5958 u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2695 u120 120),(R (R Z6815 u68 68) u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z502,Z3690,Z7803,Z502⟩,⟨Z1321,(R Z4919 u14 14),Z1321,Z1321⟩,⟨Z2211,(R Z6129 u98 98),Z2211,Z2211⟩,⟨Z2876,Z6932,Z2876,Z2876⟩⟩,⟨⟨Z715,Z4094,Z715,Z715⟩,⟨(R Z1494 u85 85),(R Z5126 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2374,Z6509,Z2374,Z2374⟩,⟨(R u57 Z3112 57),Z7092,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u1 Z842 1),Z4308,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1622,(R Z5505 u120 120),Z1622,Z1622⟩,⟨(R u121 Z2523 121),(R Z6733 u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3265,(R Z7360 u98 98),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3285,(R (R Z7413 u85 85) u98 98),(R u65 Z21 65)⟩,⟨Z925,Z4380,Z925,Z925⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5689 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2590 u98 98),(R Z6759 u68 68),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z317,Z3515,(R Z7688 u98 98),Z317⟩,⟨Z1138,Z4640,Z1138,Z1138⟩,⟨(R u37 Z1962 37),(R Z5995 u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2774 u38 38),(R Z6850 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z558 91),Z3789,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1368 27),(R Z5025 u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6221,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2941 121),(R Z6970 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z757,(R Z4146 u14 14),Z757,Z757⟩,⟨Z1527,(R Z5175 u14 14),Z1527,Z1527⟩,⟨Z2417,(R Z6561 u98 98),Z2417,Z2417⟩,⟨Z3179,Z7165,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3316 u120 120),Z7467,(R u1 Z37 1)⟩,⟨(R u91 Z973 91),Z4448,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5812 u120 120),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2644,(R (R Z6780 u68 68) u85 85),Z2644,Z2644⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z3572,(R Z7743 u98 98),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u88 Z1181 88),(R Z4680 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6021 u68 68),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2806,(R Z6873 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z634,Z3860,Z634,Z634⟩,⟨(R u91 Z1392 91),(R (R Z5069 u14 14) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),(R Z6312 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),Z7011,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z777,(R Z4184 u14 14),Z777,Z777⟩,⟨Z1545,Z5297,Z1545,Z1545⟩,⟨Z2443,Z6613,Z2443,Z2443⟩,⟨Z3200,(R Z7251 u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,(R Z7523 u98 98),(R u1 Z91 1)⟩,⟨(R u88 Z1022 88),Z4518,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 Z1879 37),(R Z5869 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u36 Z2661 36),(R Z6801 u68 68),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z475,Z3632,(R Z7765 u98 98),Z475⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4722,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2162,Z6082,Z2162,Z2162⟩,⟨(R Z2855 u120 120),Z6899,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z701,Z3946,Z701,Z701⟩,⟨(R u91 Z1426 91),(R Z5096 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z6405 u85 85),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u44 Z3069 44),Z7051,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u72 Z812 72),Z4260,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1580 91),Z5452,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2469,(R Z6720 u68 68),Z2469,Z2469⟩,⟨Z3240,(R Z7310 u98 98),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3445,(R (R Z7588 u85 85) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1100,Z4592,Z1100,Z1100⟩,⟨(R u101 Z1898 101),(R Z5962 u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2700,(R Z6831 u68 68),Z2700,Z2700⟩⟩,⟨⟨Z507,Z3696,Z7808,Z507⟩,⟨Z1331,Z4934,Z1331,Z1331⟩,⟨(R Z2220 u108 108),Z6134,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2885 u24 24),Z6938,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z719,Z4100,Z719,Z719⟩,⟨(R Z1499 u85 85),(R Z5135 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2379,(R Z6535 u98 98),Z2379,Z2379⟩,⟨(R u121 Z3137 121),(R Z7104 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z883,Z4320,Z883,Z883⟩,⟨(R u88 Z1634 88),(R Z5568 u120 120),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2541,(R (R Z6738 u68 68) u98 98),Z2541,Z2541⟩,⟨Z3269,Z7366,Z3269,Z3269⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3274,Z7376,(R u1 Z6 1)⟩,⟨Z904,Z4344,Z904,Z904⟩,⟨(R u88 Z1647 88),Z5592,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2560,(R Z6744 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3470,(R (R Z7594 u85 85) u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1105,(R Z4608 u120 120),Z1105,Z1105⟩,⟨(R u101 Z1904 101),(R Z5973 u68 68),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2729 101),(R Z6837 u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z515 27),Z3745,Z7852,(R u27 Z515 27)⟩,⟨Z1350,Z4958,Z1350,Z1350⟩,⟨(R u44 Z2226 44),Z6161,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2927 57),Z6948,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z726,Z4116,Z726,Z726⟩,⟨Z1505,(R (R Z5144 u14 14) u120 120),Z1505,Z1505⟩,⟨Z2401,(R Z6540 u98 98),Z2401,Z2401⟩,⟨(R u121 Z3149 121),(R Z7129 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3296,(R Z7444 u98 98),(R u65 Z26 65)⟩,⟨Z931,Z4400,Z931,Z931⟩,⟨Z1765,Z5731,Z1765,Z1765⟩,⟨Z2600,(R Z6765 u68 68),Z2600,Z2600⟩⟩,⟨⟨Z326,Z3524,(R Z7694 u98 98),Z326⟩,⟨Z1148,(R Z4657 u120 120),Z1148,Z1148⟩,⟨(R u101 Z1985 101),(R Z6000 u68 68),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2786,(R Z6855 u68 68),Z2786,Z2786⟩⟩,⟨⟨(R u44 Z578 44),Z3824,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1380 91),Z5036,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2242 44),(R Z6256 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2947 57),(R Z6995 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z764,(R Z4160 u14 14),Z764,Z764⟩,⟨Z1534,(R (R Z5188 u14 14) u120 120),Z1534,Z1534⟩,⟨Z2430,Z6570,Z2430,Z2430⟩,⟨Z3186,Z7196,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,(R Z7490 u85 85),(R u1 Z42 1)⟩,⟨Z989,Z4468,Z989,Z989⟩,⟨(R u36 Z1828 36),(R Z5843 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2650 36),(R Z6787 u68 68),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u1 Z408 1),Z3591,(R Z7754 u98 98),(R u1 Z408 1)⟩,⟨Z1194,Z4690,Z1194,Z1194⟩,⟨(R u121 Z2096 121),Z6030,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2814,(R Z6878 u68 68),Z2814,Z2814⟩⟩,⟨⟨Z644,Z3868,Z644,Z644⟩,⟨(R u27 Z1397 27),(R Z5076 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),Z6341,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2981 121),Z7024,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4218,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1550,Z5402,Z1550,Z1550⟩,⟨(R u44 Z2448 44),Z6673,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3205,(R Z7256 u98 98),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z113,Z3386,(R Z7529 u98 98),Z113⟩,⟨(R Z1039 u68 68),Z4528,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1885 37),Z5882,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u36 Z2666 36),(R (R Z6807 u68 68) u85 85),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z485 u14 14),Z3641,Z7772,(R Z485 u14 14)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4904 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2168 u98 98),Z6096,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2862,Z6918,Z2862,Z2862⟩⟩,⟨⟨Z706,Z4062,Z706,Z706⟩,⟨Z1447,(R Z5115 u14 14),Z1447,Z1447⟩,⟨Z2359,(R Z6414 u85 85),Z2359,Z2359⟩,⟨(R Z3099 u108 108),Z7071,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u72 Z818 72),Z4284,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u91 Z1591 91),Z5478,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2482 u108 108),(R Z6726 u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3257,(R Z7343 u98 98),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3278,Z7390,(R u1 Z11 1)⟩,⟨Z911,(R Z4356 u120 120),Z911,Z911⟩,⟨(R u88 Z1652 88),(R Z5604 u120 120),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2571,(R Z6749 u68 68),Z2571,Z2571⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3491,(R Z7606 u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨Z1115,Z4620,Z1115,Z1115⟩,⟨(R u101 Z1939 101),(R (R Z5978 u68 68) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2740 101),(R (R Z6842 u68 68) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3750,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1355,Z4970,Z1355,Z1355⟩,⟨(R u44 Z2230 44),(R Z6181 u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2931 121),Z6958,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z732,(R Z4130 u14 14),Z732,Z732⟩,⟨Z1513,(R Z5158 u14 14),Z1513,Z1513⟩,⟨Z2407,(R Z6552 u98 98),Z2407,Z2407⟩,⟨Z3161,(R Z7134 u98 98),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3303,(R Z7449 u98 98),(R u65 Z30 65)⟩,⟨Z935,Z4416,Z935,Z935⟩,⟨(R Z1813 u100 100),Z5737,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2626,(R Z6771 u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z335 72),Z3539,(R Z7735 u98 98),(R u72 Z335 72)⟩,⟨Z1163,Z4668,Z1163,Z1163⟩,⟨(R u101 Z1996 101),(R Z6010 u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2798,(R Z6860 u68 68),Z2798,Z2798⟩⟩,⟨⟨Z603,Z3830,Z603,Z603⟩,⟨(R u91 Z1384 91),(R Z5053 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),Z6277,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2952 57),(R Z6999 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z770,(R Z4172 u14 14),Z770,Z770⟩,⟨Z1538,Z5209,Z1538,Z1538⟩,⟨(R u44 Z2436 44),Z6585,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3193,(R Z7205 u98 98),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3343,(R Z7498 u85 85),(R u65 Z66 65)⟩,⟨(R Z1011 u24 24),Z4490,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5850,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2654,(R Z6791 u68 68),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z437 65),Z3613,(R Z7758 u98 98),(R u65 Z437 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4704,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2117,Z6046,Z2117,Z2117⟩,⟨Z2830,(R Z6882 u68 68),Z2830,Z2830⟩⟩,⟨⟨Z666,Z3879,Z666,Z666⟩,⟨(R u27 Z1401 27),(R Z5086 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2325,(R Z6362 u98 98),Z2325,Z2325⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7032,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4228,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1554 27),(R Z5408 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2452 44),Z6697,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3209,Z7270,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,Z7543,(R u65 Z129 65)⟩,⟨Z1053,(R Z4538 u120 120),Z1053,Z1053⟩,⟨(R u101 Z1891 101),(R Z5954 u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2682,(R (R Z6812 u68 68) u85 85),Z2682,Z2682⟩⟩,⟨⟨Z497,Z3668,Z7791,Z497⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4912 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2188,Z6113,Z2188,Z2188⟩,⟨Z2870,Z6927,Z2870,Z2870⟩⟩,⟨⟨Z711,Z4088,Z711,Z711⟩,⟨Z1476,(R (R Z5123 u14 14) u120 120),Z1476,Z1476⟩,⟨Z2371,(R Z6441 u85 85),Z2371,Z2371⟩,⟨(R Z3103 u108 108),Z7084,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u72 Z823 72),Z4296,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u91 Z1598 91),Z5493,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2486 u108 108),(R Z6730 u68 68),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3262,(R Z7357 u98 98),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3282,Z7403,(R u1 Z18 1)⟩,⟨Z922,Z4368,Z922,Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5647 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2582,(R Z6755 u68 68),Z2582,Z2582⟩⟩,⟨⟨(R u72 Z289 72),Z3510,(R Z7625 u85 85),(R u72 Z289 72)⟩,⟨(R u88 Z1135 88),Z4632,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 Z1959 37),(R (R Z5992 u68 68) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2766,(R (R Z6846 u68 68) u98 98),Z2766,Z2766⟩⟩,⟨⟨(R u91 Z554 91),Z3757,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1362 27),Z5003,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6209,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2937 121),(R Z6966 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z751,(R Z4140 u14 14),Z751,Z751⟩,⟨(R Z1524 u14 14),(R Z5165 u14 14),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2414,(R Z6556 u98 98),Z2414,Z2414⟩,⟨Z3174,Z7147,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3312 u120 120),Z7462,(R u65 Z34 65)⟩,⟨(R u27 Z954 27),Z4436,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5750,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2639,(R Z6776 u68 68),Z2639,Z2639⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3566,(R Z7739 u98 98),(R u88 (R u72 Z387 72) 88)⟩,⟨(R Z1169 u24 24),Z4674,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u101 Z2000 101),(R Z6017 u68 68),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2803 u120 120),(R Z6870 u68 68),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3854,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1389 91),(R Z5064 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2287 37),(R Z6297 u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2973 121),Z7004,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z774,(R Z4178 u14 14),Z774,Z774⟩,⟨Z1542,Z5261,Z1542,Z1542⟩,⟨(R u44 Z2440 44),Z6605,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3197,(R Z7238 u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3373,Z7519,Z88⟩,⟨(R Z1015 u24 24),Z4504,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5854,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2658,(R Z6797 u68 68),Z2658,Z2658⟩⟩,⟨⟨Z455,Z3617,(R Z7762 u98 98),Z455⟩,⟨(R u88 Z1238 88),(R Z4714 u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u44 Z2132 44),(R Z6064 u98 98),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2850,Z6893,Z2850,Z2850⟩⟩,⟨⟨Z698,Z3884,Z698,Z698⟩,⟨(R u91 Z1422 91),(R Z5091 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,Z6369,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7043 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4244,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1564 27),Z5432,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2463,(R Z6716 u68 68),Z2463,Z2463⟩,⟨Z3233,Z7285,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3425,(R (R Z7578 u85 85) u98 98),(R u36 Z161 36)⟩,⟨Z1067,Z4546,Z1067,Z1067⟩,⟨(R u101 Z1895 101),(R Z5959 u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6817 u68 68) u85 85),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z504,Z3691,Z7804,Z504⟩,⟨Z1324,(R Z4920 u14 14),Z1324,Z1324⟩,⟨Z2214,(R Z6130 u98 98),Z2214,Z2214⟩,⟨(R Z2881 u24 24),(R Z6933 u85 85),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z716,Z4095,Z716,Z716⟩,⟨(R Z1495 u85 85),(R Z5127 u14 14),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2376,Z6525,Z2376,Z2376⟩,⟨(R u57 Z3118 57),(R Z7096 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4312,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1625,Z5507,Z1625,Z1625⟩,⟨(R u121 Z2529 121),(R Z6734 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3266,(R Z7361 u98 98),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3288,(R Z7415 u85 85),(R u65 Z22 65)⟩,⟨Z927,Z4388,Z927,Z927⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5692,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2591 u98 98),(R Z6760 u68 68),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R Z321 u8 8),Z3517,(R Z7689 u98 98),(R Z321 u8 8)⟩,⟨Z1139,Z4644,Z1139,Z1139⟩,⟨(R u37 Z1971 37),(R Z5996 u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2776 u38 38),(R Z6851 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z565,Z3810,Z565,Z565⟩,⟨(R u27 Z1369 27),Z5027,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6225,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2942 121),(R Z6982 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z759,(R Z4148 u14 14),Z759,Z759⟩,⟨Z1529,(R Z5176 u14 14),Z1529,Z1529⟩,⟨Z2418,(R Z6562 u98 98),Z2418,Z2418⟩,⟨Z3180,(R Z7178 u98 98),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,Z7474,(R u1 Z38 1)⟩,⟨(R u91 Z977 91),(R Z4456 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 Z1824 36),(R Z5813 u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2646,(R Z6782 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3574,(R Z7744 u98 98),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 Z1182 88),Z4682,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u72 Z2046 72),(R Z6022 u68 68),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2808,(R Z6874 u68 68),Z2808,Z2808⟩⟩,⟨⟨(R Z639 u14 14),Z3861,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u91 Z1393 91),(R Z5070 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),Z6313,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),Z7012,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z783,(R Z4188 u14 14),Z783,Z783⟩,⟨Z1546,(R Z5309 u120 120),Z1546,Z1546⟩,⟨Z2444,Z6621,Z2444,Z2444⟩,⟨Z3201,(R Z7252 u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3380,(R Z7525 u98 98),(R u1 Z92 1)⟩,⟨(R u88 Z1026 88),Z4520,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1880 37),(R Z5870 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2662,(R Z6802 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R Z480 u14 14),Z3633,(R Z7766 u98 98),(R Z480 u14 14)⟩,⟨(R (R u88 Z1249 88) u120 120),Z4724,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6086,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z2856 u120 120),(R Z6907 u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z702,Z3951,Z702,Z702⟩,⟨(R u91 Z1427 91),(R Z5100 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z6409 u85 85) u98 98),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3074,Z7053,Z3074,Z3074⟩⟩,⟨⟨(R u72 Z814 72),Z4264,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1584 91),Z5457,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2471,(R (R Z6721 u68 68) u98 98),Z2471,Z2471⟩,⟨Z3245,Z7317,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3446,(R (R Z7589 u85 85) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1101,Z4596,Z1101,Z1101⟩,⟨(R u101 Z1899 101),(R Z5965 u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2703 37),(R Z6833 u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z508,Z3719,Z7810,Z508⟩,⟨Z1344,Z4953,Z1344,Z1344⟩,⟨(R Z2221 u108 108),Z6137,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2914 57),Z6941,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z721,(R Z4106 u120 120),Z721,Z721⟩,⟨Z1500,(R Z5136 u14 14),Z1500,Z1500⟩,⟨Z2380,(R Z6536 u98 98),Z2380,Z2380⟩,⟨(R u121 Z3138 121),(R Z7118 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z894,Z4324,Z894,Z894⟩,⟨(R u88 Z1640 88),Z5571,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2551,(R Z6739 u68 68),Z2551,Z2551⟩,⟨Z3270,Z7369,Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3275,Z7383,(R u1 Z7 1)⟩,⟨Z906,Z4346,Z906,Z906⟩,⟨Z1648,(R Z5594 u120 120),Z1648,Z1648⟩,⟨Z2561,(R Z6745 u68 68),Z2561,Z2561⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3471,(R (R Z7595 u85 85) u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1112,Z4612,Z1112,Z1112⟩,⟨(R u101 Z1933 101),(R Z5974 u68 68),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u101 Z2732 101),(R Z6838 u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3746,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1351,Z4959,Z1351,Z1351⟩,⟨(R u44 Z2227 44),Z6166,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2928 57),(R Z6949 u98 98),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z728,(R Z4122 u14 14),Z728,Z728⟩,⟨Z1507,(R Z5146 u14 14),Z1507,Z1507⟩,⟨Z2403,(R Z6546 u98 98),Z2403,Z2403⟩,⟨(R u121 Z3150 121),(R Z7131 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3297,(R Z7445 u98 98),(R u65 Z27 65)⟩,⟨Z932,Z4404,Z932,Z932⟩,⟨(R u36 Z1773 36),(R Z5734 u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2619,(R (R Z6766 u68 68) u85 85),Z2619,Z2619⟩⟩,⟨⟨(R u72 Z331 72),Z3525,(R Z7695 u98 98),(R u72 Z331 72)⟩,⟨Z1160,(R Z4659 u120 120),Z1160,Z1160⟩,⟨(R u101 Z1986 101),(R Z6005 u68 68),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2788,(R Z6857 u68 68),Z2788,Z2788⟩⟩,⟨⟨(R u44 Z580 44),Z3826,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1381 91),(R Z5038 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6257,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 Z2948 57),(R Z6996 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z765,(R Z4164 u14 14),Z765,Z765⟩,⟨Z1535,(R (R Z5189 u14 14) u120 120),Z1535,Z1535⟩,⟨Z2432,Z6571,Z2432,Z2432⟩,⟨Z3187,Z7200,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3331,(R (R Z7491 u85 85) u98 98),(R u1 Z43 1)⟩,⟨Z992,Z4472,Z992,Z992⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5847 u120 120),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2651,(R Z6788 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z411 1),Z3596,(R Z7755 u98 98),(R u1 Z411 1)⟩,⟨(R Z1200 u85 85),Z4692,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),Z6034,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2815,(R Z6879 u68 68),Z2815,Z2815⟩⟩,⟨⟨Z647,Z3873,Z647,Z647⟩,⟨(R u27 Z1398 27),(R Z5079 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),Z6346,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2982 121),Z7025,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4220,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1551,Z5403,Z1551,Z1551⟩,⟨Z2449,Z6684,Z2449,Z2449⟩,⟨Z3206,Z7257,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3388,Z7536,(R u65 Z125 65)⟩,⟨Z1044,Z4530,Z1044,Z1044⟩,⟨(R (R u37 Z1888 37) u38 38),Z5918,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u36 Z2667 36),(R (R (R Z6808 u68 68) u85 85) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z488,Z3661,Z7774,Z488⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4906 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6101,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2864,(R Z6922 u98 98),Z2864,Z2864⟩⟩,⟨⟨Z707,Z4078,Z707,Z707⟩,⟨Z1455,(R Z5116 u14 14),Z1455,Z1455⟩,⟨Z2367,(R Z6417 u85 85),Z2367,Z2367⟩,⟨Z3100,(R Z7072 u98 98),Z3100,Z3100⟩⟩,⟨⟨Z819,Z4288,Z819,Z819⟩,⟨(R u91 Z1592 91),Z5485,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2483 u108 108),(R Z6727 u68 68),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3258,(R Z7353 u98 98),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3279,Z7391,(R u1 Z15 1)⟩,⟨Z913,Z4360,Z913,Z913⟩,⟨Z1655,Z5606,Z1655,Z1655⟩,⟨Z2574,(R Z6750 u68 68),Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3495,(R Z7607 u85 85),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u88 Z1132 88),Z4624,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1940 101),(R Z5985 u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2753,(R (R Z6843 u68 68) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z544 91),Z3752,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1356,Z4979,Z1356,Z1356⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6189,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2932 121),(R Z6960 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z733,(R Z4131 u14 14),Z733,Z733⟩,⟨Z1515,(R Z5160 u14 14),Z1515,Z1515⟩,⟨Z2409,(R Z6553 u98 98),Z2409,Z2409⟩,⟨Z3166,(R Z7135 u98 98),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3306,(R Z7450 u98 98),(R u65 Z31 65)⟩,⟨Z936,Z4420,Z936,Z936⟩,⟨(R Z1814 u100 100),(R Z5747 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2627,(R Z6773 u68 68),Z2627,Z2627⟩⟩,⟨⟨(R u72 Z336 72),Z3540,(R Z7736 u98 98),(R u72 Z336 72)⟩,⟨Z1164,Z4669,Z1164,Z1164⟩,⟨(R u101 Z1997 101),(R Z6013 u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2800 u120 120),(R Z6861 u68 68),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3832,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1385 91),(R Z5058 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2281 37),Z6285,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2953 57),(R Z7000 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z771,(R (R Z4174 u14 14) u120 120),Z771,Z771⟩,⟨Z1539,Z5210,Z1539,Z1539⟩,⟨Z2437,Z6588,Z2437,Z2437⟩,⟨Z3194,(R Z7216 u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3347,(R Z7499 u85 85),(R u65 Z67 65)⟩,⟨(R Z1012 u24 24),Z4492,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5851,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u36 Z2655 36),(R (R Z6793 u68 68) u85 85),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u65 Z441 65),Z3614,(R Z7759 u98 98),(R u65 Z441 65)⟩,⟨(R u88 Z1232 88),Z4708,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u44 Z2128 44),(R Z6050 u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2831,(R Z6883 u68 68),Z2831,Z2831⟩⟩,⟨⟨Z668,Z3880,Z668,Z668⟩,⟨(R u27 Z1402 27),(R Z5088 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,(R Z6364 u98 98),Z2329,Z2329⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7033,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4230,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u27 Z1558 27),Z5409,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2453 44),(R Z6713 u68 68),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3210,Z7278,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,Z7544,(R u65 Z130 65)⟩,⟨Z1063,(R Z4540 u120 120),Z1063,Z1063⟩,⟨(R u101 Z1892 101),(R Z5956 u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2688,(R (R Z6813 u68 68) u85 85),Z2688,Z2688⟩⟩,⟨⟨Z498,Z3670,Z7792,Z498⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4914 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2196,(R Z6117 u85 85),Z2196,Z2196⟩,⟨Z2871,Z6928,Z2871,Z2871⟩⟩,⟨⟨Z713,Z4090,Z713,Z713⟩,⟨Z1477,(R Z5124 u14 14),Z1477,Z1477⟩,⟨Z2372,(R Z6494 u98 98),Z2372,Z2372⟩,⟨Z3105,(R Z7085 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z830,(R Z4300 u120 120),Z830,Z830⟩,⟨Z1603,(R Z5495 u120 120),Z1603,Z1603⟩,⟨(R Z2487 u108 108),(R Z6731 u68 68),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3263,(R Z7358 u98 98),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3283,Z7408,(R u65 Z19 65)⟩,⟨Z923,Z4372,Z923,Z923⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5659 u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2585,(R Z6756 u68 68),Z2585,Z2585⟩⟩,⟨⟨Z298,Z3512,(R Z7630 u85 85),Z298⟩,⟨(R u88 Z1136 88),(R Z4636 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1960 37),(R Z5993 u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2768,(R (R Z6847 u68 68) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u91 Z555 91),Z3763,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1364 27),Z5005,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2235 44),Z6210,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2939 121),(R Z6967 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z753,(R Z4142 u14 14),Z753,Z753⟩,⟨(R Z1525 u14 14),(R Z5172 u14 14),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2415,(R Z6558 u98 98),Z2415,Z2415⟩,⟨Z3175,Z7148,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,(R Z3314 u120 120),Z7463,Z35⟩,⟨(R u91 Z967 91),Z4444,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 Z1821 36),Z5751,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2641,(R Z6777 u68 68),Z2641,Z2641⟩⟩,⟨⟨(R u72 Z388 72),Z3568,(R Z7740 u98 98),(R u72 Z388 72)⟩,⟨(R Z1173 u24 24),Z4676,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2011,(R Z6018 u68 68),Z2011,Z2011⟩,⟨Z2804,(R Z6871 u68 68),Z2804,Z2804⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3858,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1390 91),(R Z5066 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2290 37),Z6305,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2974 121),Z7005,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z775,(R Z4180 u14 14),Z775,Z775⟩,⟨Z1543,(R Z5264 u120 120),Z1543,Z1543⟩,⟨(R u44 Z2441 44),Z6609,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3198,(R Z7248 u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,Z7520,(R u1 Z89 1)⟩,⟨(R u88 Z1016 88),Z4508,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u36 Z1837 36),(R Z5857 u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2659 36),(R Z6798 u68 68),(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z459,Z3619,(R Z7763 u98 98),Z459⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z4716 u120 120),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2135,Z6066,Z2135,Z2135⟩,⟨(R Z2853 u120 120),Z6896,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z699,Z3886,Z699,Z699⟩,⟨(R u91 Z1423 91),(R Z5093 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2350 u38 38),Z6385,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7045,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z809,Z4250,Z809,Z809⟩,⟨(R u27 Z1566 27),Z5441,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2464,(R Z6717 u68 68),Z2464,Z2464⟩,⟨Z3234,(R Z7297 u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3441,(R Z7585 u85 85),(R Z162 u8 8)⟩,⟨Z1068,Z4548,Z1068,Z1068⟩,⟨(R u101 Z1896 101),(R Z5960 u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6829 u68 68) u98 98),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z505,Z3692,Z7806,Z505⟩,⟨Z1329,Z4928,Z1329,Z1329⟩,⟨(R Z2217 u108 108),(R Z6131 u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2883 u24 24),Z6935,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z717,Z4096,Z717,Z717⟩,⟨Z1496,(R Z5131 u14 14),Z1496,Z1496⟩,⟨Z2377,(R Z6533 u98 98),Z2377,Z2377⟩,⟨(R u121 Z3132 121),(R (R Z7097 u85 85) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4316,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1628 u24 24),Z5509,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u121 Z2532 121),(R (R Z6735 u68 68) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3267,Z7362,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3291,(R Z7420 u85 85),(R u65 Z23 65)⟩,⟨Z928,Z4392,Z928,Z928⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5721 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2592 u98 98),(R Z6761 u68 68),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R Z322 u8 8),Z3519,(R Z7691 u98 98),(R Z322 u8 8)⟩,⟨Z1140,Z4648,Z1140,Z1140⟩,⟨(R u37 Z1972 37),(R Z5997 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2777 u38 38),(R Z6852 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z566,Z3811,Z566,Z566⟩,⟨(R u27 Z1377 27),Z5028,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2239 44),(R Z6241 u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2943 121),Z6990,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z760,(R Z4154 u14 14),Z760,Z760⟩,⟨Z1531,(R Z5177 u14 14),Z1531,Z1531⟩,⟨Z2420,(R Z6563 u98 98),Z2420,Z2420⟩,⟨Z3181,Z7183,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,Z7478,(R u1 Z39 1)⟩,⟨(R u91 Z979 91),Z4458,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 Z1825 36),Z5816,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2647,(R (R Z6783 u68 68) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3575,(R Z7745 u98 98),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u88 Z1183 88),Z4684,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u72 Z2052 72),(R Z6025 u68 68),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨Z2810,(R Z6875 u68 68),Z2810,Z2810⟩⟩,⟨⟨(R Z640 u14 14),Z3862,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1394,(R Z5072 u14 14),Z1394,Z1394⟩,⟨(R u101 Z2310 101),Z6317,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),Z7014,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z784,Z4195,Z784,Z784⟩,⟨Z1547,Z5312,Z1547,Z1547⟩,⟨Z2445,Z6624,Z2445,Z2445⟩,⟨Z3202,(R Z7253 u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,(R Z7526 u98 98),(R u1 Z99 1)⟩,⟨(R u88 Z1028 88),Z4524,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1881 37),(R Z5871 u120 120),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u36 Z2663 36),(R Z6803 u68 68),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R Z481 u14 14),Z3635,(R Z7768 u98 98),(R Z481 u14 14)⟩,⟨Z1254,Z4726,Z1254,Z1254⟩,⟨(R (R Z2165 u98 98) u108 108),Z6088,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R Z2857 u120 120),Z6909,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z703,(R Z4050 u14 14),Z703,Z703⟩,⟨(R u91 Z1428 91),(R Z5101 u14 14),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z6410 u85 85) u98 98),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3089,(R Z7058 u98 98),Z3089,Z3089⟩⟩,⟨⟨Z815,Z4268,Z815,Z815⟩,⟨(R u91 Z1585 91),Z5462,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2475,(R Z6722 u68 68),Z2475,Z2475⟩,⟨Z3246,(R (R Z7322 u85 85) u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3447,(R (R Z7591 u85 85) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1102,Z4598,Z1102,Z1102⟩,⟨(R u101 Z1901 101),(R Z5966 u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2710 37),(R Z6834 u68 68),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z509,Z3727,Z7811,Z509⟩,⟨Z1345,Z4954,Z1345,Z1345⟩,⟨Z2222,Z6139,Z2222,Z2222⟩,⟨(R u57 Z2915 57),Z6942,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z722,(R Z4108 u120 120),Z722,Z722⟩,⟨Z1501,(R Z5137 u14 14),Z1501,Z1501⟩,⟨Z2381,(R Z6537 u98 98),Z2381,Z2381⟩,⟨(R u121 Z3142 121),Z7126,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z896,Z4327,Z896,Z896⟩,⟨(R u88 Z1641 88),Z5587,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2553,(R Z6740 u68 68),Z2553,Z2553⟩,⟨Z3271,Z7372,Z3271,Z3271⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33978 ok33978)
